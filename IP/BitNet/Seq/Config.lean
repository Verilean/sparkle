/-
  BitNet layer sequencer — configuration, weight-image layout and the per-token op program (elaboration-time constants).

  The sequencer (`LayerSeq.lean`) runs one token as a fixed list of ops (`mkOps`).  Weights come through an abstract
  weight port: for every tensor the sequencer presents a request (base word address, length in words) and then consumes
  exactly the requested words from a ready/valid stream.  The base addresses are computed here from a contiguous layout
  (`Layout` below); a placement table (another Issue) replaces `opBase` without touching the sequencer's datapath.

  Weight image (u32 words): [EMBS, headHdr] [final_norm D] [embedding table V*D/16] then per layer
      attn_norm D | q 1+D*D/16 | k | v | subln D | o | ffn_norm D | up 1+FFN*D/16 | ffn_subln FFN | down 1+D*FFN/16
  A ternary tensor starts with one header word `M | (k << 16)` (dequant mantissa and shift of `fxref.FX.WM`), then
  the 2-bit packed rows of `TiledLinear.lean`.  A norm word is `wq & 0x7FFFF`.  The embedding table is also the output head.
-/

namespace Sparkle.IP.BitNet.Seq

/-- Word addresses taken from a generated placement table (`IP/BitNet/Placement/Table*.lean`; byte address / 4).  In this mode the
    sequencer's request addresses come from the table and not from the contiguous layout below: the ternary tensors have NO header
    word in the stream (the scale record `M | k<<16` of tensor i of a layer is word `scales + i` of the layer's scale record), the
    layer stride is the table's stride.  Layer-0 addresses; layer `l` adds `l * stride`. -/
structure Placed where
  gScales : Nat      -- [EMBS, HEADM]
  finalNorm : Nat
  embed : Nat
  stride : Nat
  attnNorm : Nat
  q : Nat
  k : Nat
  v : Nat
  subln : Nat
  o : Nat
  ffnNorm : Nat
  up : Nat
  ffnSubln : Nat
  down : Nat
  scales : Nat       -- 6 words: q k v o up down
  kvK : Nat := 0     -- layer-0 K array (word address): [head][pos] rows of 16 words, see `memmap.py` (KV rows)
  kvV : Nat := 0
  kvStride : Nat := 0   -- words between the K arrays of consecutive layers
  rope : Nat := 0       -- RoPE rows (word address of position 0): per position cos[HD/2], sin[HD/2] int16 LE, `ropeRowW` words
  ropeRowW : Nat := 20  -- words per RoPE row
  deriving Repr

structure SeqCfg where
  D : Nat          -- model width
  NH : Nat         -- heads
  FFN : Nat        -- FFN width
  V : Nat          -- vocabulary
  L : Nat          -- layers
  MAXPOS : Nat     -- KV positions per layer
  epsD : Nat       -- RMSNorm eps for D-wide vectors (round(1e-6*D*2^24))
  epsF : Nat       -- idem FFN-wide
  cs : Nat         -- score multiplier CS of fxref (round(2^34 / (127*127*sqrt(HD))))
  placed : Option Placed := none   -- some: request addresses from a placement table (see `Placed`)
  ropeExt : Bool := false          -- true (needs `placed`): the RoPE cos/sin of the current position are loaded once per token from the SDRAM row (op `kROPELD`) into two small RAMs instead of the 5,120-entry internal ROM
  kvExt : Bool := false            -- true: the KV cache lives in SDRAM (rows through the KV port, `Placed.kvK/kvV`), head buffers on chip; false: sequencer-internal KV memories
  deriving Repr

def SeqCfg.HD (c : SeqCfg) : Nat := c.D / c.NH
/-- Words of one KV row in SDRAM (HD/4 data words, one scale word, zero padding; two bursts). -/
def kvRowWords : Nat := 16
def SeqCfg.kvK (c : SeqCfg) : Nat := match c.placed with | some p => p.kvK | none => 0
def SeqCfg.kvV (c : SeqCfg) : Nat := match c.placed with | some p => p.kvV | none => 0
def SeqCfg.kvStrideL (c : SeqCfg) : Nat := match c.placed with | some p => p.kvStride | none => 0
def mat (n k : Nat) : Nat := 1 + n * k / 16

/-- Address width of a memory of `n` words (ceil log2, at least 1): memories are sized to the data they hold, not to 2^16 words. -/
def awOf (n : Nat) : Nat := Nat.log2 (max n 2 - 1) + 1
/-- Depths of the sequencer's memories (words) for a configuration. -/
def SeqCfg.dDF (c : SeqCfg) : Nat := max c.D c.FFN
def SeqCfg.awDF (c : SeqCfg) : Nat := awOf c.dDF               -- BUF, RMSNorm weights
def SeqCfg.awD (c : SeqCfg) : Nat := awOf c.D                  -- X, Y, q
def SeqCfg.awBank (c : SeqCfg) : Nat := awOf (c.dDF / 16)      -- one of the 16 activation banks
def SeqCfg.awNH (c : SeqCfg) : Nat := awOf c.NH                -- q scale
def SeqCfg.awKV (c : SeqCfg) : Nat := awOf (c.L * c.MAXPOS * c.D)   -- internal K / V cache (unused with kvExt)
def SeqCfg.awHB (c : SeqCfg) : Nat := awOf (c.MAXPOS * (c.D / c.NH / 4))   -- head buffer (one head, K or V, 4 int8 per word)
def SeqCfg.awHBhi (c : SeqCfg) : Nat := awOf (c.MAXPOS * (c.D / c.NH / 4) - 2 ^ (c.awHB - 1))   -- upper part of a head buffer split in two memories (`splitMem32`)
def SeqCfg.awMP (c : SeqCfg) : Nat := awOf c.MAXPOS                         -- head buffer scales
def SeqCfg.awSt (c : SeqCfg) : Nat := awOf (c.NH * (c.D / c.NH / 4))        -- staging of the new K / V (all heads, 4 int8 per word)
def SeqCfg.awKS (c : SeqCfg) : Nat := awOf (c.L * c.MAXPOS * c.NH)  -- internal K / V scales

/-- Layout of one layer (offsets in words from the layer start). -/
def SeqCfg.offAttnNorm (_ : SeqCfg) : Nat := 0
def SeqCfg.offQ (c : SeqCfg) : Nat := c.offAttnNorm + c.D
def SeqCfg.offK (c : SeqCfg) : Nat := c.offQ + mat c.D c.D
def SeqCfg.offV (c : SeqCfg) : Nat := c.offK + mat c.D c.D
def SeqCfg.offSubln (c : SeqCfg) : Nat := c.offV + mat c.D c.D
def SeqCfg.offO (c : SeqCfg) : Nat := c.offSubln + c.D
def SeqCfg.offFfnNorm (c : SeqCfg) : Nat := c.offO + mat c.D c.D
def SeqCfg.offUp (c : SeqCfg) : Nat := c.offFfnNorm + c.D
def SeqCfg.offFfnSubln (c : SeqCfg) : Nat := c.offUp + mat c.FFN c.D
def SeqCfg.offDown (c : SeqCfg) : Nat := c.offFfnSubln + c.FFN
def SeqCfg.layerWords (c : SeqCfg) : Nat := c.offDown + mat c.D c.FFN
/-- Global region. -/
def SeqCfg.gBase (_ : SeqCfg) : Nat := 0
def SeqCfg.finalNorm (c : SeqCfg) : Nat := c.gBase + 2
def SeqCfg.embBase (c : SeqCfg) : Nat := c.finalNorm + c.D
def SeqCfg.layerBase (c : SeqCfg) : Nat := c.embBase + c.V * c.D / 16
def SeqCfg.totalWords (c : SeqCfg) : Nat := c.layerBase + c.L * c.layerWords

/-- Address of a tensor: the placement table's when present, else the contiguous layout's. -/
def SeqCfg.pl (c : SeqCfg) (f : Placed → Nat) (d : Nat) : Nat := match c.placed with | some p => f p | none => d
def SeqCfg.stride (c : SeqCfg) : Nat := c.pl (·.stride) c.layerWords
/-- Constant added to every layer-relative address (the layout's layer base; 0 for a table, whose addresses are absolute). -/
def SeqCfg.relBase (c : SeqCfg) : Nat := c.pl (fun _ => 0) c.layerBase
def SeqCfg.aGlobal (c : SeqCfg) : Nat := c.pl (·.gScales) c.gBase
def SeqCfg.aFinalNorm (c : SeqCfg) : Nat := c.pl (·.finalNorm) c.finalNorm
def SeqCfg.aEmb (c : SeqCfg) : Nat := c.pl (·.embed) c.embBase
def SeqCfg.aAttnNorm (c : SeqCfg) : Nat := c.pl (·.attnNorm) c.offAttnNorm
def SeqCfg.aQ (c : SeqCfg) : Nat := c.pl (·.q) c.offQ
def SeqCfg.aK (c : SeqCfg) : Nat := c.pl (·.k) c.offK
def SeqCfg.aV (c : SeqCfg) : Nat := c.pl (·.v) c.offV
def SeqCfg.aSubln (c : SeqCfg) : Nat := c.pl (·.subln) c.offSubln
def SeqCfg.aO (c : SeqCfg) : Nat := c.pl (·.o) c.offO
def SeqCfg.aFfnNorm (c : SeqCfg) : Nat := c.pl (·.ffnNorm) c.offFfnNorm
def SeqCfg.aUp (c : SeqCfg) : Nat := c.pl (·.up) c.offUp
def SeqCfg.aFfnSubln (c : SeqCfg) : Nat := c.pl (·.ffnSubln) c.offFfnSubln
def SeqCfg.aDown (c : SeqCfg) : Nat := c.pl (·.down) c.offDown
/-- Scale-record word of tensor `i` (0 q, 1 k, 2 v, 3 o, 4 up, 5 down) of layer 0; only meaningful with a table. -/
def SeqCfg.aRope (c : SeqCfg) : Nat := c.pl (·.rope) 0
def SeqCfg.ropeRowWords (c : SeqCfg) : Nat := c.pl (·.ropeRowW) 20
/-- Op-program shift: one extra op (after the embedding) in `ropeExt` mode. -/
def SeqCfg.opSh (c : SeqCfg) : Nat := if c.ropeExt then 1 else 0
def SeqCfg.pcFirstLayer (c : SeqCfg) : Nat := 2 + c.opSh
def SeqCfg.pcLastLayer (c : SeqCfg) : Nat := 25 + c.opSh
def SeqCfg.pcFirstFinal (c : SeqCfg) : Nat := 26 + c.opSh
def SeqCfg.pcLast (c : SeqCfg) : Nat := 28 + c.opSh
def SeqCfg.aScale (c : SeqCfg) (i : Nat) : Nat := c.pl (fun p => p.scales + i) 0

/-- The small synthetic configuration of the test (must equal `meta.txt` of the golden data; the test checks every field). -/
def smallCfg : SeqCfg :=
  { D := 80, NH := 2, FFN := 160, V := 64, L := 2, MAXPOS := 16, epsD := 1342, epsF := 2684, cs := 168416 }

/-- Op kinds. -/
def kGLOB : Nat := 0
def kEMB : Nat := 1
def kNORMW : Nat := 2
def kRMS : Nat := 3
def kQUANTX : Nat := 4
def kMV : Nat := 5
def kROPE : Nat := 6
def kQH : Nat := 7
def kATTN : Nat := 8
def kRMSWAIT : Nat := 9
def kHEAD : Nat := 10
def kROPELD : Nat := 11   -- RoPE row of the current position: words -> cos / sin RAMs (`cfg.ropeExt`)

/-- Trace tags (shared with `notes/bitnet-tang20k/layerseq/gen_golden.py`). -/
def tEMB : Nat := 1
def tHA : Nat := 2
def tXA : Nat := 3
def tQ : Nat := 5
def tK : Nat := 6
def tV : Nat := 7
def tQR : Nat := 8
def tKR : Nat := 9
def tQA : Nat := 10
def tKA : Nat := 12
def tVA : Nat := 14
def tSC : Nat := 16
def tY : Nat := 17
def tHS : Nat := 18
def tXO : Nat := 19
def tHF : Nat := 20
def tU2 : Nat := 21
def tHG : Nat := 22
def tXD : Nat := 23
def tHN : Nat := 24
def tLG : Nat := 25
def tTOK : Nat := 26

structure Op where
  kind : Nat
  base : Nat := 0       -- word address (absolute, or relative to the layer start when `rel`)
  rel : Nat := 0        -- 1: add the layer weight offset
  len : Nat := 0        -- words requested
  nM1 : Nat := 0        -- MV/HEAD: rows - 1
  kwM1 : Nat := 0       -- MV/HEAD: K/16 - 1
  totalW : Nat := 0     -- MV/HEAD: stream words (rows*K/16)
  hiB : Nat := 0        -- MV/HEAD: positive saturation bound
  n : Nat := 0          -- RMS / QUANTX: vector length
  eps : Nat := 0        -- RMS (or MV feeding an RMS): eps
  tag : Nat := 0        -- trace tag of the op's outputs
  hasHdr : Nat := 0     -- MV: 1 = the header word comes from `hdr` (a placement table's scale record), not from the stream start
  hdr : Nat := 0        -- MV with hasHdr: layer-relative word address of the scale word (added with the layer offset)
  arg : Nat := 0        -- RMS: bit0 source Y, bit1 output to the activation banks; MV: 0 BUF 1 RESID(attn) 2 RESID(ffn) 3 RELU; ROPE/QH: Q K V

/-- The op program of one token (indices are the `pc`). -/
def mkOps (c : SeqCfg) : List Op :=
  let D := c.D; let F := c.FFN; let kD := D / 16; let kF := F / 16
  [ { kind := kGLOB, base := c.aGlobal, len := 2 }                                                                    -- 0
  , { kind := kEMB, base := c.aEmb, len := kD }                                                                  -- 1
  ] ++ (if c.ropeExt then [{ kind := kROPELD, base := c.aRope, len := c.ropeRowWords }] else []) ++  -- (ropeExt: pc 2)
  [ { kind := kNORMW, base := c.aAttnNorm, rel := 1, len := D }                                                   -- 2
  , { kind := kRMS, n := D, eps := c.epsD, tag := tHA }                                                             -- 3
  , { kind := kQUANTX, n := D, tag := tXA }                                                                         -- 4
  , { kind := kMV, base := c.aQ, rel := 1, hasHdr := c.placed.isSome.toNat, hdr := c.aScale 0, len := mat D D, nM1 := D - 1, kwM1 := kD - 1, totalW := D * kD, hiB := 16383, tag := tQ, arg := 0 }   -- 5
  , { kind := kROPE, tag := tQR, arg := 0 }                                                                         -- 6
  , { kind := kQH, tag := tQA, arg := 0 }                                                                           -- 7
  , { kind := kMV, base := c.aK, rel := 1, hasHdr := c.placed.isSome.toNat, hdr := c.aScale 1, len := mat D D, nM1 := D - 1, kwM1 := kD - 1, totalW := D * kD, hiB := 16383, tag := tK, arg := 0 }   -- 8
  , { kind := kROPE, tag := tKR, arg := 1 }                                                                         -- 9
  , { kind := kQH, tag := tKA, arg := 1 }                                                                           -- 10
  , { kind := kMV, base := c.aV, rel := 1, hasHdr := c.placed.isSome.toNat, hdr := c.aScale 2, len := mat D D, nM1 := D - 1, kwM1 := kD - 1, totalW := D * kD, hiB := 16383, tag := tV, arg := 0 }   -- 11
  , { kind := kQH, tag := tVA, arg := 2 }                                                                           -- 12
  , { kind := kATTN }                                                                                               -- 13
  , { kind := kNORMW, base := c.aSubln, rel := 1, len := D }                                                      -- 14
  , { kind := kRMS, n := D, eps := c.epsD, tag := tHS, arg := 1 }                                                   -- 15
  , { kind := kQUANTX, n := D, tag := tXA }                                                                         -- 16
  , { kind := kMV, base := c.aO, rel := 1, hasHdr := c.placed.isSome.toNat, hdr := c.aScale 3, len := mat D D, nM1 := D - 1, kwM1 := kD - 1, totalW := D * kD, hiB := 262143, tag := tXO, arg := 1 }  -- 17
  , { kind := kNORMW, base := c.aFfnNorm, rel := 1, len := D }                                                    -- 18
  , { kind := kRMS, n := D, eps := c.epsD, tag := tHF }                                                             -- 19
  , { kind := kQUANTX, n := D, tag := tXA }                                                                         -- 20
  , { kind := kNORMW, base := c.aFfnSubln, rel := 1, len := F }                                                   -- 21
  , { kind := kMV, base := c.aUp, rel := 1, hasHdr := c.placed.isSome.toNat, hdr := c.aScale 4, len := mat F D, nM1 := F - 1, kwM1 := kD - 1, totalW := F * kD, hiB := 65535, eps := c.epsF, tag := tU2, arg := 3 }  -- 22
  , { kind := kRMSWAIT, tag := tHG }                                                                                -- 23
  , { kind := kQUANTX, n := F, tag := tXA }                                                                         -- 24
  , { kind := kMV, base := c.aDown, rel := 1, hasHdr := c.placed.isSome.toNat, hdr := c.aScale 5, len := mat D F, nM1 := D - 1, kwM1 := kF - 1, totalW := D * kF, hiB := 262143, tag := tXD, arg := 2 }  -- 25
  , { kind := kNORMW, base := c.aFinalNorm, len := D }                                                               -- 26
  , { kind := kRMS, n := D, eps := c.epsD, tag := tHN, arg := 2 }                                                   -- 27
  , { kind := kHEAD, base := c.aEmb, len := c.V * kD, nM1 := c.V - 1, kwM1 := kD - 1, totalW := c.V * kD, hiB := 262143, tag := tLG } ]  -- 28

def firstLayerPc : Nat := 2
def lastLayerPc : Nat := 25
def firstFinalPc : Nat := 26
def lastPc : Nat := 28

end Sparkle.IP.BitNet.Seq
