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
  deriving Repr

def SeqCfg.HD (c : SeqCfg) : Nat := c.D / c.NH
def mat (n k : Nat) : Nat := 1 + n * k / 16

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
  arg : Nat := 0        -- RMS: bit0 source Y, bit1 output to the activation banks; MV: 0 BUF 1 RESID(attn) 2 RESID(ffn) 3 RELU; ROPE/QH: Q K V

/-- The op program of one token (indices are the `pc`). -/
def mkOps (c : SeqCfg) : List Op :=
  let D := c.D; let F := c.FFN; let kD := D / 16; let kF := F / 16
  [ { kind := kGLOB, base := c.gBase, len := 2 }                                                                    -- 0
  , { kind := kEMB, base := c.embBase, len := kD }                                                                  -- 1
  , { kind := kNORMW, base := c.offAttnNorm, rel := 1, len := D }                                                   -- 2
  , { kind := kRMS, n := D, eps := c.epsD, tag := tHA }                                                             -- 3
  , { kind := kQUANTX, n := D, tag := tXA }                                                                         -- 4
  , { kind := kMV, base := c.offQ, rel := 1, len := mat D D, nM1 := D - 1, kwM1 := kD - 1, totalW := D * kD, hiB := 16383, tag := tQ, arg := 0 }   -- 5
  , { kind := kROPE, tag := tQR, arg := 0 }                                                                         -- 6
  , { kind := kQH, tag := tQA, arg := 0 }                                                                           -- 7
  , { kind := kMV, base := c.offK, rel := 1, len := mat D D, nM1 := D - 1, kwM1 := kD - 1, totalW := D * kD, hiB := 16383, tag := tK, arg := 0 }   -- 8
  , { kind := kROPE, tag := tKR, arg := 1 }                                                                         -- 9
  , { kind := kQH, tag := tKA, arg := 1 }                                                                           -- 10
  , { kind := kMV, base := c.offV, rel := 1, len := mat D D, nM1 := D - 1, kwM1 := kD - 1, totalW := D * kD, hiB := 16383, tag := tV, arg := 0 }   -- 11
  , { kind := kQH, tag := tVA, arg := 2 }                                                                           -- 12
  , { kind := kATTN }                                                                                               -- 13
  , { kind := kNORMW, base := c.offSubln, rel := 1, len := D }                                                      -- 14
  , { kind := kRMS, n := D, eps := c.epsD, tag := tHS, arg := 1 }                                                   -- 15
  , { kind := kQUANTX, n := D, tag := tXA }                                                                         -- 16
  , { kind := kMV, base := c.offO, rel := 1, len := mat D D, nM1 := D - 1, kwM1 := kD - 1, totalW := D * kD, hiB := 262143, tag := tXO, arg := 1 }  -- 17
  , { kind := kNORMW, base := c.offFfnNorm, rel := 1, len := D }                                                    -- 18
  , { kind := kRMS, n := D, eps := c.epsD, tag := tHF }                                                             -- 19
  , { kind := kQUANTX, n := D, tag := tXA }                                                                         -- 20
  , { kind := kNORMW, base := c.offFfnSubln, rel := 1, len := F }                                                   -- 21
  , { kind := kMV, base := c.offUp, rel := 1, len := mat F D, nM1 := F - 1, kwM1 := kD - 1, totalW := F * kD, hiB := 65535, eps := c.epsF, tag := tU2, arg := 3 }  -- 22
  , { kind := kRMSWAIT, tag := tHG }                                                                                -- 23
  , { kind := kQUANTX, n := F, tag := tXA }                                                                         -- 24
  , { kind := kMV, base := c.offDown, rel := 1, len := mat D F, nM1 := D - 1, kwM1 := kF - 1, totalW := D * kF, hiB := 262143, tag := tXD, arg := 2 }  -- 25
  , { kind := kNORMW, base := c.finalNorm, len := D }                                                               -- 26
  , { kind := kRMS, n := D, eps := c.epsD, tag := tHN, arg := 2 }                                                   -- 27
  , { kind := kHEAD, base := c.embBase, len := c.V * kD, nM1 := c.V - 1, kwM1 := kD - 1, totalW := c.V * kD, hiB := 262143, tag := tLG } ]  -- 28

def firstLayerPc : Nat := 2
def lastLayerPc : Nat := 25
def firstFinalPc : Nat := 26
def lastPc : Nat := 28

end Sparkle.IP.BitNet.Seq
