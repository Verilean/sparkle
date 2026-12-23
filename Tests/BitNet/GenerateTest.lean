/-
  BitNet generation through the SDRAM path — JIT simulation test.

  The seeded SYNTHETIC small configuration of `LayerSeqTest` (no model weights) is run end to end through
      layer sequencer -> weight binding (`WeightBind.lean`) -> SDRAM controller + stream reader -> behavioural SDRAM model,
  with the request addresses taken from the GENERATED placement table (`Placement/TableSmall.lean`) and the memory image packed by
  the placement packer (`notes/bitnet-tang20k/generate/gen_sdram_fixture.py`, committed as `golden/layer_seq_sdram/image.txt`) and
  loaded into the model memory.  Prompt then greedy generation; every intermediate vector of every layer, the logits and the tokens
  are compared with the fxref trace of `golden/layer_seq`.  The KV cache stays in the sequencer's internal memories (step toward the
  real configuration: see `notes/bitnet-tang20k/generate.md`).

  One acceptance predicate `accepts` (completion, no timeout, zero binding violations, ZERO SDRAM protocol violations, exact word
  count, refresh keeping the gap and interleaved between read bursts, trace segment by segment, tokens); meta-controls on it; negative
  controls on the hardware / image (wrong base address, stale image byte, refresh-starved controller) that must be detected.

  Run:  lake exe bitnet-generate-test [GOLDEN_DIR] [IMAGE_DIR]
        (default Tests/BitNet/golden/layer_seq and Tests/BitNet/golden/layer_seq_sdram)
-/

import Sparkle
import IP.BitNet.Seq.GenTop
import Tests.BitNet.GenDriver
import Sparkle.Core.JIT
import Sparkle.Core.SimTyped

open Sparkle.Core.Domain
open Sparkle.Core.Signal
open Sparkle.Core.JIT
open Sparkle.IP.BitNet.Seq
open Sparkle.IP.BitNet.SDRAM
open Tests.BitNet.Gen

namespace Tests.BitNet.GenerateTest

def genSmall (startTok : Signal defaultDomain Bool) (tokIn : Signal defaultDomain (BitVec 16)) (selfFeed : Signal defaultDomain Bool)
    (seqReset : Signal defaultDomain Bool) (dbgFault : Signal defaultDomain (BitVec 3)) (dqIn : Signal defaultDomain (BitVec 32)) :=
  genTop smallPlacedCfg defaultParams startTok tokIn selfFeed seqReset dbgFault dqIn
#synthesizeVerilog genSmall
#sim genSmall

/-- Negative control: the controller requests a refresh only every 3000 cycles (the device limit assumed by the model is 780). -/
def genStarve (startTok : Signal defaultDomain Bool) (tokIn : Signal defaultDomain (BitVec 16)) (selfFeed : Signal defaultDomain Bool)
    (seqReset : Signal defaultDomain Bool) (dbgFault : Signal defaultDomain (BitVec 3)) (dqIn : Signal defaultDomain (BitVec 32)) :=
  genTop smallPlacedCfg { defaultParams with refInterval := 3000 } startTok tokIn selfFeed seqReset dbgFault dqIn
#sim genStarve

def mkDut (starve : Bool) : IO GenDut := do
  let b := fun (x : Bool) => if x then 1#1 else 0#1
  if starve then
    let sim ← genStarve.Sim.load
    return { step := fun st tk sf rs dbg dq => do
               Sparkle.Core.Sim.Sim.step sim
                 ({ _gen_startTok := b st, _gen_tokIn := BitVec.ofNat 16 tk, _gen_selfFeed := b sf, _gen_seqReset := b rs,
                    _gen_dbgFault := BitVec.ofNat 3 dbg, _gen_dqIn := BitVec.ofNat 32 dq } : genStarve.Sim.SimInput)
               let o ← Sparkle.Core.Sim.Sim.read sim
               return o.out.toNat
           , destroy := sim.destroy }
  else
    let sim ← genSmall.Sim.load
    return { step := fun st tk sf rs dbg dq => do
               Sparkle.Core.Sim.Sim.step sim
                 ({ _gen_startTok := b st, _gen_tokIn := BitVec.ofNat 16 tk, _gen_selfFeed := b sf, _gen_seqReset := b rs,
                    _gen_dbgFault := BitVec.ofNat 3 dbg, _gen_dqIn := BitVec.ofNat 32 dq } : genSmall.Sim.SimInput)
               let o ← Sparkle.Core.Sim.Sim.read sim
               return o.out.toNat
           , destroy := sim.destroy }

-- ---------------------------------------------------------------------------------------------
-- golden files (same format as `LayerSeqTest`)
-- ---------------------------------------------------------------------------------------------

structure Golden where
  mt : List (String × List String)
  words : Array Nat
  segs : Array Seg

def Golden.get (g : Golden) (k : String) : List Nat :=
  match g.mt.find? (·.1 == k) with | some (_, v) => v.map parseNat | none => []
def Golden.one (g : Golden) (k : String) : Nat := (g.get k).headD 0

def loadGolden (dir : String) : IO Golden := do
  let mt ← loadMeta (dir ++ "/meta.txt")
  let ws ← readWordsFile (dir ++ "/weights.txt")
  let segs ← loadTrace (dir ++ "/trace.txt")
  pure { mt, words := ws, segs }

def wordsPerToken (c : SeqCfg) : Nat := 2 + c.D / 16 + c.L * c.layerWords + c.D + c.V * c.D / 16

-- ---------------------------------------------------------------------------------------------
-- placement checks (the sequencer's addresses are the table's; the image decodes to the sequencer's golden word stream)
-- ---------------------------------------------------------------------------------------------

open Sparkle.IP.BitNet.Placement in
def entryAddr (es : List Entry) (name : String) : Nat := (es.find? (·.name == name)).map (·.addr) |>.getD 0xFFFFFFF

/-- Every placed address of the sequencer configuration, for every layer, equals the table entry found BY NAME (byte address / 4). -/
def placedErrors (c : SeqCfg) (p : Placed) : List String :=
  let es := Sparkle.IP.BitNet.Placement.TableSmall.entries
  let chk (nm : String) (got : Nat) (name : String) : List String :=
    if entryAddr es name == got * 4 then [] else [s!"{nm}: sequencer word {got} vs table {name} byte {entryAddr es name}"]
  let layers := (List.range c.L).flatMap fun l =>
    let a := fun x => x + l * p.stride
    let n := fun s => s!"blocks.{l}.{s}"
    chk s!"L{l} attn_norm" (a p.attnNorm) (n "attn_norm.weight") ++ chk s!"L{l} q" (a p.q) (n "q.weight") ++ chk s!"L{l} k" (a p.k) (n "k.weight")
    ++ chk s!"L{l} v" (a p.v) (n "v.weight") ++ chk s!"L{l} subln" (a p.subln) (n "subln.weight") ++ chk s!"L{l} o" (a p.o) (n "o.weight")
    ++ chk s!"L{l} ffn_norm" (a p.ffnNorm) (n "ffn_norm.weight") ++ chk s!"L{l} up" (a p.up) (n "up.weight")
    ++ chk s!"L{l} ffn_subln" (a p.ffnSubln) (n "ffn_subln.weight") ++ chk s!"L{l} down" (a p.down) (n "down.weight")
    ++ chk s!"L{l} scales" (a p.scales) (n "scales")
  chk "global scales" p.gScales "global.scales" ++ chk "final norm" p.finalNorm "final_norm.weight" ++ chk "embed" p.embed "embed.weight" ++ layers

/-- Alignment of every request the sequencer can make: base and length are multiples of 8 words, except the embedding row and the
    global record, which the binding widens (reported, not an error). -/
def alignedBases (p : Placed) (stride L : Nat) : Bool :=
  let ls := [p.gScales, p.finalNorm, p.embed, p.attnNorm, p.q, p.k, p.v, p.subln, p.o, p.ffnNorm, p.up, p.ffnSubln, p.down, p.scales, stride]
  ls.all (· % 8 == 0) && L > 0

/-- Decode the abstract weight-word stream (golden `weights.txt`) back out of the SDRAM image through the table. -/
def imageErrors (c : SeqCfg) (img : Array Nat) (g : Golden) : List String :=
  let es := Sparkle.IP.BitNet.Placement.TableSmall.entries
  let at' := fun (name : String) (i : Nat) => img.getD (entryAddr es name / 4 + i) 0xFFFFFFFFF
  let gw := g.words
  let eqRange (what : String) (name : String) (goldOff n : Nat) (mask : Nat) : List String :=
    if (List.range n).all (fun i => (at' name i) &&& mask == gw.getD (goldOff + i) 0xFFFFFFFFF) then [] else [s!"{what} ({name}) differs from the golden word stream"]
  let full := 0xFFFFFFFF
  let glob := eqRange "global" "global.scales" c.gBase 2 full
  let fn := eqRange "final norm" "final_norm.weight" c.finalNorm c.D 0x7FFFF
  let emb := eqRange "embedding" "embed.weight" c.embBase (c.V * c.D / 16) full
  let lay := (List.range c.L).flatMap fun l =>
    let b := c.layerBase + l * c.layerWords
    let n := fun s => s!"blocks.{l}.{s}"
    let mat := fun (nm : String) (off nr kc idx : Nat) =>
      (if (at' (n "scales") idx) == gw.getD (b + off) 0xFFFFFFFFF then [] else [s!"L{l} {nm} header word"])
      ++ eqRange s!"L{l} {nm}" (n (nm ++ ".weight")) (b + off + 1) (nr * kc / 16) full
    eqRange s!"L{l} attn_norm" (n "attn_norm.weight") (b + c.offAttnNorm) c.D 0x7FFFF
    ++ mat "q" c.offQ c.D c.D 0 ++ mat "k" c.offK c.D c.D 1 ++ mat "v" c.offV c.D c.D 2
    ++ eqRange s!"L{l} subln" (n "subln.weight") (b + c.offSubln) c.D 0x7FFFF ++ mat "o" c.offO c.D c.D 3
    ++ eqRange s!"L{l} ffn_norm" (n "ffn_norm.weight") (b + c.offFfnNorm) c.D 0x7FFFF ++ mat "up" c.offUp c.FFN c.D 4
    ++ eqRange s!"L{l} ffn_subln" (n "ffn_subln.weight") (b + c.offFfnSubln) c.FFN 0x7FFFF ++ mat "down" c.offDown c.D c.FFN 5
  glob ++ fn ++ emb ++ lay

-- ---------------------------------------------------------------------------------------------
-- acceptance predicate
-- ---------------------------------------------------------------------------------------------

/-- Largest gap between refreshes the behavioural model tolerates (`defaultParams.refMaxGap`). -/
def refGapLimit : Nat := defaultParams.refMaxGap

/-- A run is accepted iff: it completed without timeout; the binding saw no protocol violation; the SDRAM model saw NO violation;
    exactly the expected number of weight words was consumed; refresh ran at the required rate (largest gap within the limit, at least
    one per limit-length window) and at least one refresh fell between two read bursts; the trace equals fxref segment by segment
    (count, hash, layer outputs / logits / tokens in full); the tokens are the expected ones. -/
def accepts (expSegs : Array Seg) (expToks : Array Nat) (expWords : Nat) (r : Run) : Bool :=
  r.clean && r.words == expWords
  && r.maxRefGap ≤ refGapLimit && (r.cycles - r.initDone) ≤ (r.refAfterInit + 1) * refGapLimit && 1 ≤ r.refBetweenReads
  && r.segs == expSegs && r.toks == expToks
  -- (`r.clean` includes the drain period after the last token: it ran, and nothing but the legitimate remaining transfers happened in it)

/-- Collector-level injection: wraps a top so that, `delay` cycles after the `nTok`-th token pulse, one extra output appears
    (kind 0 token pulse, 1 trace record, 2 new sequencer request, 3 binding violation bit, 4 SDRAM ACTIVATE commands that violate the protocol). -/
def injectDut (dut : GenDut) (nTok delay kind : Nat) : IO GenDut := do
  let cnt ← IO.mkRef 0
  let since ← IO.mkRef (none : Option Nat)
  return { step := fun st tk sf rs dbg dq => do
             let out ← dut.step st tk sf rs dbg dq
             match ← since.get with
             | some d =>
               since.set (some (d + 1))
               let hit := d == delay || (kind == 4 && d == delay + 1)
               if !hit then return out
               return match kind with
                 | 0 => out ||| (1 <<< 60) ||| (7 <<< 44)
                 | 1 => out ||| (1 <<< 119)
                 | 2 => out ||| (1 <<< 169)
                 | 3 => out ||| (1 <<< (283 + 79))
                 | _ => out - (fld out 280 3) * 2 ^ 280 + 3 * 2 ^ 280
             | none =>
               if fld out 60 1 == 1 then
                 cnt.modify (· + 1)
                 if (← cnt.get) == nTok then since.set (some 0)
               return out
         , destroy := dut.destroy }

/-- A top that must never be clocked (the run request has to be refused before the first cycle). -/
def deadDut : GenDut := { step := fun _ _ _ _ _ _ => throw (IO.userError "clocked"), destroy := pure () }

/-- `true` iff `runGen` refuses the request without clocking the top. -/
def refused (o : Opts) : IO Bool := do
  let m ← Model.new defaultParams
  try
    let _ ← runGen deadDut m o
    return false
  catch e => return (toString e).startsWith "invalid run request"

def firstMismatch (exp got : Array Seg) : String :=
  let n := max exp.size got.size
  match (List.range n).find? (fun i => exp[i]? != got[i]?) with
  | none => "none"
  | some i =>
    let d (s : Option Seg) := match s with
      | some s => s!"(tok {s.tok} layer {s.layer} tag {s.tag} n={s.count} h={s.hash % 100000})"
      | none => "(missing)"
    s!"segment {i}: expected {d exp[i]?} got {d got[i]?}"

def expectFor (g : Golden) (nSteps : Nat) : Array Seg × Array Nat :=
  (g.segs.filter (·.tok < nSteps), ((g.get "TOKENS_OUT").take nSteps).toArray)

-- ---------------------------------------------------------------------------------------------
-- image mutations (negative controls) and runs
-- ---------------------------------------------------------------------------------------------

def toU32 (a : Array Nat) : Array UInt32 := a.map UInt32.ofNat

/-- Swap two equally sized regions of the image (word address, length): "the table points at the wrong tensor". -/
def swapRegions (img : Array UInt32) (a b n : Nat) : Array UInt32 := Id.run do
  let mut x := img
  for i in [0:n] do
    x := x.set! (a + i) img[b + i]!
    x := x.set! (b + i) img[a + i]!
  return x

def runOn (starve : Bool) (img : Array UInt32) (o0 : Opts) : IO Run := do
  let o := { o0 with maxPos := smallCfg.MAXPOS, vocab := smallCfg.V }
  let t0 ← IO.monoMsNow
  let m ← Model.new defaultParams
  loadImage m img
  let dut ← mkDut starve
  let t1 ← IO.monoMsNow
  let r ← runGen dut m o
  dut.destroy
  let t2 ← IO.monoMsNow
  IO.eprintln s!"    [wall: {(t1 - t0) / 1000} s JIT load, {(t2 - t1) / 1000} s for {r.cycles} cycles]"
  return r

/-- Simulation driver for the PC host script (`notes/bitnet-tang20k/generate/pc_host.py`): one PROMPT frame on stdin, one GENERATED frame
    on stdout; the generation runs through the SDRAM path on the synthetic configuration.  `bitnet-generate-test --serve [IMAGE_DIR]`. -/
def serve (idir : String) : IO UInt32 := do
  let img := toU32 (← readWordsFile (idir ++ "/image.txt"))
  serveOnce fun ids maxNew =>
    generateClean (runOn false img) { nSteps := ids.size - 1 + maxNew, prompt := ids, maxPos := smallCfg.MAXPOS, vocab := smallCfg.V }

/-- Request frame (type 1) with the given maximum new tokens and prompt ids. -/
def promptFrame (ids : Array Nat) (maxNew : Nat) : ByteArray :=
  makeFrame 1 0 ((#[maxNew.toUInt8, (maxNew >>> 8).toUInt8] : Array UInt8) ++ ids.foldl (fun a v => a.push v.toUInt8 |>.push (v >>> 8).toUInt8) #[])

/-- The serve path (`serveBytes` + `generateClean`, as `serve`) on a top with an optional injected extra output (kind as `injectDut`,
    after the `nTok`-th token pulse): reply type (2 GENERATED / 0x7F ERROR / 0 none), reply payload, exit status. -/
def serveInjected (img : Array UInt32) (ids : Array Nat) (maxNew : Nat) (inj : Option (Nat × Nat)) : IO (Nat × Array UInt8 × UInt32) := do
  let run := fun (o : Opts) => do
    let m ← Model.new defaultParams
    loadImage m img
    let d0 ← mkDut false
    let d ← match inj with | some (kind, delay) => injectDut d0 o.nSteps delay kind | none => pure d0
    let r ← runGen d m o
    d.destroy
    return r
  let (b, code) ← serveBytes (promptFrame ids maxNew) fun ids maxNew =>
    generateClean run { nSteps := ids.size - 1 + maxNew, prompt := ids, maxPos := smallCfg.MAXPOS, vocab := smallCfg.V }
  match slipDecode b >>= (·[0]?) >>= parseFrame with
  | some (t, _, pl) => return (t, pl, code)
  | none => return (0, #[], code)

def main' (args : List String) : IO UInt32 := do
  if args.headD "" == "--serve" then return (← serve ((args.drop 1).headD "Tests/BitNet/golden/layer_seq_sdram"))
  let dir := args.headD "Tests/BitNet/golden/layer_seq"
  let idir := (args.drop 1).headD "Tests/BitNet/golden/layer_seq_sdram"
  IO.println s!"=== BitNet generation through the SDRAM path: JIT simulation (golden {dir}, image {idir}) ==="
  let g ← loadGolden dir
  let imgN ← readWordsFile (idir ++ "/image.txt")
  let img := toU32 imgN
  let mut fails := 0
  let check := fun (name : String) (ok : Bool) => IO.println s!"  {if ok then "PASS" else "FAIL"}: {name}"
  let c := smallPlacedCfg
  let p := smallPlaced
  -- 0. addresses and image
  IO.println "\n-- placement: addresses and image --"
  let pe := placedErrors c p
  check s!"every address the sequencer uses equals the generated table's entry found by name ({pe.length} differences)" pe.isEmpty
  for e in pe do IO.println s!"      {e}"
  if !pe.isEmpty then fails := fails + 1
  let uni := placedUniform smallLists p.stride
  check s!"table is uniform in the layers (stride {p.stride} words), all tensor/stride addresses are multiples of the 8-word burst" (uni && alignedBases p p.stride c.L)
  if !(uni && alignedBases p p.stride c.L) then fails := fails + 1
  check s!"image has {imgN.size} words = imageBytes/4 = {Sparkle.IP.BitNet.Placement.TableSmall.imageBytes / 4}" (imgN.size == Sparkle.IP.BitNet.Placement.TableSmall.imageBytes / 4)
  if imgN.size != Sparkle.IP.BitNet.Placement.TableSmall.imageBytes / 4 then fails := fails + 1
  let ie := imageErrors smallCfg imgN g
  check s!"the image, read through the table, equals the sequencer's golden weight word stream ({ie.length} differences)" ie.isEmpty
  for e in ie do IO.println s!"      {e}"
  if !ie.isEmpty then fails := fails + 1
  let prompt := (g.get "PROMPT").toArray
  let steps := g.one "STEPS"
  let (expSegs, expToks) := expectFor g steps
  let expW := steps * wordsPerToken smallCfg
  IO.println s!"  golden: {expSegs.size} trace segments, {steps} steps, prompt {prompt}, expected tokens {expToks}"
  -- 1. full run
  IO.println "\n-- full run through the SDRAM path: prompt + generation --"
  let base ← runOn false img { nSteps := steps, prompt }
  let ok := accepts expSegs expToks expW base
  check s!"all {steps} tokens: every layer's trace, logits and tokens equal fxref (segments {base.segs.size}/{expSegs.size})" ok
  if !ok then
    fails := fails + 1
    IO.println s!"      first mismatch: {firstMismatch expSegs base.segs}; tokens {base.toks}; done={base.done} timedOut={base.timedOut} bindViol={base.bindViol} sdramViolations={base.sdViols.size} words={base.words}/{expW}"
  let gen := base.toks.toList.drop (prompt.size - 1)
  IO.println s!"  generated tokens: {gen} (expected {(g.get "GENERATED")})"
  check "generated token sequence equals the fxref greedy sequence" (gen == g.get "GENERATED")
  if gen != g.get "GENERATED" then fails := fails + 1
  check s!"zero SDRAM protocol violations (model checks tRCD tRP tRC tRAS tWR tMRD tRFC readTrunc rowClosed rowOpen refreshMissed ...): {base.sdViols.size}" base.sdViols.isEmpty
  if !base.sdViols.isEmpty then fails := fails + 1
  check s!"weight words consumed {base.words} = {steps} x {wordsPerToken smallCfg}" (base.words == expW)
  check s!"refresh: {base.refAfterInit} after power-up in {base.cycles - base.initDone} cycles, largest gap {base.maxRefGap} <= {refGapLimit}, {base.refBetweenReads} of them between two read bursts" (base.maxRefGap ≤ refGapLimit && 1 ≤ base.refBetweenReads)
  if !(base.maxRefGap ≤ refGapLimit && 1 ≤ base.refBetweenReads) then fails := fails + 1
  -- 2. meta-controls
  IO.println "\n-- acceptance predicate: meta-controls (each mutated record must be rejected) --"
  let seg0 := base.segs
  let fullIdx := (List.range seg0.size).find? (fun i => !(seg0[i]!.full.isEmpty))
  let bumpFull : Array Seg := match fullIdx with
    | some i => seg0.set! i { seg0[i]! with full := seg0[i]!.full.set! 0 ((seg0[i]!.full[0]!.1), (seg0[i]!.full[0]!.2 + 1)) }
    | none => seg0
  let viol1 : Array (Nat × Viol) := #[(100, Viol.tRCD)]
  let ctl : List (String × Run) :=
    [ ("wrong value in a layer output", { base with segs := bumpFull })
    , ("wrong digest of an intermediate vector", { base with segs := seg0.set! 5 { seg0[5]! with hash := seg0[5]!.hash + 1 } })
    , ("wrong count", { base with segs := seg0.set! 7 { seg0[7]! with count := seg0[7]!.count + 1 } })
    , ("wrong token value", { base with toks := base.toks.set! 3 (base.toks[3]! + 1) })
    , ("missing token", { base with toks := base.toks.pop }), ("extra token", { base with toks := base.toks.push 0 })
    , ("missing segment", { base with segs := seg0.eraseIdx! 10 }), ("duplicated segment", { base with segs := seg0.insertIdx! 10 seg0[10]! })
    , ("reordered segments", { base with segs := (seg0.set! 3 seg0[4]!).set! 4 seg0[3]! })
    , ("timeout", { base with timedOut := true }), ("not done", { base with done := false })
    , ("binding violation (zero-length request)", { base with bindViol := 1 })
    , ("binding violation (address does not fit the controller)", { base with bindViol := 2 })
    , ("one SDRAM protocol violation", { base with sdViols := viol1 })
    , ("one weight word missing", { base with words := base.words - 1 }), ("one weight word extra", { base with words := base.words + 1 })
    , ("no refresh at all", { base with refAfterInit := 0, refBetweenReads := 0, maxRefGap := 0 })
    , ("refresh gap beyond the limit", { base with maxRefGap := refGapLimit + 1 })
    , ("no refresh between read bursts", { base with refBetweenReads := 0 })
    , ("empty record", { base with segs := #[], toks := #[], done := false })
    , ("extra token pulse after the last token", { base with extraTok := 1 })
    , ("extra trace record after the last token", { base with extraTrace := 1 })
    , ("new sequencer request after the last token", { base with extraReq := 1 })
    , ("no drain period observed", { base with drained := 0 }) ]
  for (nm, r) in ctl do
    let rej := !accepts expSegs expToks expW r
    check s!"meta-control rejected: {nm}" rej
    if !rej then fails := fails + 1
  check "good record accepted" (accepts expSegs expToks expW base)
  -- 3. negative controls
  IO.println "\n-- hardware / image negative controls (2 tokens each; each must be detected) --"
  let (es2, et2) := expectFor g 2
  let w2 := 2 * wordsPerToken smallCfg
  let good2 ← runOn false img { nSteps := 2, prompt }
  check "baseline 2 tokens accepted" (accepts es2 et2 w2 good2)
  if !accepts es2 et2 w2 good2 then fails := fails + 1
  let qL1 := p.q + p.stride
  let kL1 := p.k + p.stride
  let dnL1 := p.down + p.stride
  let wrongBase := swapRegions img qL1 kL1 (c.D * c.D / 16)
  let stale := (img.set! (dnL1 + 100) (img[dnL1 + 100]! ^^^ 0x000000FF)).set! (p.up + 7) (img[p.up + 7]! ^^^ 0x00FF0000)
  let negs : List (String × Bool × Array UInt32) :=
    [ ("wrong base address (layer-1 q requested, the table's address holds k)", false, wrongBase)
    , ("stale image bytes (one byte of layer-1 down and one of layer-0 up differ from the packed image)", false, stale)
    , ("refresh starvation (controller refreshes every 3000 cycles, device limit 780)", true, img) ]
  for (nm, starve, im) in negs do
    let r ← runOn starve im { nSteps := 2, prompt }
    let det := !accepts es2 et2 w2 r
    let why := if !r.sdViols.isEmpty then s!"sdram violations {r.sdViols.size}, first {(r.sdViols[0]!.2).name} at cycle {r.sdViols[0]!.1}" else s!"{firstMismatch es2 r.segs}"
    check s!"detected: {nm}   [{why}]" det
    if !det then fails := fails + 1
  -- 3b. drain period: real delayed extra outputs fed to the collector
  IO.println "\n-- drain period after the last token: delayed extra outputs injected into the collector's input (2 tokens each) --"
  check s!"baseline: {good2.drained} drain cycles after the last token, extra token/trace/request {good2.extraTok}/{good2.extraTrace}/{good2.extraReq}" (good2.drained == 2000 && good2.extraTok == 0 && good2.extraTrace == 0 && good2.extraReq == 0)
  if !(good2.drained == 2000 && good2.extraTok == 0 && good2.extraTrace == 0 && good2.extraReq == 0) then fails := fails + 1
  let injs : List (String × Nat × Nat) :=
    [ ("extra token pulse 40 cycles after the last token", 0, 40), ("extra token pulse 1500 cycles after the last token", 0, 1500)
    , ("extra trace record 40 cycles after", 1, 40), ("new sequencer request 40 cycles after", 2, 40)
    , ("binding violation bit 1500 cycles after", 3, 1500), ("SDRAM protocol violation (two ACTIVATE commands) 1500 cycles after", 4, 1500) ]
  for (nm, kind, delay) in injs do
    let m ← Model.new defaultParams
    loadImage m img
    let dut0 ← mkDut false
    let dut ← injectDut dut0 2 delay kind
    let r ← runGen dut m { nSteps := 2, prompt, maxPos := smallCfg.MAXPOS, vocab := smallCfg.V }
    dut.destroy
    let det := !accepts es2 et2 w2 r
    let seen := (kind == 0 && r.extraTok == 1) || (kind == 1 && r.extraTrace == 1) || (kind == 2 && r.extraReq == 1) || (kind == 3 && r.bindViol != 0) || (kind == 4 && !r.sdViols.isEmpty)
    check s!"detected: {nm}   [extra tok/trace/req {r.extraTok}/{r.extraTrace}/{r.extraReq}, bindViol {r.bindViol}, sdram violations {r.sdViols.size}]" (det && seen)
    if !(det && seen) then fails := fails + 1
  -- 3b'. serve path: the same clean-run predicate; an extra output after the last token must give ERROR and a non-zero status
  IO.println "\n-- serve path (serveBytes + generateClean, the code of --serve): clean run replies GENERATED, failing runs reply ERROR / exit 1 --"
  let sIds := prompt.extract 0 1
  let (ct, cpl, cc) ← serveInjected img sIds 2 none
  check s!"serve, clean run: GENERATED (type {ct}), {cpl.size / 2} tokens, exit {cc}" (ct == 2 && cpl.size == 4 && cc == 0)
  if !(ct == 2 && cpl.size == 4 && cc == 0) then fails := fails + 1
  let sInjs : List (String × Nat × Nat) :=
    [ ("extra token pulse after the last token", 0, 40), ("extra trace record after the last token", 1, 40)
    , ("new sequencer request after the last token", 2, 40), ("binding violation bit", 3, 1500), ("SDRAM protocol violation", 4, 1500) ]
  for (nm, kind, delay) in sInjs do
    let (t, pl, code) ← serveInjected img sIds 2 (some (kind, delay))
    let msg := String.fromUTF8! ⟨pl⟩
    let okc := t == 0x7F && code == 1 && (msg.splitOn "did not complete cleanly").length > 1
    check s!"serve, {nm}: ERROR (type {t}), exit {code}   [{msg.take 160}]" okc
    if !okc then fails := fails + 1
  -- 3c. run-request domain: refused before the first cycle
  IO.println "\n-- run-request domain (refused before any cycle; the same check serves the CLI and --serve) --"
  let okO : Opts := { nSteps := 4, prompt := #[1, 2], maxPos := smallCfg.MAXPOS, vocab := smallCfg.V }
  check "valid request passes both checks" (okO.check.isNone && okO.checkBase.isNone)
  if okO.check.isSome then fails := fails + 1
  let doms : List (String × Opts) :=
    [ ("zero steps", { okO with nSteps := 0 }), ("steps beyond the KV positions", { okO with nSteps := smallCfg.MAXPOS + 1 })
    , ("empty prompt", { okO with prompt := #[] }), ("prompt beyond the KV positions", { okO with prompt := Array.replicate (smallCfg.MAXPOS + 1) 1, nSteps := smallCfg.MAXPOS })
    , ("token equal to the vocabulary size", { okO with prompt := #[1, smallCfg.V] }), ("token beyond 16 bits", { okO with prompt := #[1, 65536 + 3] })
    , ("limits not set", { okO with maxPos := 0 }) ]
  for (nm, o) in doms do
    let rf ← refused o
    check s!"refused: {nm}   [{o.checkBase.getD "NOT REJECTED"}]" (rf && o.checkBase.isSome && o.check.isSome)
    if !(rf && o.checkBase.isSome && o.check.isSome) then fails := fails + 1
  let noGen : Opts := { okO with nSteps := 1, prompt := #[1, 2] }
  check s!"generating request (serve) refused when the prompt leaves no generated token (maxNew 0)   [{noGen.check.getD "NOT REJECTED"}]" (noGen.check.isSome && noGen.checkBase.isNone)
  if !(noGen.check.isSome && noGen.checkBase.isNone) then fails := fails + 1
  -- 4. cycles and SDRAM statistics
  IO.println "\n-- cycles and SDRAM statistics (simulated) --"
  let inMem : List Nat := [13449, 13785, 14121, 14457, 14793, 15129, 15465, 15801]
  IO.println s!"  cycles per token, SDRAM path     : {base.tokCycles}"
  IO.println s!"  cycles per token, in-memory port : {inMem}   (layer-seq-test, one word per cycle, same sequencer; recorded value)"
  IO.println s!"  SDRAM init done at cycle {base.initDone}; run {base.cycles} cycles; {base.requests} sequencer requests; ACT {base.nAct} PRE {base.nPre} REF {base.nRef} RD {base.nRd}"
  IO.println s!"\nbitnet-generate-test: {if fails == 0 then "ALL PASS" else s!"{fails} FAILURES"}"
  pure (if fails == 0 then 0 else 1)

end Tests.BitNet.GenerateTest

def main (args : List String) : IO UInt32 := Tests.BitNet.GenerateTest.main' args
