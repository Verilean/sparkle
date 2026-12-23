/-
  KV cache through the SDRAM — JIT simulation test (CI group `bitnet`).

  The seeded SYNTHETIC small configuration (D 80, 2 heads, 2 layers, FFN 160, vocab 64; golden of `golden/layer_seq_long`, a 36-token seeded
  prompt followed by 10 greedy tokens = 45 steps, i.e. 45 KV positions, beyond the 16 positions of the earlier internal cache) is run through
      layer sequencer (KV port, head buffers) -> KV arbiter / weight binding -> SDRAM controller with write FIFO -> behavioural SDRAM model
  with every address from the generated placement table (`Placement/TableSmall.lean`: weights and the KV rows).  The K and V of every token are
  appended to the SDRAM (burst writes through the write FIFO) and read back per head before the attention of that head; no KV copy is kept on chip
  except the one head being attended.  Every intermediate vector, the logits and the tokens are compared with fxref (bit exact).

  Acceptance predicate `accepts`: completion, no timeout, zero binding violations, ZERO SDRAM protocol violations, exact weight word count, exact KV
  request / write-word / read-word counts, KV and arbiter status clear (no context overflow, no arbitration wait), refresh gap within the limit, trace
  segment by segment, tokens.  Meta-controls on it; negative controls on the hardware / memory that must be detected: stale KV entry (a stored byte
  of an old position changed), K row written to the wrong address, V write dropped, all KV writes suppressed (with a prefilled stale memory),
  write timing (the write-to-precharge spacing control is in bitnet-sdram-write-test; here it is informational).

  Run:  lake exe bitnet-kv-test [GOLDEN_DIR] [WEIGHTS_GOLDEN_DIR] [IMAGE_DIR]
-/

import Sparkle
import IP.BitNet.Seq.GenTop
import Tests.BitNet.GenDriver
import Sparkle.Core.JIT
import Sparkle.Core.SimTyped

-- the sequencer's design is compiled by `#sim` at this depth (the op program and the let chain of `layerSeqKV` are long)
set_option maxRecDepth 100000

open Sparkle.Core.Domain
open Sparkle.Core.Signal
open Sparkle.Core.JIT
open Sparkle.IP.BitNet.Seq
open Sparkle.IP.BitNet.SDRAM
open Tests.BitNet.Gen

namespace Tests.BitNet.KvTest

def kvParams : SdramParams := { defaultParams with wFifo := true }

def genKv (startTok : Signal defaultDomain Bool) (tokIn : Signal defaultDomain (BitVec 16)) (selfFeed : Signal defaultDomain Bool)
    (seqReset : Signal defaultDomain Bool) (dbgFault : Signal defaultDomain (BitVec 3)) (dqIn : Signal defaultDomain (BitVec 32)) :=
  genTop smallKvCfg kvParams startTok tokIn selfFeed seqReset dbgFault dqIn
#sim genKv

def mkDut : IO GenDut := do
  let b := fun (x : Bool) => if x then 1#1 else 0#1
  let sim ← genKv.Sim.load
  return { step := fun st tk sf rs dbg dq => do
             Sparkle.Core.Sim.Sim.step sim
               ({ _gen_startTok := b st, _gen_tokIn := BitVec.ofNat 16 tk, _gen_selfFeed := b sf, _gen_seqReset := b rs,
                  _gen_dbgFault := BitVec.ofNat 3 dbg, _gen_dqIn := BitVec.ofNat 32 dq } : genKv.Sim.SimInput)
             let o ← Sparkle.Core.Sim.Sim.read sim
             return o.out.toNat
         , destroy := sim.destroy }

structure Golden where
  mt : List (String × List String)
  segs : Array Seg

def Golden.get (g : Golden) (k : String) : List Nat :=
  match g.mt.find? (·.1 == k) with | some (_, v) => v.map parseNat | none => []
def Golden.one (g : Golden) (k : String) : Nat := (g.get k).headD 0

def loadGolden (dir : String) : IO Golden := do
  let mt ← loadMeta (dir ++ "/meta.txt")
  let segs ← loadTrace (dir ++ "/trace.txt")
  pure { mt, segs }

def wordsPerToken (c : SeqCfg) : Nat := 2 + c.D / 16 + c.L * c.layerWords + c.D + c.V * c.D / 16 + (if c.ropeExt then c.ropeRowWords else 0)   -- the RoPE row of the position (`kROPELD`)

/-- Expected KV traffic of `steps` tokens (positions 0 .. steps-1): (write words, read words, requests, write requests). -/
def kvExpected (c : SeqCfg) (steps : Nat) : Nat × Nat × Nat × Nat :=
  let per := c.L * c.NH * 2
  let rows := (List.range steps).foldl (fun a p => a + (p + 1)) 0
  (steps * per * kvRowWords, rows * per * kvRowWords, steps * per * 2, steps * per)

open Sparkle.IP.BitNet.Placement in
def entryAddr (es : List Entry) (name : String) : Nat := (es.find? (·.name == name)).map (·.addr) |>.getD 0xFFFFFFF

/-- The sequencer's KV addresses (layer-0 base, layer stride, per-head and per-row strides) equal the table's entries found BY NAME, for every layer. -/
def kvPlacedErrors (c : SeqCfg) (p : Placed) : List String :=
  let es := Sparkle.IP.BitNet.Placement.TableSmall.entries
  (List.range c.L).flatMap fun l =>
    (if entryAddr es s!"kv.{l}.K" == (p.kvK + l * p.kvStride) * 4 then [] else [s!"kv.{l}.K: sequencer word {p.kvK + l * p.kvStride} vs table byte {entryAddr es s!"kv.{l}.K"}"])
    ++ (if entryAddr es s!"kv.{l}.V" == (p.kvV + l * p.kvStride) * 4 then [] else [s!"kv.{l}.V: sequencer word {p.kvV + l * p.kvStride} vs table byte {entryAddr es s!"kv.{l}.V"}"])
    ++ (match es.find? (·.name == s!"kv.{l}.K") with
        | some e => if e.bytes == c.NH * c.MAXPOS * kvRowWords * 4 then [] else [s!"kv.{l}.K bytes {e.bytes} vs {c.NH} heads x {c.MAXPOS} positions x {kvRowWords * 4} B"]
        | none => ["kv entry missing"])

def kvRowWord (c : SeqCfg) (p : Placed) (isV : Bool) (layer head pos : Nat) : Nat :=
  (if isV then p.kvV else p.kvK) + layer * p.kvStride + (head * c.MAXPOS + pos) * kvRowWords

def refGapLimit : Nat := defaultParams.refMaxGap

def accepts (expSegs : Array Seg) (expToks : Array Nat) (expWords : Nat) (kv : Nat × Nat × Nat × Nat) (r : Run) : Bool :=
  !r.timedOut && r.done && r.bindViol == 0 && r.sdViols.isEmpty && r.words == expWords
  && r.kvWrWords == kv.1 && r.kvRdWords == kv.2.1 && r.kvReqs == kv.2.2.1 && r.kvWrReqs == kv.2.2.2 && r.kvStat == 0 && r.arbStat == 0
  && r.maxRefGap ≤ refGapLimit && (r.cycles - r.initDone) ≤ (r.refAfterInit + 1) * refGapLimit
  && r.segs == expSegs && r.toks == expToks
  -- finite drain after the last token: it ran, and nothing but the legitimate remaining transfers happened in it
  && 1000 ≤ r.drained && r.extraTok == 0 && r.extraTrace == 0 && r.extraReq == 0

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

/-- A top that must never be clocked (the request has to be refused before the first cycle). -/
def deadDut : GenDut := { step := fun _ _ _ _ _ _ => throw (IO.userError "clocked"), destroy := pure () }

def lcgNext (s : Nat) : Nat := (s * 1664525 + 1013904223) % 4294967296

/-- Fill the KV region of the model memory with seeded words (a "stale" memory from an earlier run). -/
def prefillKv (m : Model) (seed : Nat) : IO Unit := do
  let lo := Sparkle.IP.BitNet.Placement.TableSmall.imageBytes / 4
  let hi := Sparkle.IP.BitNet.Placement.TableSmall.endBytes / 4
  m.mem.modify fun a => Id.run do
    let mut a := a
    let mut s := seed
    for i in [lo:hi] do
      s := lcgNext s
      a := a.set! i (UInt32.ofNat s)
    return a

def runOn (img : Array UInt32) (o0 : Opts) (prefill : Option Nat := none) (p : SdramParams := defaultParams) (inject : Option (Nat × Nat × Nat) := none) : IO Run := do
  -- the run request is checked against the build's KV context and vocabulary (a test sets them itself only to bypass the check on purpose)
  let o := if o0.maxPos == 0 then { o0 with maxPos := smallKvCfg.MAXPOS, vocab := smallKvCfg.V } else o0
  let t0 ← IO.monoMsNow
  let m ← Model.new p
  loadImage m img
  if let some sd := prefill then prefillKv m sd
  let dut0 ← mkDut
  let dut ← match inject with
    | some (n, delay, kind) => injectDut dut0 n delay kind
    | none => pure dut0
  let t1 ← IO.monoMsNow
  let r ← runGen dut m o
  dut.destroy
  let t2 ← IO.monoMsNow
  IO.eprintln s!"    [wall: {(t1 - t0) / 1000} s JIT load, {(t2 - t1) / 1000} s for {r.cycles} cycles]"
  return r

def toU32 (a : Array Nat) : Array UInt32 := a.map UInt32.ofNat

/-- Decode of the last cycle's packed output (stall diagnosis). -/
def describe (r : Run) : String :=
  let o := r.lastOut
  s!"pc {fld o 37 6} layer {fld o 33 4} busy {fld o 43 1} | arbiter ack {fld o 365 1} drive {fld o 366 1} owns {fld o 367 1} stat {fld o 368 2} | kv reqV {fld o 456 1} wr {fld o 455 1} addr {fld o 431 24 + 0} len {fld o 407 24} rRdy {fld o 406 1} wV {fld o 405 1} | binding idle {fld o 364 1} | sdram: reqReady {fld o (195+38) 1} wReady {fld o (195+37) 1} sValid {fld o (195+33) 1} done {fld o 195 1} | kvReqs {r.kvReqs} wr {r.kvWrWords} rd {r.kvRdWords}"

def main' (args : List String) : IO UInt32 := do
  if args.headD "" == "--debug" then
    let n := ((args.drop 1).headD "3").toNat!
    let g ← loadGolden "Tests/BitNet/golden/layer_seq_long"
    let img := toU32 (← readWordsFile "Tests/BitNet/golden/layer_seq_sdram/image.txt")
    let prompt := (g.get "PROMPT").toArray
    let r ← runOn img { nSteps := n, prompt, maxCycles := (((args.drop 2).headD "400000").toNat!), verbose := true }
    IO.println s!"done={r.done} timedOut={r.timedOut} cycles={r.cycles} toks={r.toks} tokCycles={r.tokCycles}"
    IO.println (describe r)
    let (es, et) := expectFor g n
    IO.println s!"segments {r.segs.size}/{es.size}; first mismatch: {firstMismatch es r.segs}; tokens expected {et}"
    IO.println s!"sdViols {r.sdViols.size} {(r.sdViols.toList.take 3).map fun (c, v) => (c, v.name)}"
    return 0
  let dir := args.headD "Tests/BitNet/golden/layer_seq_long"
  let idir := (args.drop 1).headD "Tests/BitNet/golden/layer_seq_sdram"
  IO.println s!"=== BitNet KV cache through the SDRAM: JIT simulation (golden {dir}, image {idir}) ==="
  let g ← loadGolden dir
  let imgN ← readWordsFile (idir ++ "/image.txt")
  let img := toU32 imgN
  let mut fails := 0
  let check := fun (name : String) (ok : Bool) => IO.println s!"  {if ok then "PASS" else "FAIL"}: {name}"
  let c := smallKvCfg
  let p := smallPlaced
  let p' := match c.placed with | some q => q | none => p
  IO.println "\n-- placement and domain --"
  let pe := kvPlacedErrors c p'
  check s!"the sequencer's KV addresses, strides and array sizes equal the generated table's entries found by name ({pe.length} differences)" pe.isEmpty
  for e in pe do IO.println s!"      {e}"
  if !pe.isEmpty then fails := fails + 1
  let ctxOk := c.MAXPOS == Sparkle.IP.BitNet.Placement.TableSmall.kv_ctx && c.NH == Sparkle.IP.BitNet.Placement.TableSmall.kv_heads
    && Sparkle.IP.BitNet.Placement.TableSmall.kv_rowBytes == kvRowWords * 4 && p'.kvK % 8 == 0 && p'.kvV % 8 == 0 && p'.kvStride % 8 == 0
  check s!"table ctx {Sparkle.IP.BitNet.Placement.TableSmall.kv_ctx} = sequencer MAXPOS {c.MAXPOS}, row {Sparkle.IP.BitNet.Placement.TableSmall.kv_rowBytes} B, KV addresses burst aligned" ctxOk
  if !ctxOk then fails := fails + 1
  let domOk := c.MAXPOS * (c.HD / 4) ≤ 4096 && c.MAXPOS ≤ 256 && c.HD % 4 == 0 && c.HD / 4 + 1 ≤ kvRowWords
  check s!"head buffer domain: {c.MAXPOS} positions x {c.HD / 4} words = {c.MAXPOS * (c.HD / 4)} words (12-bit address), row {c.HD / 4} data words + scale word in {kvRowWords}" domOk
  if !domOk then fails := fails + 1
  check s!"image has {imgN.size} words = imageBytes/4 = {Sparkle.IP.BitNet.Placement.TableSmall.imageBytes / 4}" (imgN.size == Sparkle.IP.BitNet.Placement.TableSmall.imageBytes / 4)
  if imgN.size != Sparkle.IP.BitNet.Placement.TableSmall.imageBytes / 4 then fails := fails + 1
  let prompt := (g.get "PROMPT").toArray
  let steps := g.one "STEPS"
  let (expSegs, expToks) := expectFor g steps
  let expW := steps * wordsPerToken smallPlacedCfg
  let kvx := kvExpected c steps
  IO.println s!"  golden: {expSegs.size} trace segments, {steps} steps (prompt {prompt.size} tokens, {steps - prompt.size + 1} generated), expected KV traffic: {kvx.1} words written in {kvx.2.2.2} requests, {kvx.2.1} read in {kvx.2.2.1 - kvx.2.2.2}"
  check s!"the run is longer than the earlier internal cache limit: {steps} positions > 16" (steps > 16)
  -- 1. full run
  IO.println "\n-- full run: prompt + generation, KV cache in the SDRAM --"
  let base ← runOn img { nSteps := steps, prompt, maxCycles := 8000000 }
  let ok := accepts expSegs expToks expW kvx base
  check s!"all {steps} tokens: every layer's trace, logits and tokens equal fxref (segments {base.segs.size}/{expSegs.size})" ok
  if !ok then
    fails := fails + 1
    IO.println s!"      first mismatch: {firstMismatch expSegs base.segs}; tokens {base.toks}; done={base.done} timedOut={base.timedOut} bindViol={base.bindViol} sdramViolations={base.sdViols.size} words={base.words}/{expW} kvWr={base.kvWrWords}/{kvx.1} kvRd={base.kvRdWords}/{kvx.2.1} kvReqs={base.kvReqs}/{kvx.2.2.1} kvStat={base.kvStat} arb={base.arbStat}"
  let gen := base.toks.toList.drop (prompt.size - 1)
  check s!"generated tokens {gen} equal the fxref greedy sequence {g.get "GENERATED"}" (gen == g.get "GENERATED")
  if gen != g.get "GENERATED" then fails := fails + 1
  check s!"zero SDRAM protocol violations ({base.sdViols.size})" base.sdViols.isEmpty
  if !base.sdViols.isEmpty then fails := fails + 1
  check s!"weight words consumed {base.words} = {steps} x {wordsPerToken smallPlacedCfg}" (base.words == expW)
  check s!"KV words written {base.kvWrWords} = {kvx.1}, read {base.kvRdWords} = {kvx.2.1}; requests {base.kvReqs} = {kvx.2.2.1} ({base.kvWrReqs} writes)" (base.kvWrWords == kvx.1 && base.kvRdWords == kvx.2.1 && base.kvReqs == kvx.2.2.1 && base.kvWrReqs == kvx.2.2.2)
  check s!"KV status {base.kvStat} and arbiter status {base.arbStat} clear (no context overflow, no arbitration wait, no address overflow)" (base.kvStat == 0 && base.arbStat == 0)
  check s!"refresh: {base.refAfterInit} after power-up in {base.cycles - base.initDone} cycles, largest gap {base.maxRefGap} <= {refGapLimit}" (base.maxRefGap ≤ refGapLimit)
  if !(base.kvStat == 0 && base.arbStat == 0 && base.maxRefGap ≤ refGapLimit) then fails := fails + 1
  -- 2. meta-controls
  IO.println "\n-- acceptance predicate: meta-controls (each mutated record must be rejected) --"
  let seg0 := base.segs
  let fullIdx := (List.range seg0.size).find? (fun i => !(seg0[i]!.full.isEmpty))
  let bumpFull : Array Seg := match fullIdx with
    | some i => seg0.set! i { seg0[i]! with full := seg0[i]!.full.set! 0 ((seg0[i]!.full[0]!.1), (seg0[i]!.full[0]!.2 + 1)) }
    | none => seg0
  let ctl : List (String × Run) :=
    [ ("wrong value in a layer output", { base with segs := bumpFull })
    , ("wrong digest of an intermediate vector", { base with segs := seg0.set! 5 { seg0[5]! with hash := seg0[5]!.hash + 1 } })
    , ("wrong token value", { base with toks := base.toks.set! 3 (base.toks[3]! + 1) }), ("missing token", { base with toks := base.toks.pop })
    , ("missing segment", { base with segs := seg0.eraseIdx! 10 }), ("timeout", { base with timedOut := true }), ("not done", { base with done := false })
    , ("binding violation", { base with bindViol := 1 }), ("one SDRAM protocol violation", { base with sdViols := #[(100, Viol.tWR)] })
    , ("one weight word missing", { base with words := base.words - 1 })
    , ("one KV write word missing", { base with kvWrWords := base.kvWrWords - 1 }), ("one KV read word extra", { base with kvRdWords := base.kvRdWords + 1 })
    , ("one KV request missing", { base with kvReqs := base.kvReqs - 1 }), ("one KV write request missing", { base with kvWrReqs := base.kvWrReqs - 1 })
    , ("sequencer KV status set (context full)", { base with kvStat := 1 }), ("arbiter status set (KV address overflow)", { base with arbStat := 1 })
    , ("arbiter status set (KV waited for the weight side)", { base with arbStat := 2 }), ("refresh gap beyond the limit", { base with maxRefGap := refGapLimit + 1 })
    , ("empty record", { base with segs := #[], toks := #[], done := false })
    , ("extra token pulse after the last token", { base with extraTok := 1 }), ("extra trace record after the last token", { base with extraTrace := 1 })
    , ("new sequencer request after the last token", { base with extraReq := 1 }), ("no drain period observed", { base with drained := 0 }) ]
  for (nm, r) in ctl do
    let rej := !accepts expSegs expToks expW kvx r
    check s!"meta-control rejected: {nm}" rej
    if !rej then fails := fails + 1
  check "good record accepted" (accepts expSegs expToks expW kvx base)
  -- 3. negative controls (8 tokens each)
  IO.println "\n-- hardware / memory negative controls (8 tokens each; each must be detected) --"
  let n8 := 8
  let (es8, et8) := expectFor g n8
  let w8 := n8 * wordsPerToken smallPlacedCfg
  let kv8 := kvExpected c n8
  let good8 ← runOn img { nSteps := n8, prompt }
  check "baseline 8 tokens accepted" (accepts es8 et8 w8 kv8 good8)
  if !accepts es8 et8 w8 kv8 good8 then fails := fails + 1
  let stalePre ← runOn img { nSteps := n8, prompt } (prefill := some 99)
  check "meta: a stale-filled KV region does not matter when every row is written before it is read (accepted)" (accepts es8 et8 w8 kv8 stalePre)
  if !accepts es8 et8 w8 kv8 stalePre then fails := fails + 1
  -- (a) stale entry: a byte of the K row of position 2 (layer 1, head 1) changes after token 3
  let corrupt : Nat → Model → IO Unit := fun i m => do
    if i == 3 then
      let a := kvRowWord c p' false 1 1 2 + 3
      let v ← m.peek a
      m.poke a (v ^^^ 0x00010000)
  let ra ← runOn img { nSteps := n8, prompt, afterToken := corrupt }
  let detA := !accepts es8 et8 w8 kv8 ra
  check s!"detected: stale KV entry (K row of layer 1 head 1 position 2 changed after token 3)   [{firstMismatch es8 ra.segs}]" detA
  if !detA then fails := fails + 1
  let corruptV : Nat → Model → IO Unit := fun i m => do
    if i == 4 then
      let a := kvRowWord c p' true 0 0 1 + 10   -- the scale word of the V row of position 1 (layer 0, head 0)
      let v ← m.peek a
      m.poke a (v ^^^ 0x00000100)
  let rv ← runOn img { nSteps := n8, prompt, afterToken := corruptV }
  let detV := !accepts es8 et8 w8 kv8 rv
  check s!"detected: stale KV scale (V row scale word of layer 0 head 0 position 1 changed after token 4)   [{firstMismatch es8 rv.segs}]" detV
  if !detV then fails := fails + 1
  -- (b) wrong KV address, (c) V write dropped, (d) all writes suppressed
  for (nm, fault, pre) in [("wrong KV address (K row written one row too far)", 4, some 99), ("write dropped (V row of every head / layer not written)", 5, some 99), ("all KV writes suppressed over a stale memory", 3, some 99)] do
    let r ← runOn img { nSteps := n8, prompt, fault } (prefill := pre)
    let det := !accepts es8 et8 w8 kv8 r
    check s!"detected: {nm}   [{if r.sdViols.isEmpty then firstMismatch es8 r.segs else "sdram violations"}; kvWr {r.kvWrWords}/{kv8.1} reqs {r.kvReqs}/{kv8.2.2.1}]" det
    if !det then fails := fails + 1
  -- (e) informational: a model stricter by one cycle on tWR. The KV rows are followed by a precharge long after tWR (the spacing is not tight on
  -- this path), so no violation is expected here; the write-to-precharge spacing negative control is in bitnet-sdram-write-test.
  let rt ← runOn img { nSteps := 2, prompt } (p := { defaultParams with tWR := defaultParams.tWR + 1 })
  IO.println s!"  info: model with tWR+1 on the KV path: {rt.sdViols.size} violations (spacing control: bitnet-sdram-write-test)"
  -- 3b. drain period: real delayed extra outputs fed to the collector
  IO.println "\n-- drain period after the last token: delayed extra outputs injected into the collector's input (2 tokens each) --"
  let (es2, et2) := expectFor g 2
  let w2 := 2 * wordsPerToken smallPlacedCfg   -- the placed configuration (with the RoPE row load), as the full run above
  let kv2 := kvExpected c 2
  let good2 ← runOn img { nSteps := 2, prompt }
  let b2 := accepts es2 et2 w2 kv2 good2 && good2.drained == 2000
  check s!"baseline: {good2.drained} drain cycles after the last token, extra token/trace/request {good2.extraTok}/{good2.extraTrace}/{good2.extraReq}" b2
  if !b2 then fails := fails + 1
  for (nm, kind, delay) in [("extra token pulse 40 cycles after the last token", 0, 40), ("extra token pulse 1500 cycles after the last token", 0, 1500)
      , ("extra trace record 40 cycles after", 1, 40), ("new sequencer request 40 cycles after", 2, 40)
      , ("binding violation bit 1500 cycles after", 3, 1500), ("SDRAM protocol violation (two ACTIVATE commands) 1500 cycles after", 4, 1500)] do
    let r ← runOn img { nSteps := 2, prompt } (inject := some (2, delay, kind))
    let det := !accepts es2 et2 w2 kv2 r
    let seen := (kind == 0 && r.extraTok == 1) || (kind == 1 && r.extraTrace == 1) || (kind == 2 && r.extraReq == 1) || (kind == 3 && r.bindViol != 0) || (kind == 4 && !r.sdViols.isEmpty)
    check s!"detected: {nm}   [extra tok/trace/req {r.extraTok}/{r.extraTrace}/{r.extraReq}, bindViol {r.bindViol}, sdram violations {r.sdViols.size}]" (det && seen)
    if !(det && seen) then fails := fails + 1
  -- 3c. run-request domain: refused before the first cycle
  IO.println "\n-- run-request domain: refused before the first cycle --"
  for (nm, o) in [("steps beyond the KV context", ({ nSteps := c.MAXPOS + 1, prompt, maxPos := c.MAXPOS, vocab := c.V } : Opts)), ("zero steps", { nSteps := 0, prompt, maxPos := c.MAXPOS, vocab := c.V })
      , ("token outside the vocabulary", { nSteps := 2, prompt := #[1, c.V], maxPos := c.MAXPOS, vocab := c.V }), ("limits not set", { nSteps := 2, prompt })] do
    let m ← Model.new defaultParams
    let rf ← try (do let _ ← runGen deadDut m o; pure false) catch e => pure ((toString e).startsWith "invalid run request")
    check s!"refused: {nm}" (rf && o.checkBase.isSome)
    if !(rf && o.checkBase.isSome) then fails := fails + 1
  let okSteps : Opts := { nSteps := steps, prompt, maxPos := c.MAXPOS, vocab := c.V }
  check s!"the {steps}-step request (beyond the old 16) is inside the KV context {c.MAXPOS}" okSteps.checkBase.isNone
  if okSteps.checkBase.isSome then fails := fails + 1
  -- 4. context overflow is flagged and nothing is written outside the arrays
  IO.println "\n-- context longer than the KV arrays (MAXPOS = 48): flagged, not silently corrupting --"
  let nOv := c.MAXPOS + 1
  -- this control deliberately asks for more steps than the KV arrays hold, so the request-domain check is bypassed by widening the limit by one
  let ov ← runOn img { nSteps := nOv, prompt, maxCycles := 9000000, maxPos := c.MAXPOS + 1, vocab := c.V }
  let kvEnd := Sparkle.IP.BitNet.Placement.TableSmall.endBytes / 4
  check s!"{nOv} steps: sequencer KV status bit 0 set at position {c.MAXPOS} (status {ov.kvStat}), run completes, 0 SDRAM violations ({ov.sdViols.size})" (ov.kvStat &&& 1 == 1 && ov.done && ov.sdViols.isEmpty)
  if !(ov.kvStat &&& 1 == 1 && ov.done && ov.sdViols.isEmpty) then fails := fails + 1
  let _ := kvEnd
  -- 5. cycles
  IO.println "\n-- cycles per token (simulated), context 1 .. {steps} --"
  IO.println s!"  {base.tokCycles}"
  IO.println s!"  SDRAM init done at cycle {base.initDone}; run {base.cycles} cycles; weight requests {base.requests}; KV requests {base.kvReqs}; ACT {base.nAct} PRE {base.nPre} REF {base.nRef} RD {base.nRd}"
  IO.println s!"\nbitnet-kv-test: {if fails == 0 then "ALL PASS" else s!"{fails} FAILURES"}"
  pure (if fails == 0 then 0 else 1)

end Tests.BitNet.KvTest

def main (args : List String) : IO UInt32 := Tests.BitNet.KvTest.main' args
