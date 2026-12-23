/-
  BitNet layer sequencer — JIT simulation test (`IP/BitNet/Seq/LayerSeq.lean`).

  Runs the sequencer on a SEEDED SYNTHETIC small model (`Tests/BitNet/golden/layer_seq/`, produced by
  `notes/bitnet-tang20k/layerseq/gen_golden.py` through `fxref.py`; no model weights).  The weight image is served through the
  abstract weight port by an in-memory model (request base/len, ready/valid word stream, optional waits).  The sequencer runs the
  prompt token by token and then generates tokens (its own argmax fed back), with the KV cache growing per token.

  Compared bit for bit with the fxref trace (every intermediate vector of every layer: tag, count, hash; the per-layer outputs,
  the logits and the tokens in full).  One pure acceptance predicate `accepts`; meta-controls (wrong value / digest / token, missing or
  extra token / segment, reordered, timeout, not done, protocol violation) must be rejected; hardware negative controls (skipped
  residual, wrong layer weights, stale KV entry, shifted weight stream) must be detected.

  Run:  lake exe layer-seq-test [GOLDEN_DIR]        (default Tests/BitNet/golden/layer_seq)
-/

import Sparkle
import IP.BitNet.Seq.LayerSeq
import Sparkle.Core.JIT
import Sparkle.Core.SimTyped

-- the sequencer's design is compiled by `#sim` at this depth (the op program and the let chain of `layerSeqKV` are long)
set_option maxRecDepth 100000

open Sparkle.Core.Domain
open Sparkle.Core.Signal
open Sparkle.Core.JIT
open Sparkle.IP.BitNet.Seq

namespace Sparkle.Tests.BitNet.LayerSeqTest

abbrev D := defaultDomain

def seqTop (startTok : Signal D Bool) (tokIn : Signal D (BitVec 16)) (selfFeed : Signal D Bool) (seqReset : Signal D Bool)
    (reqAck : Signal D Bool) (wValid : Signal D Bool) (wData : Signal D (BitVec 32)) (dbgFault : Signal D (BitVec 3)) :=
  layerSeq smallCfg startTok tokIn selfFeed seqReset reqAck wValid wData dbgFault
#synthesizeVerilog seqTop
#sim seqTop

-- ---------------------------------------------------------------------------------------------
-- golden files
-- ---------------------------------------------------------------------------------------------

structure Seg where
  tok : Nat
  layer : Nat
  tag : Nat
  count : Nat
  hash : Nat
  full : Array (Int × Int)
  deriving BEq, Repr, Inhabited

def hashStep (h idx : Nat) (v : Int) : Nat :=
  (h * 1000003 + idx * 4294967296 + (v % 4294967296).toNat + 1) % (2 ^ 61 - 1)

def fullTags : List Nat := [23, 25, 26]      -- XD (layer outputs), LG (logits), TOK

def parseInt (s : String) : Int := match s.toInt? with | some v => v | none => 0
def parseNat (s : String) : Nat := match s.toNat? with | some v => v | none => 0
def words' (l : String) : List String := (l.splitOn " ").filter (· ≠ "")

structure Golden where
  mt : List (String × List String)
  words : Array Nat
  segs : Array Seg

def Golden.get (g : Golden) (k : String) : List Nat :=
  match g.mt.find? (·.1 == k) with | some (_, v) => v.map parseNat | none => []
def Golden.one (g : Golden) (k : String) : Nat := (g.get k).headD 0

def hexNat (s : String) : Nat := s.foldl (fun a c => a * 16 + (if c.isDigit then c.toNat - 48 else c.toNat - 87)) 0

def loadGolden (dir : String) : IO Golden := do
  let metaTxt ← IO.FS.readFile (dir ++ "/meta.txt")
  let metaL := (metaTxt.splitOn "\n").filterMap fun l =>
    match words' l with | k :: vs => some (k, vs) | [] => none
  let wTxt ← IO.FS.readFile (dir ++ "/weights.txt")
  let mut ws : Array Nat := #[]
  for l in wTxt.splitOn "\n" do
    for w in words' l do ws := ws.push (hexNat w)
  let tTxt ← IO.FS.readFile (dir ++ "/trace.txt")
  let lines := (tTxt.splitOn "\n").filter (· ≠ "") |>.toArray
  let mut segs : Array Seg := #[]
  let mut i := 0
  while i < lines.size do
    match words' lines[i]! with
    | "S" :: tok :: lay :: tag :: cnt :: h :: full :: _ =>
      let n := parseNat cnt
      let mut fv : Array (Int × Int) := #[]
      if parseNat full == 1 then
        for j in [0:n] do
          match words' lines[i + 1 + j]! with
          | a :: b :: _ => fv := fv.push (parseInt a, parseInt b)
          | _ => pure ()
        i := i + n
      segs := segs.push { tok := parseNat tok, layer := parseNat lay, tag := parseNat tag, count := n, hash := parseNat h, full := fv }
    | _ => pure ()
    i := i + 1
  pure { mt := metaL, words := ws, segs }

-- ---------------------------------------------------------------------------------------------
-- configuration cross-check: the compiled-in constants must equal the golden meta
-- ---------------------------------------------------------------------------------------------

def cfgErrors (g : Golden) (c : SeqCfg) : List String :=
  let chk : List (String × Nat × Nat) :=
    [("D", c.D, g.one "D"), ("NH", c.NH, g.one "NH"), ("HD", c.HD, g.one "HD"), ("FFN", c.FFN, g.one "FFN"), ("V", c.V, g.one "V"),
     ("L", c.L, g.one "L"), ("MAXPOS", c.MAXPOS, g.one "MAXPOS"), ("epsD", c.epsD, g.one "epsD"), ("epsF", c.epsF, g.one "epsF"),
     ("CS", c.cs, g.one "CS"), ("G_BASE", c.gBase, g.one "G_BASE"), ("FN_BASE", c.finalNorm, g.one "FN_BASE"),
     ("EMB_BASE", c.embBase, g.one "EMB_BASE"), ("LAYER_BASE", c.layerBase, g.one "LAYER_BASE"),
     ("LAYER_WORDS", c.layerWords, g.one "LAYER_WORDS"), ("NWORDS", c.totalWords, g.one "NWORDS"), ("NWORDS(file)", g.words.size, g.one "NWORDS"),
     ("OFF_Q", c.offQ, g.one "OFF_Q"), ("OFF_K", c.offK, g.one "OFF_K"), ("OFF_V", c.offV, g.one "OFF_V"),
     ("OFF_SUBLN", c.offSubln, g.one "OFF_SUBLN"), ("OFF_O", c.offO, g.one "OFF_O"), ("OFF_FFN_NORM", c.offFfnNorm, g.one "OFF_FFN_NORM"),
     ("OFF_UP", c.offUp, g.one "OFF_UP"), ("OFF_FFN_SUBLN", c.offFfnSubln, g.one "OFF_FFN_SUBLN"), ("OFF_DOWN", c.offDown, g.one "OFF_DOWN"),
     ("TAG_HA", tHA, g.one "TAG_HA"), ("TAG_XA", tXA, g.one "TAG_XA"), ("TAG_Q", tQ, g.one "TAG_Q"), ("TAG_QR", tQR, g.one "TAG_QR"),
     ("TAG_QA", tQA, g.one "TAG_QA"), ("TAG_KA", tKA, g.one "TAG_KA"), ("TAG_VA", tVA, g.one "TAG_VA"), ("TAG_SC", tSC, g.one "TAG_SC"),
     ("TAG_Y", tY, g.one "TAG_Y"), ("TAG_HS", tHS, g.one "TAG_HS"), ("TAG_XO", tXO, g.one "TAG_XO"), ("TAG_HF", tHF, g.one "TAG_HF"),
     ("TAG_U2", tU2, g.one "TAG_U2"), ("TAG_HG", tHG, g.one "TAG_HG"), ("TAG_XD", tXD, g.one "TAG_XD"), ("TAG_HN", tHN, g.one "TAG_HN"),
     ("TAG_LG", tLG, g.one "TAG_LG"), ("TAG_TOK", tTOK, g.one "TAG_TOK"), ("TAG_EMB", tEMB, g.one "TAG_EMB")]
  chk.filterMap fun (n, a, b) => if a == b then none else some s!"{n}: compiled {a} vs golden {b}"

-- ---------------------------------------------------------------------------------------------
-- simulation driver with the in-memory weight model
-- ---------------------------------------------------------------------------------------------

structure Run where
  segs : Array Seg
  toks : Array Nat
  tokCycles : Array Nat
  ops : Array (Array (Nat × Nat))       -- per token: (pc, cycle relative to the start pulse) at every pc change
  violations : Nat
  done : Bool
  timedOut : Bool
  words : Nat
  steps : Nat
  extra : Nat          -- token / trace / weight-request events observed after the last token (drain phase)

def fld (n lo w : Nat) : Nat := (n >>> lo) % 2 ^ w

/-- Output layout (LSB first): rmsReady 0, cyc 1..32, layer 33..36, pc 37..42, busy 43, tokOut 44..59, tokV 60, trVal 61..92,
    trIdx 93..108, trTag 109..114, trLayer 115..118, trV 119, wReady 120, reqLen 121..144, reqBase 145..168, reqValid 169. -/
structure Opts where
  nSteps : Nat
  prompt : Array Nat
  fault : Nat := 0
  remap : Nat → Nat := id
  memOk : Nat → Bool := fun _ => true
  maxCycles : Nat := 400000
  /-- cycles observed after the last token without a new start pulse; any token, trace or request event is a failure -/
  drain : Nat := 200
  /-- collector control: 0 none, else force an extra event onto the observed output bus in drain cycle `injectAt`
      (1 token valid, 2 trace valid, 3 weight request valid) -/
  inject : Nat := 0
  injectAt : Nat := 5

/-- Numerical / protocol domain of a run, checked on plain `Nat` values before anything is converted to a `BitVec`
    (a conversion would silently truncate). -/
def domainErrors (c : SeqCfg) (words : Array Nat) (o : Opts) : List String :=
  let errs : List (Bool × String) :=
    [ (1 ≤ o.nSteps, "no step requested")
    , (o.nSteps ≤ c.MAXPOS, s!"{o.nSteps} steps exceed the {c.MAXPOS} KV positions")
    , (o.nSteps ≤ 256, "positions beyond the 256-entry RoPE table")
    , (1 ≤ o.prompt.size, "empty prompt (the first token must be given)")
    , (o.prompt.all (· < c.V), s!"prompt token outside the vocabulary (V={c.V})")
    , (o.prompt.all (· < 65536), "prompt token does not fit 16 bits")
    , (words.size ≥ c.totalWords, s!"weight image has {words.size} words, layout needs {c.totalWords}")
    , (words.all (· < 4294967296), "weight word does not fit 32 bits")
    , (o.fault ≤ 3, s!"unknown fault hook {o.fault}")
    , (c.D % 16 == 0 && c.FFN % 16 == 0, "D and FFN must be multiples of 16")
    , (c.HD == 40, "RoPE ROM and softmax unit are generated for head size 40")
    , (c.L * c.MAXPOS * c.D < 65536, "KV cache address does not fit 16 bits") ]
  errs.filterMap fun (ok, msg) => if ok then none else some msg

def wordsPerToken (c : SeqCfg) : Nat := 2 + c.D / 16 + c.L * c.layerWords + c.D + c.V * c.D / 16

def runSeq (words : Array Nat) (o : Opts) : IO Run := do
  let errs := domainErrors smallCfg words o
  if !errs.isEmpty then throw (IO.userError s!"run configuration outside the supported domain: {errs}")
  let sim ← seqTop.Sim.load
  let mut segs : Array Seg := #[]
  let mut cur : Option Seg := none
  let mut toks : Array Nat := #[]
  let mut tokCycles : Array Nat := #[]
  let mut ops : Array (Array (Nat × Nat)) := #[]
  let mut curOps : Array (Nat × Nat) := #[]
  let mut viol := 0
  let mut running := false
  let mut stepIdx := 0
  let mut nextStart := 2
  let mut startCyc := 0
  let mut ackPending := false
  let mut handling := false
  let mut reqBase := 0
  let mut reqLen := 0
  let mut ptr := 0
  let mut remain := 0
  let mut served := 0
  let mut prevPc := 0
  let mut t := 0
  let mut timedOut := false
  let mut drainLeft := 0
  let mut drainIdx := 0
  let mut extra := 0
  while stepIdx < o.nSteps || drainLeft > 0 do
    let draining := stepIdx ≥ o.nSteps
    if !draining && t > o.maxCycles then
      timedOut := true
      break
    let startNow := !running && t ≥ nextStart && !draining
    let streaming := remain > 0
    let wv := streaming && o.memOk t
    let wd := if streaming then words.getD (o.remap ptr) 0 else 0
    let tokIn := if stepIdx < o.prompt.size then o.prompt[stepIdx]! else 0
    let inp : seqTop.Sim.SimInput :=
      { _gen_startTok := if startNow then 1#1 else 0#1, _gen_tokIn := BitVec.ofNat 16 tokIn
        _gen_selfFeed := if stepIdx < o.prompt.size then 0#1 else 1#1, _gen_seqReset := if t == 0 then 1#1 else 0#1
        _gen_reqAck := if ackPending then 1#1 else 0#1, _gen_wValid := if wv then 1#1 else 0#1
        _gen_wData := BitVec.ofNat 32 wd, _gen_dbgFault := BitVec.ofNat 3 o.fault }
    Sparkle.Core.Sim.Sim.step sim inp
    let r ← Sparkle.Core.Sim.Sim.read sim
    let mut n := r.out.toNat
    if draining then
      -- drain phase: no start pulse; the collector must see no further token, trace segment or weight request
      if o.inject != 0 && drainIdx == o.injectAt then
        n := n ||| (1 <<< (if o.inject == 1 then 60 else if o.inject == 2 then 119 else 169))
      if fld n 60 1 == 1 then extra := extra + 1
      if fld n 119 1 == 1 then extra := extra + 1
      if fld n 169 1 == 1 then extra := extra + 1
      drainLeft := drainLeft - 1; drainIdx := drainIdx + 1; t := t + 1
      continue
    -- weight port handshake (outputs of this cycle are functions of registers)
    if wv && fld n 120 1 == 1 then
      ptr := ptr + 1; remain := remain - 1; served := served + 1
    if ackPending then
      ackPending := false; handling := false
      ptr := reqBase; remain := reqLen
    else if fld n 169 1 == 1 && !handling then
      if remain != 0 then viol := viol + 1
      reqBase := fld n 145 24; reqLen := fld n 121 24
      handling := true; ackPending := true
    -- trace tap
    if fld n 119 1 == 1 then
      let layer := fld n 115 4
      let tag := fld n 109 6
      let idx := fld n 93 16
      let v : Int := let u := fld n 61 32; if u ≥ 2 ^ 31 then (u : Int) - 2 ^ 32 else (u : Int)
      let isFull := fullTags.contains tag
      match cur with
      | some s =>
        if s.tok == toks.size && s.layer == layer && s.tag == tag then
          cur := some { s with count := s.count + 1, hash := hashStep s.hash idx v, full := if isFull then s.full.push (idx, v) else s.full }
        else
          segs := segs.push s
          cur := some { tok := toks.size, layer, tag, count := 1, hash := hashStep 0 idx v, full := if isFull then #[(idx, v)] else #[] }
      | none =>
        cur := some { tok := toks.size, layer, tag, count := 1, hash := hashStep 0 idx v, full := if isFull then #[(idx, v)] else #[] }
    -- op boundaries
    let pc := fld n 37 6
    if running && pc != prevPc then curOps := curOps.push (pc, t - startCyc)
    prevPc := pc
    if startNow then
      running := true; startCyc := t; curOps := #[(0, 0)]; prevPc := 0
    if fld n 60 1 == 1 then
      toks := toks.push (fld n 44 16)
      tokCycles := tokCycles.push (t - startCyc)
      ops := ops.push curOps
      running := false; stepIdx := stepIdx + 1; nextStart := t + 3
      if stepIdx == o.nSteps then drainLeft := o.drain
    t := t + 1
  if let some s := cur then segs := segs.push s
  pure { segs, toks, tokCycles, ops, violations := viol, done := stepIdx == o.nSteps, timedOut, words := served, steps := t, extra }

-- ---------------------------------------------------------------------------------------------
-- the acceptance predicate
-- ---------------------------------------------------------------------------------------------

/-- A run is accepted iff it completed (all tokens, no timeout), the weight port protocol was respected (every request
    started only after the previous stream was fully consumed), the trace equals the fxref trace segment by segment
    (count, hash, and the values of the layer outputs / logits / tokens), the generated tokens are exactly the expected ones and
    exactly the expected number of weight words was consumed (every request fully streamed, nothing extra). -/
def accepts (expSegs : Array Seg) (expToks : Array Nat) (expWords : Nat) (r : Run) : Bool :=
  !r.timedOut && r.done && r.violations == 0 && r.extra == 0 && r.words == expWords && r.segs == expSegs && r.toks == expToks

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

def main' (args : List String) : IO UInt32 := do
  let dir := args.headD "Tests/BitNet/golden/layer_seq"
  IO.println s!"=== BitNet layer sequencer: JIT simulation (golden dir: {dir}) ==="
  let g ← loadGolden dir
  let failRef ← IO.mkRef 0
  -- every check is counted here; nothing is printed without being aggregated
  let check := fun (name : String) (ok : Bool) => do
    IO.println s!"  {if ok then "PASS" else "FAIL"}: {name}"
    if !ok then failRef.modify (· + 1)
  -- meta-control: LAYERSEQ_INVERT=short|golden|both flips the expectation of the two domain checks; the test must then exit non-zero
  let inv := (← IO.getEnv "LAYERSEQ_INVERT").getD ""
  let invShort := inv == "short" || inv == "both"
  let invGolden := inv == "golden" || inv == "both"
  if inv != "" then IO.println s!"  (meta-control active: LAYERSEQ_INVERT={inv}; this run is expected to FAIL)"
  -- 0. compiled constants vs golden
  let errs := cfgErrors g smallCfg
  check s!"compiled configuration / layout / tags equal the golden meta ({errs.length} differences)" errs.isEmpty
  for e in errs do IO.println s!"      {e}"
  let prompt := (g.get "PROMPT").toArray
  let steps := g.one "STEPS"
  let (expSegs, expToks) := expectFor g steps
  let expW := steps * wordsPerToken smallCfg
  IO.println s!"  golden: {g.words.size} weight words, {expSegs.size} trace segments, {steps} steps, prompt {prompt}, expected tokens {expToks}"
  -- 1. full run
  IO.println "\n-- full run: prompt + generation, weights at one word per cycle --"
  let base ← runSeq g.words { nSteps := steps, prompt }
  let ok := accepts expSegs expToks expW base
  check s!"all {steps} tokens: trace of every layer, logits and tokens equal fxref (segments {base.segs.size}/{expSegs.size})" ok
  if !ok then
    IO.println s!"      first mismatch: {firstMismatch expSegs base.segs}; tokens {base.toks}; done={base.done} timedOut={base.timedOut} violations={base.violations}"
  let gen := base.toks.toList.drop (prompt.size - 1)
  IO.println s!"  generated tokens: {gen} (expected {(g.get "GENERATED")})"
  check "generated token sequence equals the fxref greedy sequence" (gen == g.get "GENERATED")
  check s!"weight words served = {base.words} = {steps} x {wordsPerToken smallCfg} (every request streamed completely)" (base.words == expW)
  -- 2. waits on the weight port
  IO.println "\n-- weight port with waits (pseudo-random 50% duty), 3 tokens --"
  let memRand : Nat → Bool := fun t => ((t * 1103515245 + 12345) / 65536) % 2 == 0
  let (es3, et3) := expectFor g 3
  let slow ← runSeq g.words { nSteps := 3, prompt, memOk := memRand, maxCycles := 800000 }
  let okS := accepts es3 et3 (3 * wordsPerToken smallCfg) slow
  check s!"3 tokens with a 50% duty weight stream equal fxref ({slow.tokCycles} cycles per token)" okS
  if !okS then IO.println s!"      {firstMismatch es3 slow.segs}"
  -- 2b. out-of-domain configurations are rejected before any BitVec conversion
  IO.println "\n-- domain validation --"
  let badOpts : List (String × Opts) :=
    [ ("zero steps", { nSteps := 0, prompt }), ("more steps than KV positions", { nSteps := smallCfg.MAXPOS + 1, prompt })
    , ("empty prompt", { nSteps := 1, prompt := #[] }), ("token outside the vocabulary", { nSteps := 1, prompt := #[smallCfg.V] })
    , ("token wider than 16 bits", { nSteps := 1, prompt := #[70000] }), ("unknown fault hook", { nSteps := 1, prompt, fault := 4 }) ]
  for (nm, op) in badOpts do
    let rejected := !(domainErrors smallCfg g.words op).isEmpty
    check s!"out-of-domain run rejected: {nm}" rejected
  let shortRej := !(domainErrors smallCfg (g.words.extract 0 100) { nSteps := 1, prompt }).isEmpty
  check "short weight image rejected" (if invShort then !shortRej else shortRej)
  let goldIn := (domainErrors smallCfg g.words { nSteps := steps, prompt }).isEmpty
  check "the golden configuration is in the domain" (if invGolden then !goldIn else goldIn)
  -- 3. meta-controls of the predicate
  IO.println "\n-- acceptance predicate: meta-controls --"
  let mut ctl : List (String × Run) := []
  let seg0 := base.segs
  let fullIdx := (List.range seg0.size).find? (fun i => !(seg0[i]!.full.isEmpty))
  let bumpFull : Array Seg := match fullIdx with
    | some i => seg0.set! i { seg0[i]! with full := seg0[i]!.full.set! 0 ((seg0[i]!.full[0]!.1), (seg0[i]!.full[0]!.2 + 1)) }
    | none => seg0
  ctl := ctl ++ [("wrong value in a layer output", { base with segs := bumpFull })]
  ctl := ctl ++ [("wrong digest of an intermediate vector", { base with segs := seg0.set! 5 { seg0[5]! with hash := seg0[5]!.hash + 1 } })]
  ctl := ctl ++ [("wrong count", { base with segs := seg0.set! 7 { seg0[7]! with count := seg0[7]!.count + 1 } })]
  ctl := ctl ++ [("wrong token value", { base with toks := base.toks.set! 3 (base.toks[3]! + 1) })]
  ctl := ctl ++ [("missing token", { base with toks := base.toks.pop })]
  ctl := ctl ++ [("extra token", { base with toks := base.toks.push 0 })]
  ctl := ctl ++ [("extra event after the last token (record)", { base with extra := 1 })]
  ctl := ctl ++ [("missing segment", { base with segs := seg0.eraseIdx! 10 })]
  ctl := ctl ++ [("extra (duplicated) segment", { base with segs := seg0.insertIdx! 10 seg0[10]! })]
  ctl := ctl ++ [("reordered segments", { base with segs := (seg0.set! 3 seg0[4]!).set! 4 seg0[3]! })]
  ctl := ctl ++ [("timeout", { base with timedOut := true })]
  ctl := ctl ++ [("not done", { base with done := false })]
  ctl := ctl ++ [("weight-port protocol violation", { base with violations := 1 })]
  ctl := ctl ++ [("one weight word missing", { base with words := base.words - 1 })]
  ctl := ctl ++ [("one weight word extra", { base with words := base.words + 1 })]
  ctl := ctl ++ [("empty record", { base with segs := #[], toks := #[], done := false })]
  for (nm, r) in ctl do
    let rej := !accepts expSegs expToks expW r
    check s!"meta-control rejected: {nm}" rej
  check "good record accepted" (accepts expSegs expToks expW base)
  -- 4. hardware negative controls
  IO.println "\n-- hardware negative controls (2 tokens each; each must be detected) --"
  let (es2, et2) := expectFor g 2
  let good2 ← runSeq g.words { nSteps := 2, prompt }
  check "baseline 2 tokens accepted" (accepts es2 et2 (2 * wordsPerToken smallCfg) good2)
  let layerWords := smallCfg.layerWords
  let lbase := smallCfg.layerBase
  let negs : List (String × Opts) :=
    [ ("skipped attention residual", { nSteps := 2, prompt, fault := 1 })
    , ("skipped FFN residual", { nSteps := 2, prompt, fault := 2 })
    , ("stale KV entry (cache append suppressed)", { nSteps := 2, prompt, fault := 3 })
    , ("wrong layer weights (layer 1 served with layer 0 weights)",
        { nSteps := 2, prompt, remap := fun a => if a ≥ lbase + layerWords then a - layerWords else a })
    , ("weight stream shifted by one word", { nSteps := 2, prompt, remap := fun a => a + 1 }) ]
  for (nm, op) in negs do
    let r ← runSeq g.words op
    let det := !accepts es2 et2 (2 * wordsPerToken smallCfg) r
    check s!"detected: {nm}   [{firstMismatch es2 r.segs}]" det
  -- 4b. drain-phase collector controls: an extra event is forced onto the observed bus after the last token
  IO.println "\n-- drain phase: collector controls (event injected after the last token must be detected by the collector) --"
  check s!"baseline drain: no event in {200} cycles after the last token (extra={good2.extra})" (good2.extra == 0)
  for (nm, k) in [("extra token output", 1), ("extra trace segment", 2), ("extra weight request", 3)] do
    let r ← runSeq g.words { nSteps := 2, prompt, inject := k }
    check s!"collector detected: {nm} after the last token (extra={r.extra}, accepted={accepts es2 et2 (2 * wordsPerToken smallCfg) r})" (r.extra ≥ 1 && !accepts es2 et2 (2 * wordsPerToken smallCfg) r)
  -- 5. cycles
  IO.println "\n-- cycles (simulated, weights at one word per cycle) --"
  IO.println s!"  cycles per token (start pulse to token valid): {base.tokCycles}"
  for ti in [0, steps - 1] do
    let o := base.ops[ti]!
    let tot := base.tokCycles[ti]!
    IO.println s!"  token {ti} (context {ti + 1} positions), total {tot} cycles; op entry cycles (pc, cycle):"
    IO.println s!"    {o.toList}"
  let fails ← failRef.get
  IO.println s!"\nlayer-seq-test: {if fails == 0 then "ALL PASS" else s!"{fails} FAILURES"}"
  pure (if fails == 0 then 0 else 1)

end Sparkle.Tests.BitNet.LayerSeqTest

def main (args : List String) : IO UInt32 := Sparkle.Tests.BitNet.LayerSeqTest.main' args
