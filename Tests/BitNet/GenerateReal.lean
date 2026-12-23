/-
  BitNet generation through the SDRAM path on the REAL configuration — LOCAL evidence run (not in CI; needs the packed image of the
  real model and an fxref reference trace, neither of which is in the repository).

    bitnet-generate-real IMAGE.bin GOLDEN_DIR [--dump LOGITS.bin] [--maxsteps N]
    bitnet-generate-real --serve IMAGE.bin           (one PROMPT frame on stdin, one GENERATED frame on stdout; see pc_host.py)

  IMAGE.bin: `memmap.py pack MODEL --out IMAGE.bin` (the placement packer; the table in `Placement/Table.lean` addresses it).
  GOLDEN_DIR: `real_golden.py` output (meta.txt, trace.txt: layer outputs, logits and tokens of every step from fxref).
  Compared: for every step the output of every layer, the 4096 logits and the token, value by value, plus the hashes; zero SDRAM
  protocol violations; refresh interleaved.  The KV cache goes through the SDRAM (`realKvCfg`: 256 positions, head buffers on chip).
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

namespace Tests.BitNet.GenerateReal

def realMaxPos : Nat := 256

def kvParams : SdramParams := { defaultParams with wFifo := true }
def realVocab : Nat := 4096

def genReal (startTok : Signal defaultDomain Bool) (tokIn : Signal defaultDomain (BitVec 16)) (selfFeed : Signal defaultDomain Bool)
    (seqReset : Signal defaultDomain Bool) (dbgFault : Signal defaultDomain (BitVec 3)) (dqIn : Signal defaultDomain (BitVec 32)) :=
  genTop realKvCfg kvParams startTok tokIn selfFeed seqReset dbgFault dqIn
#sim genReal

def mkDut : IO GenDut := do
  let b := fun (x : Bool) => if x then 1#1 else 0#1
  let sim ← genReal.Sim.load
  return { step := fun st tk sf rs dbg dq => do
             Sparkle.Core.Sim.Sim.step sim
               ({ _gen_startTok := b st, _gen_tokIn := BitVec.ofNat 16 tk, _gen_selfFeed := b sf, _gen_seqReset := b rs,
                  _gen_dbgFault := BitVec.ofNat 3 dbg, _gen_dqIn := BitVec.ofNat 32 dq } : genReal.Sim.SimInput)
             let o ← Sparkle.Core.Sim.Sim.read sim
             return o.out.toNat
         , destroy := sim.destroy }

def runOn (img : Array UInt32) (o0 : Opts) : IO Run := do
  let o := { o0 with maxPos := realMaxPos, vocab := realVocab }
  let t0 ← IO.monoMsNow
  let m ← Model.new defaultParams
  loadImage m img
  let dut ← mkDut
  let t1 ← IO.monoMsNow
  let r ← runGen dut m o
  dut.destroy
  let t2 ← IO.monoMsNow
  IO.eprintln s!"[wall: {(t1 - t0) / 1000} s JIT load, {(t2 - t1) / 1000} s for {r.cycles} cycles]"
  return r

def readImage (path : String) : IO (Array UInt32) := do
  let b ← IO.FS.readBinFile path
  return wordsOfBytes b

def i64le (v : Int) : List UInt8 :=
  let u : Nat := (v % (2 ^ 64 : Int)).toNat
  (List.range 8).map fun i => UInt8.ofNat ((u >>> (8 * i)) % 256)

def serve (imgPath : String) : IO UInt32 := do
  let img ← readImage imgPath
  serveOnce fun ids maxNew => do
    let o : Opts := { nSteps := ids.size - 1 + maxNew, prompt := ids, maxCycles := 100000000, maxPos := realMaxPos, vocab := realVocab }
    if let some e := o.check then return .error e
    let r ← runOn img o
    if !(r.done && !r.timedOut && r.sdViols.isEmpty && r.bindViol == 0) then return .error "simulation did not complete cleanly"
    return .ok (r.toks.extract (ids.size - 1) r.toks.size)

/-- Timing run on a SEEDED SYNTHETIC image of the real size (no model weights): the schedule of the sequencer does not depend on the weight values, so
the cycle counts are those of the real configuration; the values are meaningless and nothing is compared with fxref (only completion, SDRAM protocol
violations, binding violations, KV / arbiter status and the word counts are checked). -/
def synthTiming (seed steps : Nat) : IO UInt32 := do
  let n := Sparkle.IP.BitNet.Placement.Table.imageBytes / 4
  let mut s := seed
  let mut a : Array UInt32 := Array.mkEmpty n
  for _ in [0:n] do
    s := (s * 1664525 + 1013904223) % 4294967296
    a := a.push (UInt32.ofNat s)
  let r ← runOn a { nSteps := steps, prompt := #[1], maxCycles := 200000000 }
  let c := realKvCfg
  let wordsPerTok := 2 + c.D / 16 + c.L * c.layerWords + c.D + c.V * c.D / 16 + (if c.ropeExt then c.ropeRowWords else 0)
  IO.println s!"=== real configuration, SYNTHETIC seeded image ({n} words, seed {seed}), {steps} steps, SDRAM clock {defaultParams.clkKHz} kHz ==="
  IO.println s!"done={r.done} timedOut={r.timedOut} cycles={r.cycles} initDone={r.initDone}; cycles per token {r.tokCycles}"
  IO.println s!"SDRAM: violations {r.sdViols.size}, ACT {r.nAct} PRE {r.nPre} REF {r.nRef} RD {r.nRd}, max refresh gap {r.maxRefGap} (limit {defaultParams.refMaxGap}); binding violations {r.bindViol}; KV status {r.kvStat} arbiter {r.arbStat}"
  IO.println s!"weight words consumed {r.words} (expected {steps * wordsPerTok}); KV requests {r.kvReqs}, words written {r.kvWrWords}, read {r.kvRdWords}"
  let ok := r.done && !r.timedOut && r.sdViols.isEmpty && r.bindViol == 0 && r.kvStat == 0 && r.arbStat == 0 && r.words == steps * wordsPerTok && r.maxRefGap ≤ defaultParams.refMaxGap
  IO.println s!"bitnet-generate-real --synth: {if ok then "OK" else "NOT OK"}"
  pure (if ok then 0 else 1)

def main' (args : List String) : IO UInt32 := do
  if args.headD "" == "--synth" then return (← synthTiming ((args.drop 1).headD "1").toNat! ((args.drop 2).headD "2").toNat!)
  if args.headD "" == "--serve" then return (← serve ((args.drop 1).headD ""))
  let imgPath := args.headD ""
  let gdir := (args.drop 1).headD ""
  let dump := (args.dropWhile (· != "--dump")).drop 1 |>.head?
  let maxArg := (args.dropWhile (· != "--maxsteps")).drop 1 |>.head?
  let maxSteps := maxArg.bind String.toNat?
  if args.contains "--maxsteps" && maxSteps.isNone then
    IO.println s!"bitnet-generate-real: REJECTED: --maxsteps needs a positive number, got {maxArg.getD "(nothing)"}"
    return 2
  let img ← readImage imgPath
  let mt ← loadMeta (gdir ++ "/meta.txt")
  let segsAll ← loadTrace (gdir ++ "/trace.txt")
  let prompt := (metaGet mt "PROMPT").toArray
  let steps := min ((metaGet mt "STEPS").headD 0) (maxSteps.getD 1000000)
  let expSegs := segsAll.filter (·.tok < steps)
  let expToks := ((metaGet mt "TOKENS_OUT").take steps).toArray
  -- the common entry check (same as --serve and the tests) BEFORE anything is run or compared; a golden that does not hold `steps`
  -- tokens / trace segments cannot be compared either
  let chk : Opts := { nSteps := steps, prompt, maxPos := realMaxPos, vocab := realVocab }
  if let some e := chk.checkBase then
    IO.println s!"bitnet-generate-real: REJECTED: {e}"
    return 2
  if expToks.size != steps || expSegs.isEmpty then
    IO.println s!"bitnet-generate-real: REJECTED: the golden holds {expToks.size} tokens / {expSegs.size} segments for {steps} steps"
    return 2
  IO.println s!"=== real configuration through the SDRAM path (JIT): image {img.size} words, prompt {prompt}, {steps} steps, KV positions {realMaxPos} ==="
  let r ← runOn img { nSteps := steps, prompt, keepTags := [23, 25, 26], verbose := true, maxCycles := 100000000 }
  let c := realKvCfg
  let wordsPerTok := 2 + c.D / 16 + c.L * c.layerWords + c.D + c.V * c.D / 16 + (if c.ropeExt then c.ropeRowWords else 0)
  IO.println s!"done={r.done} timedOut={r.timedOut} cycles={r.cycles} initDone={r.initDone}"
  IO.println s!"tokens {r.toks} (expected {expToks}); cycles per token {r.tokCycles}"
  IO.println s!"segments {r.segs.size}/{expSegs.size}; equal: {r.segs == expSegs}; first mismatch index: {(List.range (max r.segs.size expSegs.size)).find? (fun i => r.segs[i]? != expSegs[i]?)}"
  IO.println s!"SDRAM: violations {r.sdViols.size}, ACT {r.nAct} PRE {r.nPre} REF {r.nRef} RD {r.nRd}, refresh after init {r.refAfterInit}, between reads {r.refBetweenReads}, max gap {r.maxRefGap}"
  IO.println s!"KV port: requests {r.kvReqs} ({r.kvWrReqs} writes), words written {r.kvWrWords}, read {r.kvRdWords}; sequencer KV status {r.kvStat}, arbiter status {r.arbStat}"
  IO.println s!"binding violations {r.bindViol}; requests {r.requests}; after the last token ({r.drained} idle cycles): extra tokens/trace/requests {r.extraTok}/{r.extraTrace}/{r.extraReq}; weight words consumed {r.words} (expected per token {wordsPerTok} -> {steps * wordsPerTok})"
  for s in r.segs do
    if s.tag == 25 then IO.println s!"  logits step {s.tok}: count {s.count} hash {s.hash} (our digest)"
  if let some path := dump then
    let mut bytes : ByteArray := ByteArray.empty
    for s in r.segs do
      if s.tag == 25 then
        for (_, v) in s.full do bytes := bytes ++ ⟨(i64le v).toArray⟩
    IO.FS.writeBinFile path bytes
    IO.println s!"logits dumped (int64 LE) to {path}"
  let ok := 0 < steps && 0 < r.words && r.extraTok == 0 && r.extraTrace == 0 && r.extraReq == 0 && r.done && !r.timedOut && r.sdViols.isEmpty && r.bindViol == 0 && r.segs == expSegs && r.toks == expToks && r.words == steps * wordsPerTok && r.kvStat == 0 && r.arbStat == 0
  IO.println s!"bitnet-generate-real: {if ok then "ALL MATCH" else "MISMATCH"}"
  pure (if ok then 0 else 1)

end Tests.BitNet.GenerateReal

def main (args : List String) : IO UInt32 := Tests.BitNet.GenerateReal.main' args
