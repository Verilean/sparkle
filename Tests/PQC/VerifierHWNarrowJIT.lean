/-
  JIT co-simulation of `IP.PQC.VerifierHWNarrow.verifierHWNarrow` on the official leanSPHINCS vectors
  (Tests/PQC/LeanSphincsRef.lean) against the pure reference `IP.PQC.LeanSphincs`.

  Inputs (port order): start, loadEn, loadAddr, loadData.
  Outputs: busy, done, accept, stage, layer, mLo, mMid, mHi.

  Each run loads `pk || m || sig` through the load port, pulses `start`, waits for `done`,
  and compares `accept` with the reference `verify`. The node value M is sampled whenever
  the FSM enters the encoding step of a layer (stage 16: M after FORS, after layer 0, 1) and
  when it leaves layer 2 (stage 34) and compared with the reference intermediates.
  All runs share one engine (back to back, no reset between them) except the reset test.

  `mainFoundry` runs the ten valid vectors of the official Foundry test (Tests/PQC/FoundryVectors.lean)
  the same way, plus one of them with its last signature bit flipped as a control.
-/
import IP.PQC.VerifierHWNarrow
import IP.PQC.LeanSphincs
import Tests.PQC.LeanSphincsRef
import Tests.PQC.FoundryVectors
import Sparkle.Compiler.Elab

open Sparkle.Core.Domain
open Sparkle.Core.Signal
open Sparkle.Core.JIT
open Sparkle.IP.PQC.LeanSphincs
open Sparkle.Tests.PQC.LeanSphincsRef (publicKey message signature highPublicKey highSignature sum376Signature rootBitPublicKey rootBitSignature)

namespace Sparkle.Tests.PQC.VerifierHWNarrowJIT

set_option maxRecDepth 200000

def verifierHWNarrowTop (start : Signal defaultDomain Bool) (loadEn : Signal defaultDomain Bool)
    (loadAddr : Signal defaultDomain (BitVec 13)) (loadData : Signal defaultDomain (BitVec 8)) :
    Sparkle.IP.PQC.VerifierHWNarrow.VerifierOut defaultDomain :=
  Sparkle.IP.PQC.VerifierHWNarrow.verifierHWNarrow start loadEn loadAddr loadData

#sim verifierHWNarrowTop

/-- The intermediate node values the reference computes: M after FORS, then after each layer
    while the layer verifies. -/
def refMs (pk m sig : Bytes) : List Bytes :=
  if pk.length ≠ 2 * N ∨ m.length ≠ MSG_LEN ∨ sig.length ≠ SIG then [] else
  let P := pk.take N
  let root := pk.drop N
  let (index, indices) := digest (sig.take N) P root m
  let (tree, leaf) := position index 0
  let M0 := forsPkFromSig P tree leaf indices ((sig.drop N).take (K * (A + 1) * N))
  let s0 := sig.drop (N + K * (A + 1) * N)
  let l0 := 4 + V * N + 5 * N
  let sl : List Bytes := [s0.take l0, (s0.drop l0).take l0, s0.drop (2 * l0)]
  let (_, acc, _) := [0, 1, 2].foldl (fun (M, acc, alive) L =>
    if !alive then (M, acc, false) else
    match verifyLayer P index L M (sl.getD L []) with
    | none => (M, acc, false)
    | some M' => (M', acc ++ [M'], true)) (M0, [M0], true)
  acc

def mBytes (hi mid lo : UInt64) : Bytes :=
  (List.range 4).map (fun i => (hi >>> (8 * (3 - i)).toUInt64).toUInt8) ++
  (List.range 8).map (fun i => (mid >>> (8 * (7 - i)).toUInt64).toUInt8) ++
  (List.range 8).map (fun i => (lo >>> (8 * (7 - i)).toUInt64).toUInt8)

structure RunResult where
  accept : Bool
  cycles : Nat
  ms : List Bytes
  finished : Bool

def load (h : JITHandle) (data : Bytes) : IO Unit := do
  let mut a : UInt64 := 0
  for b in data do
    JIT.setInput h 0 0; JIT.setInput h 1 1; JIT.setInput h 2 a; JIT.setInput h 3 b.toNat.toUInt64
    JIT.eval h; JIT.tick h
    a := a + 1
  JIT.setInput h 1 0

/-- Pulse start and run to `done` (at most `limit` cycles). -/
def run (h : JITHandle) (limit : Nat) : IO RunResult := do
  JIT.setInput h 0 1
  JIT.eval h; JIT.tick h
  JIT.setInput h 0 0
  let mut cyc := 1
  let mut ms : List Bytes := []
  let mut prev : UInt64 := 0
  while cyc < limit do
    JIT.eval h
    let stage ← JIT.getOutput h 3
    if stage != prev && (stage == 16 || stage == 34) then
      let hi ← JIT.getOutput h 7
      let mid ← JIT.getOutput h 6
      let lo ← JIT.getOutput h 5
      ms := ms ++ [mBytes hi mid lo]
    prev := stage
    let done := (← JIT.getOutput h 1) != 0
    if done then
      let acc := (← JIT.getOutput h 2) != 0
      let busy := (← JIT.getOutput h 0) != 0
      JIT.tick h
      return { accept := acc, cycles := cyc, ms := ms, finished := !busy }
    JIT.tick h
    cyc := cyc + 1
  return { accept := false, cycles := cyc, ms := ms, finished := false }

def flipLast (sig : Bytes) : Bytes := sig.dropLast ++ [sig.getLastD 0 ^^^ 1]

def main : IO UInt32 := do
  IO.println "=== verifierHW (JIT) vs the reference verify ==="
  let sim ← verifierHWNarrowTop.Sim.load
  let h := sim.handle
  JIT.reset h
  let cases : List (String × Bytes × Bytes × Bytes) :=
    [ ("accept: publicKey / message / signature", publicKey, message, signature),
      ("accept: highPublicKey / message / highSignature", highPublicKey, message, highSignature),
      ("reject: reversed message", publicKey, message.reverse, signature),
      ("reject: last bit flipped", publicKey, message, flipLast signature),
      ("reject: digit sum 376", highPublicKey, message, sum376Signature),
      ("reject: root-bit key", rootBitPublicKey, message, rootBitSignature),
      ("accept again (back to back)", publicKey, message, signature) ]
  let mut ok := true
  for (name, pk, m, sig) in cases do
    load h (pk ++ m ++ sig)
    let r ← run h 4000000
    let want := verify pk m sig
    let wantMs := refMs pk m sig
    let good := r.finished && r.accept == want && r.ms == wantMs
    IO.println s!"  {if good then "✓" else "✗"} {name}: accept={r.accept} (ref {want}), {r.cycles} cycles, M samples {r.ms.length}/{wantMs.length}{if r.ms == wantMs then "" else " (M DIFFERS)"}{if r.finished then "" else " (NOT FINISHED)"}"
    ok := ok && good
  -- reset in the middle of a run, then a clean verify
  let rstOk ← do
    load h (publicKey ++ message ++ signature)
    JIT.setInput h 0 1; JIT.eval h; JIT.tick h; JIT.setInput h 0 0
    for _ in [0:7000] do
      JIT.eval h; JIT.tick h
    let busyBefore := (← JIT.getOutput h 0) != 0
    JIT.reset h
    JIT.eval h
    let busyAfter := (← JIT.getOutput h 0) != 0
    load h (publicKey ++ message ++ signature)
    let r ← run h 4000000
    let good := busyBefore && !busyAfter && r.finished && r.accept && r.ms == refMs publicKey message signature
    IO.println s!"  {if good then "✓" else "✗"} reset mid-run (busy {busyBefore} -> {busyAfter}), then a clean verify: accept={r.accept}, {r.cycles} cycles"
    pure good
  ok := ok && rstOk
  IO.println (if ok then "ALL PASS" else "FAIL")
  return (if ok then 0 else 1)

def mainFoundry : IO UInt32 := do
  IO.println "=== verifierHW (JIT) on the ten Foundry vectors vs the reference verify ==="
  let sim ← verifierHWNarrowTop.Sim.load
  let h := sim.handle
  JIT.reset h
  let vs := Sparkle.Tests.PQC.FoundryVectors.vectors
  let cases := vs.map (fun (n, pk, m, sig) => (n, pk, m, sig, true)) ++
    (vs.take 1).map (fun (n, pk, m, sig) => (n ++ " with the last bit flipped", pk, m, flipLast sig, false))
  let mut ok := vs.length == 10
  for (name, pk, m, sig, expect) in cases do
    load h (pk ++ m ++ sig)
    let r ← run h 4000000
    let want := verify pk m sig
    let wantMs := refMs pk m sig
    let good := r.finished && want == expect && r.accept == want && r.ms == wantMs
    IO.println s!"  {if good then "✓" else "✗"} {name}: accept={r.accept} (ref {want}, expected {expect}), {r.cycles} cycles, M samples {r.ms.length}/{wantMs.length}{if r.ms == wantMs then "" else " (M DIFFERS)"}{if r.finished then "" else " (NOT FINISHED)"}"
    ok := ok && good
  IO.println s!"  {vs.length} Foundry vectors + 1 control"
  IO.println (if ok then "ALL PASS" else "FAIL")
  return (if ok then 0 else 1)

end Sparkle.Tests.PQC.VerifierHWNarrowJIT
