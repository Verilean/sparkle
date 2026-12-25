/-
  JIT co-simulation of `IP.PQC.DigestHW.digestHW` against the pure reference `randomizer` / `digest` /
  `position` (IP/PQC/LeanSphincs.lean).

  Data: (a) the official Standard vector of Tests/PQC/LeanSphincsRef.lean (its P, prf, root, message; b = 10;
  the signature's randomizer is found after 877 tries), (b) synthetic messages on the same key parts with a
  larger b so that the search is short (b = 20: first try; 16 and 13: tens to hundreds of tries). No secret
  of a real key: the prf here is the public test-vector value.

  Inputs (port order): start, loadEn, loadData, bIn, attemptCap.
  Outputs: busy, done, found, fail, stage, attempts, rHi, rMid, rLo, index, bitHi, bitMid, bitLo,
  tree0, leaf0, tree1, leaf1, leaf2.

  Compared per run: R, the number of tries, index, the 17 FORS indices and the three layer positions equal
  the reference. Acceptance predicate `accepts`; meta-controls: it rejects a wrong R, a wrong index, a wrong
  FORS index, a short index list, a wrong try count, and accepts the unmutated result. Negative controls on
  the hardware: one byte of m, P, root and prf changed (output changes and equals the reference of the
  changed input); the attempt-cap path (cap = tries - 1 fails, cap = tries finds, a run after a failed run is
  correct, cap = 1); read gating (outputs 0 mid-run, after a reset, right after a start); reset mid-run.
-/
import IP.PQC.DigestHW
import IP.PQC.LeanSphincs
import Tests.PQC.LeanSphincsRef
import Sparkle.Compiler.Elab

open Sparkle.Core.Domain
open Sparkle.Core.Signal
open Sparkle.Core.JIT
open Sparkle.IP.PQC.LeanSphincs

namespace Sparkle.Tests.PQC.DigestHWJIT

set_option maxRecDepth 200000
set_option exponentiation.threshold 400

def digTopPriv (start : Signal defaultDomain Bool) (loadEn : Signal defaultDomain Bool)
    (loadData : Signal defaultDomain (BitVec 8)) (bIn : Signal defaultDomain (BitVec 5))
    (cap : Signal defaultDomain (BitVec 33)) :
    Sparkle.IP.PQC.DigestHW.DigestOut defaultDomain :=
  Sparkle.IP.PQC.DigestHW.digestHW start loadEn loadData bIn cap

#sim digTopPriv

structure Key where
  P : Bytes
  prf : Bytes
  root : Bytes

structure Expect where
  R : Bytes
  index : Nat
  indices : List Nat
  tries : Nat

/-- The reference: the randomizer search with at most `cap` tries on key part `k`, message `m`, `b`. -/
def reference (k : Key) (m : Bytes) (b cap : Nat) : Option Expect :=
  let o := keccak256 (k.prf ++ k.P ++ FRAME ++ m)
  let r0 := toNat (o.take N)
  match randomizer ⟨[], k.P, k.prf, k.root, b, [], []⟩ m cap r0 with
  | some (R, index, indices) => some ⟨R, index, indices, (toNat R + 2 ^ (8 * N) - r0) % 2 ^ (8 * N) + 1⟩
  | none => none

structure Result where
  found : Bool
  failed : Bool
  finished : Bool
  R : Bytes
  tries : Nat
  index : Nat
  indices : List Nat
  pos : List Nat   -- tree0 leaf0 tree1 leaf1 leaf2
  cycles : Nat

def bytesOf (v n : Nat) : Bytes := (List.range n).map fun i => (v / 256 ^ (n - 1 - i) % 256).toUInt8

def load (h : JITHandle) (k : Key) (m : Bytes) : IO Unit := do
  for b in k.prf ++ k.P ++ k.root ++ m do
    JIT.setInput h 0 0; JIT.setInput h 1 1; JIT.setInput h 2 b.toNat.toUInt64
    JIT.eval h; JIT.tick h
  JIT.setInput h 1 0

def startRun (h : JITHandle) (b cap : Nat) : IO Unit := do
  JIT.setInput h 3 b.toUInt64; JIT.setInput h 4 cap.toUInt64
  JIT.setInput h 0 1
  JIT.eval h; JIT.tick h
  JIT.setInput h 0 0

def readResult (h : JITHandle) (cyc : Nat) (fin : Bool) : IO Result := do
  JIT.eval h
  let g (i : UInt32) : IO Nat := return (← JIT.getOutput h i).toNat
  let rHi ← g 6; let rMid ← g 7; let rLo ← g 8
  let R := bytesOf (rHi * 2 ^ 128 + rMid * 2 ^ 64 + rLo) 20
  let b0 ← g 10; let b1 ← g 11; let b2 ← g 12
  let bits := b0 * 2 ^ 112 + b1 * 2 ^ 48 + b2
  let tries ← g 5; let index ← g 9
  let found ← g 2; let failed ← g 3
  let t0 ← g 13; let l0 ← g 14; let t1 ← g 15; let l1 ← g 16; let l2 ← g 17
  let indices := (List.range K).map fun c => bits / 2 ^ (176 - A * (c + 1)) % 2 ^ A
  return { found := found != 0, failed := failed != 0, finished := fin, R, tries, index,
           indices, pos := [t0, l0, t1, l1, l2], cycles := cyc }

def runToEnd (h : JITHandle) (limit : Nat) : IO (Bool × Nat) := do
  let mut cyc := 1
  while cyc < limit do
    JIT.eval h
    if (← JIT.getOutput h 2) != 0 || (← JIT.getOutput h 3) != 0 then
      return (true, cyc)
    JIT.tick h
    cyc := cyc + 1
  return (false, cyc)

def fullRun (h : JITHandle) (k : Key) (m : Bytes) (b cap : Nat) : IO Result := do
  load h k m
  startRun h b cap
  let (fin, cyc) ← runToEnd h 4000000
  readResult h cyc fin

def positions (index : Nat) : List Nat :=
  [(position index 0).1, (position index 0).2, (position index 1).1, (position index 1).2, (position index 2).2]

def accepts (e : Expect) (r : Result) : Bool :=
  r.found && !r.failed && r.R == e.R && r.tries == e.tries && r.index == e.index &&
  r.indices.length == 17 && e.indices.length == 17 && r.indices == e.indices && r.pos == positions e.index

def mark (b : Bool) : String := if b then "✓" else "✗"

def main : IO UInt32 := do
  IO.println "=== digestHW (JIT) vs the reference randomizer / digest / position ==="
  let sim ← digTopPriv.Sim.load
  let h := sim.handle
  JIT.reset h
  let official : Key := ⟨Sparkle.Tests.PQC.LeanSphincsRef.P, Sparkle.Tests.PQC.LeanSphincsRef.prf, Sparkle.Tests.PQC.LeanSphincsRef.root⟩
  let m0 := Sparkle.Tests.PQC.LeanSphincsRef.message
  let msg (j : Nat) : Bytes := (List.range 40).map fun i => (i * 11 + j * 29 + 3).toUInt8
  let mut ok := true
  -- (name, key, message, b)
  let cases : List (String × Key × Bytes × Nat) :=
    [("official vector, b = 10", official, m0, 10), ("synthetic m1, b = 20", official, msg 1, 20),
     ("synthetic m2, b = 16", official, msg 2, 16), ("synthetic m3, b = 13", official, msg 3, 13),
     ("synthetic m4, b = 16", official, msg 4, 16)]
  let mut triesSeen : List Nat := []
  for (name, k, m, b) in cases do
    match reference k m b 100000 with
    | some e =>
      let r ← fullRun h k m b 100000
      let good := r.finished && accepts e r
      triesSeen := triesSeen ++ [e.tries]
      IO.println s!"  {mark good} {name}: {e.tries} tries, {r.cycles} cycles ({r.cycles / e.tries} per try), index {e.index}"
      ok := ok && good
    | none => IO.println s!"  ✗ {name}: reference found nothing"; ok := false
  -- the official signature's randomizer: R = R0 + 876, i.e. 877 tries
  let offE := (reference official m0 10 100000).getD ⟨[], 0, [], 0⟩
  let c877 := offE.tries == 877 && offE.R == Sparkle.Tests.PQC.LeanSphincsRef.R
  IO.println s!"  {mark c877} official vector: reference = 877 tries and the randomizer R of the official signature"
  ok := ok && c877
  let multi := triesSeen.any (· > 100)
  IO.println s!"  {mark multi} coverage: tries {triesSeen} (first-try and many-try cases)"
  ok := ok && multi
  -- ---- meta-controls on the predicate
  let (_, k0, m0', b0) := (cases.getD 3 ("", official, m0, 10))
  let e0 := (reference k0 m0' b0 100000).getD ⟨[], 0, [], 0⟩
  let r0 ← fullRun h k0 m0' b0 100000
  let metas : List (String × Bool) :=
    [("accepts the unmutated result", accepts e0 r0),
     ("rejects a wrong R", !accepts e0 { r0 with R := r0.R.set 19 (r0.R.getD 19 0 ^^^ 1) }),
     ("rejects a wrong index", !accepts e0 { r0 with index := r0.index + 1 }),
     ("rejects a wrong FORS index", !accepts e0 { r0 with indices := r0.indices.set 16 (r0.indices.getD 16 0 ^^^ 1) }),
     ("rejects a short index list", !accepts e0 { r0 with indices := r0.indices.take 16 }),
     ("rejects a wrong try count", !accepts e0 { r0 with tries := r0.tries + 1 }),
     ("rejects a wrong position", !accepts e0 { r0 with pos := r0.pos.set 4 (r0.pos.getD 4 0 + 1) }),
     ("rejects found = false", !accepts e0 { r0 with found := false })]
  for (n, g) in metas do
    IO.println s!"  {mark g} meta: predicate {n}"
    ok := ok && g
  -- ---- negative controls on the hardware: changed input gives the reference of the changed input
  let check (name : String) (k : Key) (m : Bytes) (b : Nat) : IO Bool := do
    match reference k m b 100000 with
    | some e =>
      let r ← fullRun h k m b 100000
      let differs := r.R != e0.R || r.index != e0.index
      let good := r.finished && accepts e r && differs
      IO.println s!"  {mark good} control: {name} -> {e.tries} tries (original {e0.tries}), output equals the reference for the changed input"
      pure good
    | none => IO.println s!"  ✗ control {name}: reference found nothing"; pure false
  ok := ok && (← check "one message byte changed" k0 (m0'.set 5 (m0'.getD 5 0 ^^^ 0x40)) b0)
  ok := ok && (← check "one byte of P changed" { k0 with P := k0.P.set 3 (k0.P.getD 3 0 ^^^ 1) } m0' b0)
  ok := ok && (← check "one byte of root changed" { k0 with root := k0.root.set 7 (k0.root.getD 7 0 ^^^ 1) } m0' b0)
  ok := ok && (← check "one byte of prf changed" { k0 with prf := k0.prf.set 31 (k0.prf.getD 31 0 ^^^ 1) } m0' b0)
  -- ---- attempt cap
  let n0 := e0.tries
  let capFail ← fullRun h k0 m0' b0 (n0 - 1)
  let c1 := capFail.finished && capFail.failed && !capFail.found
  IO.println s!"  {mark c1} cap = tries - 1 ({n0 - 1}): fail, not found (cycles {capFail.cycles})"
  let gateFail := capFail.R == bytesOf 0 20 && capFail.index == 0
  IO.println s!"  {mark gateFail} after a failed run R and index outputs are 0"
  let capOk ← fullRun h k0 m0' b0 n0
  let c2 := capOk.finished && accepts e0 capOk
  IO.println s!"  {mark c2} cap = tries ({n0}): found, equals the reference"
  let again ← fullRun h k0 m0' b0 100000
  let c3 := again.finished && accepts e0 again
  IO.println s!"  {mark c3} run after a failed run: found, equals the reference, fail flag cleared"
  let e1 := (reference k0 (msg 1) 20 1)
  let cap1 ← fullRun h k0 (msg 1) 20 1
  let c4 := cap1.finished && (match e1 with | some e => accepts e cap1 | none => cap1.failed)
  IO.println s!"  {mark c4} cap = 1 (b = 20, first try accepted)"
  ok := ok && c1 && gateFail && c2 && c3 && c4
  -- ---- read gating: outputs are 0 in mid-run, after a reset and right after a start
  load h k0 m0'; startRun h b0 100000
  for _ in [0:3000] do JIT.eval h; JIT.tick h
  JIT.eval h
  let midBusy := (← JIT.getOutput h 0) != 0
  let midZero := (← JIT.getOutput h 6) == 0 && (← JIT.getOutput h 9) == 0 && (← JIT.getOutput h 10) == 0
  IO.println s!"  {mark (midBusy && midZero)} read gating: busy, found low, R / index / bits read 0 mid-run"
  JIT.reset h; JIT.eval h
  let idle := (← JIT.getOutput h 0) == 0 && (← JIT.getOutput h 2) == 0
  let rstZero := (← JIT.getOutput h 6) == 0 && (← JIT.getOutput h 7) == 0 && (← JIT.getOutput h 8) == 0 && (← JIT.getOutput h 9) == 0
  IO.println s!"  {mark (idle && rstZero)} reset mid-run: idle, found low, outputs 0"
  let clean ← fullRun h k0 m0' b0 100000
  let c5 := accepts e0 clean
  IO.println s!"  {mark c5} a clean run after the reset matches the reference"
  -- right after a start of a new run the previous result is not readable
  load h k0 (msg 1); startRun h 20 100000
  JIT.eval h
  let cleared := (← JIT.getOutput h 2) == 0 && (← JIT.getOutput h 6) == 0 && (← JIT.getOutput h 9) == 0
  IO.println s!"  {mark cleared} read gating: right after a start the previous result reads 0"
  ok := ok && (midBusy && midZero) && (idle && rstZero) && c5 && cleared
  IO.println (if ok then "ALL PASS" else "FAIL")
  return (if ok then 0 else 1)

end Sparkle.Tests.PQC.DigestHWJIT
