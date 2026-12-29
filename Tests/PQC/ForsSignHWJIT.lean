/-
  JIT co-simulation of `IP.PQC.ForsSignHW.forsSignHW` against the pure reference `forsSign`
  (IP/PQC/LeanSphincs.lean), on the test seed of Tests/PQC/LeanSphincsRef.lean only.

  Inputs (port order): start, loadEn, loadData, loadIdxEn, loadIdx, tree, leaf, nT, rdAddr.
  Outputs: busy, done, stage, pkLo, pkMid, pkHi, rdOk, rdData.

  What is compared: the 20-byte FORS public key and the signature bytes (nT x 220: the opened secret
  and the 10 path nodes of each tree) read through the gated read port, against `forsSign P S tree leaf
  indices` (the reference with the same index list). The hardware takes `nT` trees (a size parameter;
  the Standard profile is 17, run alone with the argument `full`).
    - cases: indices 0 and 1023 (the minimum and maximum, in both tree positions), mid values that
      fall in other secret chunks (the chunk is 256 leaves), another position (tree, leaf), and repeated
      indices across trees.
  Acceptance predicate `accepts`: the public key and all nT*220 bytes equal the expected ones.
  Meta-controls: it must reject mutated copies (first, middle, last byte, a swapped path node, short,
  long, wrong public key) and accept the unmutated result.
  Negative controls: one index changed, one bit of S flipped, another leaf and another tree (output
  differs from the original and equals the reference for the changed input); read gating (rdOk low and
  rdData 0 mid-run and after a reset mid-run; rdOk low right after a new start).
  Cycles per run are printed (simulation counts).
-/
import IP.PQC.ForsSignHW
import IP.PQC.LeanSphincs
import Tests.PQC.LeanSphincsRef
import Sparkle.Compiler.Elab

open Sparkle.Core.Domain
open Sparkle.Core.Signal
open Sparkle.Core.JIT
open Sparkle.IP.PQC.LeanSphincs

namespace Sparkle.Tests.PQC.ForsSignHWJIT

set_option maxRecDepth 200000

def forsTopPriv (start : Signal defaultDomain Bool) (loadEn : Signal defaultDomain Bool)
    (loadData : Signal defaultDomain (BitVec 8)) (loadIdxEn : Signal defaultDomain Bool)
    (loadIdx : Signal defaultDomain (BitVec 10)) (tree : Signal defaultDomain (BitVec 64))
    (leaf : Signal defaultDomain (BitVec 32)) (nT : Signal defaultDomain (BitVec 5))
    (rdAddr : Signal defaultDomain (BitVec 12)) :
    Sparkle.IP.PQC.ForsSignHW.ForsSignOut defaultDomain :=
  Sparkle.IP.PQC.ForsSignHW.forsSignHW start loadEn loadData loadIdxEn loadIdx tree leaf nT rdAddr

#sim forsTopPriv

def testP (seed : Bytes) : Bytes :=
  (shake256 (TAG ++ List.replicate 8 0 ++ be 1 Profile.standard.b ++ adrs 0 0 KEYS ++ seed) (N + 32)).take N

def accepts (wantPk wantSig gotPk gotSig : Bytes) : Bool :=
  wantPk.length == 20 && gotPk.length == 20 && gotSig.length == wantSig.length && gotPk == wantPk && gotSig == wantSig

def loadPS (h : JITHandle) (P S : Bytes) : IO Unit := do
  for b in P ++ S do
    JIT.setInput h 0 0; JIT.setInput h 1 1; JIT.setInput h 3 0; JIT.setInput h 2 b.toNat.toUInt64
    JIT.eval h; JIT.tick h
  JIT.setInput h 1 0

/-- Always 17 values are loaded; the trees beyond `nT` use 0. -/
def loadIdx17 (h : JITHandle) (idx : List Nat) : IO Unit := do
  for k in [0:17] do
    JIT.setInput h 0 0; JIT.setInput h 1 0; JIT.setInput h 3 1; JIT.setInput h 4 (idx.getD k 0).toUInt64
    JIT.eval h; JIT.tick h
  JIT.setInput h 3 0

def startRun (h : JITHandle) (tree leaf nT : Nat) : IO Unit := do
  JIT.setInput h 5 tree.toUInt64; JIT.setInput h 6 leaf.toUInt64; JIT.setInput h 7 nT.toUInt64
  JIT.setInput h 0 1
  JIT.eval h; JIT.tick h
  JIT.setInput h 0 0

def readByte (h : JITHandle) (a : Nat) : IO UInt64 := do
  JIT.setInput h 8 a.toUInt64
  JIT.eval h; JIT.tick h; JIT.eval h
  JIT.getOutput h 7

def runToDone (h : JITHandle) (limit : Nat) : IO (Bool × Nat) := do
  let mut cyc := 1
  while cyc < limit do
    JIT.eval h
    if (← JIT.getOutput h 1) != 0 then
      JIT.tick h
      return (true, cyc)
    JIT.tick h
    cyc := cyc + 1
  return (false, cyc)

def getPk (h : JITHandle) : IO Bytes := do
  let hi := (← JIT.getOutput h 5).toNat
  let mid := (← JIT.getOutput h 4).toNat
  let lo := (← JIT.getOutput h 3).toNat
  let bytesOf (v n : Nat) : Bytes := (List.range n).map fun i => (v / 256 ^ (n - 1 - i) % 256).toUInt8
  return bytesOf hi 4 ++ bytesOf mid 8 ++ bytesOf lo 8

structure Result where
  pk : Bytes
  sig : Bytes
  cycles : Nat
  finished : Bool
  rdOk : Bool

def fullRun (h : JITHandle) (P S : Bytes) (tree leaf nT : Nat) (idx : List Nat) : IO Result := do
  loadPS h P S
  loadIdx17 h idx
  startRun h tree leaf nT
  let (fin, cyc) ← runToDone h 40000000
  JIT.eval h
  let ok := (← JIT.getOutput h 6) != 0
  let pk ← getPk h
  let mut sig : Bytes := []
  for a in [0:nT * 220] do
    sig := sig ++ [(← readByte h a).toUInt8]
  return { pk, sig, cycles := cyc, finished := fin, rdOk := ok }

def refOf (P S : Bytes) (tree leaf : Nat) (idx : List Nat) (nT : Nat) : Bytes × Bytes :=
  forsSign P S tree leaf (idx.take nT)

/-- All three public-key ports are 0 (the gated, not-yet-complete state). -/
def pkPortsZero (h : JITHandle) : IO Bool := do
  return (← JIT.getOutput h 3) == 0 && (← JIT.getOutput h 4) == 0 && (← JIT.getOutput h 5) == 0

/-- The acceptance predicate for an observed pk-port sample taken while no run is complete. -/
def pkHidden (lo mid hi : UInt64) : Bool := lo == 0 && mid == 0 && hi == 0

def mark (b : Bool) : String := if b then "✓" else "✗"

def main (args : List String) : IO UInt32 := do
  IO.println "=== forsSignHW (JIT) vs the reference forsSign ==="
  let sim ← forsTopPriv.Sim.load
  let h := sim.handle
  JIT.reset h
  let S := Sparkle.Tests.PQC.LeanSphincsRef.seed
  let P := testP S
  let mut ok := true
  -- ---- the full 17 trees (long; run alone with the argument `full`, then nothing else runs)
  if args.contains "full" then
    let idx17 := (List.range 17).map fun k => (k * 61 + 5) % 1024
    let idx17 := (idx17.set 0 0).set 16 1023
    let (pkR, sigR) := refOf P S 0 0 idx17 17
    let r ← fullRun h P S 0 0 17 idx17
    let g := r.finished && r.rdOk && sigR.length == 3740 && accepts pkR sigR r.pk r.sig
    IO.println s!"  {mark g} full 17 trees (indices {idx17}): {r.cycles} cycles, signature {r.sig.length} B"
    IO.println (if g then "ALL PASS (full)" else "FAIL (full)")
    return (if g then 0 else 1)
  -- (name, tree, leaf, indices)
  let cases : List (String × Nat × Nat × List Nat) :=
    [("min and max: [0, 1023]", 0, 0, [0, 1023]),
     ("max and min: [1023, 0]", 0, 0, [1023, 0]),
     ("chunk borders and mid: [255, 256, 511] at (5, 3)", 5, 3, [255, 256, 511]),
     ("repeated index: [700, 700] at (2^40+9, 1023)", 1099511627785, 1023, [700, 700])]
  let mut firstGood : Option (Bytes × Bytes) := none
  for (name, tree, leaf, idx) in cases do
    let nT := (idx.length)
    let (pkRef, sigRef) := refOf P S tree leaf idx nT
    let r ← fullRun h P S tree leaf nT idx
    let good := r.finished && r.rdOk && sigRef.length == nT * 220 && accepts pkRef sigRef r.pk r.sig
    IO.println s!"  {mark good} {name}: {nT} trees, {r.cycles} cycles, signature {r.sig.length} B"
    ok := ok && good
    if firstGood.isNone then firstGood := some (r.pk, r.sig)
  -- ---- meta-controls
  let (pk0, sig0) := firstGood.getD ([], [])
  let flip (b : Bytes) (i : Nat) : Bytes := b.set i (b.getD i 0 ^^^ 1)
  let swapped := (sig0.take 20) ++ (sig0.drop 40).take 20 ++ (sig0.drop 20).take 20 ++ sig0.drop 60
  let metas : List (String × Bool) :=
    [("accepts the unmutated result", accepts pk0 sig0 pk0 sig0),
     ("rejects first byte flipped", !accepts pk0 sig0 pk0 (flip sig0 0)),
     ("rejects middle byte flipped", !accepts pk0 sig0 pk0 (flip sig0 (sig0.length / 2))),
     ("rejects last byte flipped", !accepts pk0 sig0 pk0 (flip sig0 (sig0.length - 1))),
     ("rejects two path nodes swapped", swapped != sig0 && !accepts pk0 sig0 pk0 swapped),
     ("rejects a short signature", !accepts pk0 sig0 pk0 (sig0.take (sig0.length - 1))),
     ("rejects a long signature", !accepts pk0 sig0 pk0 (sig0 ++ [0])),
     ("rejects a wrong public key", !accepts pk0 sig0 (flip pk0 3) sig0)]
  for (n, g) in metas do
    IO.println s!"  {mark g} meta: predicate {n}"
    ok := ok && g
  -- ---- negative controls (nT = 1 and 2 to keep the run short)
  let idxB := [3, 1000]
  let base ← fullRun h P S 1 4 2 idxB
  let (pkB, sigB) := refOf P S 1 4 idxB 2
  let baseOk := accepts pkB sigB base.pk base.sig
  let control (name : String) (S' : Bytes) (tree leaf : Nat) (idx : List Nat) : IO Bool := do
    let r ← fullRun h P S' tree leaf 2 idx
    let (pkR, sigR) := refOf P S' tree leaf idx 2
    let g := r.finished && baseOk && !accepts pkB sigB r.pk r.sig && accepts pkR sigR r.pk r.sig
    IO.println s!"  {mark g} control: {name} -> output differs from the original and matches the reference for the changed input"
    pure g
  ok := ok && (← control "second index 1000 -> 1001" S 1 4 [3, 1001])
  ok := ok && (← control "first index 3 -> 2 (sibling of 3 at level 0)" S 1 4 [2, 1000])
  ok := ok && (← control "one bit of S flipped" (S.set 9 (S.getD 9 0 ^^^ 0x08)) 1 4 idxB)
  ok := ok && (← control "leaf 4 -> 5" S 1 5 idxB)
  ok := ok && (← control "tree 1 -> 2" S 2 4 idxB)
  -- ---- read gating
  loadPS h P S; loadIdx17 h idxB; startRun h 1 4 2
  let mut busyReads := true
  let mut pkBusyZero := true
  let mut pkBusySamples := 0
  for i in [0:20000] do
    JIT.eval h
    pkBusyZero := pkBusyZero && (← pkPortsZero h)
    pkBusySamples := pkBusySamples + 1
    JIT.tick h
    if i % 4000 == 3999 then
      let rd ← readByte h (i % 440)
      busyReads := busyReads && rd == 0 && (← JIT.getOutput h 6) == 0
  let busyNow := (← JIT.getOutput h 0) != 0
  IO.println s!"  {mark (busyReads && busyNow)} control: rdOk low and rdData 0 on 5 reads in the middle of a run (still busy: {busyNow})"
  ok := ok && busyReads && busyNow
  JIT.eval h
  pkBusyZero := pkBusyZero && (← pkPortsZero h)
  IO.println s!"  {mark pkBusyZero} control: pkLo/pkMid/pkHi all 0 on every one of {pkBusySamples} cycles of a run (busy: {busyNow})"
  ok := ok && pkBusyZero
  JIT.reset h; JIT.eval h
  let pkAfterReset ← pkPortsZero h
  IO.println s!"  {mark pkAfterReset} control: pk ports 0 right after a reset mid-run"
  ok := ok && pkAfterReset
  let busyAfter := (← JIT.getOutput h 0) != 0
  let mut zeros := true
  for a in [0, 1, 20, 219, 220, 439] do
    zeros := zeros && (← readByte h a) == 0
  let okAfter := (← JIT.getOutput h 6) != 0
  let r4 ← fullRun h P S 1 4 2 idxB
  let c4 := !busyAfter && zeros && !okAfter && accepts pkB sigB r4.pk r4.sig
  IO.println s!"  {mark c4} control: reset mid-run -> idle, rdOk low, reads 0, then a clean run matches"
  ok := ok && c4
  loadPS h P S; loadIdx17 h idxB; startRun h 1 4 2
  JIT.eval h
  let okStart := (← JIT.getOutput h 6) != 0
  let rdStart ← readByte h 0
  IO.println s!"  {mark (!okStart && rdStart == 0)} control: rdOk is low and rdData 0 right after a new start"
  ok := ok && !okStart && rdStart == 0
  -- pk after a completed run is visible; a new start hides it again at once
  let rDone ← fullRun h P S 1 4 2 idxB
  let pkVisible := rDone.finished && rDone.rdOk && accepts pkB sigB rDone.pk rDone.sig
  IO.println s!"  {mark pkVisible} control: after completion pk equals the reference"
  ok := ok && pkVisible
  startRun h 1 4 2
  JIT.eval h
  let pkNewStart ← pkPortsZero h
  let mut pkRun2 := pkNewStart
  for _ in [0:3000] do
    JIT.tick h; JIT.eval h
    pkRun2 := pkRun2 && (← pkPortsZero h)
  IO.println s!"  {mark pkRun2} control: pk ports 0 right after a new start and for 3000 cycles of that run"
  ok := ok && pkRun2
  -- negative control: a pk wired to the work register shows nonzero intermediate words; the
  -- predicate must reject such a sample (here the real pk words stand in for a leaked sample)
  let leakLo := (← JIT.getOutput h 3)
  let wl := rDone.pk.foldl (fun a b => a * 256 + b.toNat) 0
  let leaked := pkHidden (wl % (2 ^ 64)).toUInt64 1 0
  let leakedHi := pkHidden 0 0 (wl / (2 ^ 128) + 1).toUInt64
  let negOk := !leaked && !leakedHi && pkHidden leakLo 0 0 && wl != 0
  IO.println s!"  {mark negOk} control: a pk wired to the work register (nonzero pk word while not complete) is rejected by the predicate"
  ok := ok && negOk
  IO.println (if ok then "ALL PASS" else "FAIL")
  return (if ok then 0 else 1)

end Sparkle.Tests.PQC.ForsSignHWJIT
