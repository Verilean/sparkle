/-
  JIT co-simulation of `IP.PQC.HtLayerHW.htLayerHW` (one hypertree layer: WOTS encoding -> WOTS sign ->
  authentication path -> root) against the pure reference `wotsSign` / `wotsPk` / `merkle` (the code of
  `signLayer`, IP/PQC/LeanSphincs.lean), on the test seed of Tests/PQC/LeanSphincsRef.lean only.

  Layers 0 and 1: the tree height is the port `hIn`; the default run uses small heights (h = 2, and h = 1
  for the controls) so that a run is minutes; with the argument `full` the profile height 5 runs for layers
  0 and 1 and is compared with `signLayer` itself. Layer 2: the authentication path and the surrogates come
  from the keygen kept memory (IP.PQC.KeygenHW at b = 2, run first); the layer unit's `kRd*` outputs are
  wired to the keygen unit's read port and the keygen read data back to the layer input every cycle (two
  JIT instances stepped in lock step: the wire is the test bench's, as for a real top level). The
  reference is `signLayer` on `keygen S 2`.

  Inputs (port order): start, loadEn, loadData, mLoadEn, layer, tree, leaf, hIn, attemptCap, rdAddr, kRdData.
  Outputs: busy, done, fail, rdOk, rdData, stage, rootHi, rootMid, rootLo, kRdLevel, kRdIdx, kRdByte.

  Compared: every byte of the layer signature (counter, 40 chain values, path, and for layer 2 the surrogates)
  and the 20-byte root. Acceptance predicate `accepts`; meta-controls: it rejects first / middle / last byte
  flipped, short, long, a swapped pair of path nodes and a wrong root, and accepts the unmutated result.
  Negative controls on the hardware: another message, one bit of S, another leaf (output differs and equals
  the reference for the changed input); the encoding cap (cap = counter: fail, no rdOk, no signature
  byte read; cap = counter + 1 finds); read gating (rdOk low and rdData 0 mid-run, after a reset, right
  after a start); reset mid-run then a clean run. Cycles per run are printed (simulation counts).
-/
import IP.PQC.HtLayerHW
import IP.PQC.KeygenHW
import IP.PQC.LeanSphincs
import Tests.PQC.LeanSphincsRef
import Sparkle.Compiler.Elab

open Sparkle.Core.Domain
open Sparkle.Core.Signal
open Sparkle.Core.JIT
open Sparkle.IP.PQC.LeanSphincs

namespace Sparkle.Tests.PQC.HtLayerHWJIT

set_option maxRecDepth 800000

def layTopPriv (start : Signal defaultDomain Bool) (loadEn : Signal defaultDomain Bool)
    (loadData : Signal defaultDomain (BitVec 8)) (mLoadEn : Signal defaultDomain Bool)
    (layer : Signal defaultDomain (BitVec 8)) (tree : Signal defaultDomain (BitVec 64))
    (leaf : Signal defaultDomain (BitVec 32)) (hIn : Signal defaultDomain (BitVec 5))
    (cap : Signal defaultDomain (BitVec 33)) (rdAddr : Signal defaultDomain (BitVec 11))
    (kRdData : Signal defaultDomain (BitVec 8)) :
    Sparkle.IP.PQC.HtLayerHW.HtLayerOut defaultDomain :=
  Sparkle.IP.PQC.HtLayerHW.htLayerHW start loadEn loadData mLoadEn layer tree leaf hIn cap rdAddr kRdData

#sim layTopPriv

def kgTopPriv (start : Signal defaultDomain Bool) (bIn : Signal defaultDomain (BitVec 4))
    (loadEn : Signal defaultDomain Bool) (loadData : Signal defaultDomain (BitVec 8))
    (rdLevel : Signal defaultDomain (BitVec 5)) (rdIdx : Signal defaultDomain (BitVec 10))
    (rdByte : Signal defaultDomain (BitVec 5)) :
    Sparkle.IP.PQC.KeygenHW.KeygenOut defaultDomain :=
  Sparkle.IP.PQC.KeygenHW.keygenHW start bIn loadEn loadData rdLevel rdIdx rdByte

#sim kgTopPriv

/-- The reference of one layer-0/1 signature with tree height `h` (the code of `signLayer`, height a parameter). -/
def layerRef (P S : Bytes) (layer tree leaf h : Nat) (M : Bytes) : Option (Bytes × Bytes) := do
  let wots ← wotsSign P S layer tree leaf M
  let leaves := (List.range (2 ^ h)).map fun j => wotsPk P S layer tree j
  let levels := merkle (treeNode P layer tree) h leaves
  let path := (List.range h).map fun z => (levels.getD z []).getD ((leaf / 2 ^ z).xor 1) []
  some (wots ++ path.flatten, (levels.getD h []).getD 0 [])

def accepts (want : Bytes × Bytes) (gotSig gotRoot : Bytes) (ok : Bool) : Bool :=
  ok && gotSig.length == want.1.length && gotRoot.length == 20 && gotSig == want.1 && gotRoot == want.2

def bytesOf (v n : Nat) : Bytes := (List.range n).map fun i => (v / 256 ^ (n - 1 - i) % 256).toUInt8

structure Result where
  finished : Bool
  rdOk : Bool
  failed : Bool
  sig : Bytes
  root : Bytes
  cycles : Nat

def loadBytes (h : JITHandle) (port enPort : UInt32) (bs : Bytes) : IO Unit := do
  for b in bs do
    JIT.setInput h enPort 1; JIT.setInput h 2 b.toNat.toUInt64
    JIT.eval h; JIT.tick h
  JIT.setInput h enPort 0

def startLayer (h : JITHandle) (layer tree leaf hh cap : Nat) : IO Unit := do
  JIT.setInput h 4 layer.toUInt64; JIT.setInput h 5 tree.toUInt64; JIT.setInput h 6 leaf.toUInt64
  JIT.setInput h 7 hh.toUInt64; JIT.setInput h 8 cap.toUInt64
  JIT.setInput h 0 1
  JIT.eval h; JIT.tick h
  JIT.setInput h 0 0

/-- One clock of the layer unit, with the keygen read port wired to it when `hk` is given. -/
def stepPair (hl : JITHandle) (hk : Option JITHandle) : IO Unit := do
  JIT.eval hl
  match hk with
  | none => JIT.tick hl
  | some k =>
    JIT.setInput k 4 (← JIT.getOutput hl 9); JIT.setInput k 5 (← JIT.getOutput hl 10)
    JIT.setInput k 6 (← JIT.getOutput hl 11)
    JIT.eval k
    JIT.setInput hl 10 (← JIT.getOutput k 9)
    JIT.eval hl
    JIT.tick hl; JIT.tick k

def runToEnd (hl : JITHandle) (hk : Option JITHandle) (limit : Nat) : IO (Bool × Nat) := do
  let mut cyc := 1
  while cyc < limit do
    stepPair hl hk
    JIT.eval hl
    if (← JIT.getOutput hl 3) != 0 || (← JIT.getOutput hl 2) != 0 then
      return (true, cyc)
    cyc := cyc + 1
  return (false, cyc)

def readSig (hl : JITHandle) (n : Nat) : IO Bytes := do
  let mut r : Bytes := []
  for a in [0:n] do
    JIT.setInput hl 9 a.toUInt64
    JIT.eval hl; JIT.tick hl; JIT.eval hl; JIT.tick hl; JIT.eval hl
    r := r ++ [(← JIT.getOutput hl 4).toUInt8]
  return r

def readRoot (hl : JITHandle) : IO Bytes := do
  JIT.eval hl
  let hi := (← JIT.getOutput hl 6).toNat
  let mid := (← JIT.getOutput hl 7).toNat
  let lo := (← JIT.getOutput hl 8).toNat
  return bytesOf (hi * 2 ^ 128 + mid * 2 ^ 64 + lo) 20

def fullRun (hl : JITHandle) (hk : Option JITHandle) (P S : Bytes) (layer tree leaf hh cap : Nat) (M : Bytes)
    (sigLen : Nat) : IO Result := do
  loadBytes hl 2 1 (P ++ S)
  loadBytes hl 2 3 M
  startLayer hl layer tree leaf hh cap
  let (fin, cyc) ← runToEnd hl hk 6000000
  JIT.eval hl
  let rdOk := (← JIT.getOutput hl 3) != 0
  let failed := (← JIT.getOutput hl 2) != 0
  let sig ← if rdOk then readSig hl sigLen else pure []
  let root ← readRoot hl
  return { finished := fin, rdOk, failed, sig, root, cycles := cyc }

def mark (b : Bool) : String := if b then "✓" else "✗"

def msgK (k : Nat) : Bytes := (List.range 20).map fun i => (i * 7 + k * 31 + 5).toUInt8

/-- The first `n` messages (of `msgK 0 ..`) whose counter at this position is at most `maxC`, with the counter. -/
def smallMsgs (P : Bytes) (layer tree leaf maxC n : Nat) : List (Bytes × Nat) :=
  let rec go (k fuel : Nat) (acc : List (Bytes × Nat)) : List (Bytes × Nat) :=
    match fuel with
    | 0 => acc
    | f + 1 =>
      if acc.length >= n then acc else
      match wotsCounter P layer tree leaf (msgK k) (maxC + 1) 0 with
      | some (c, _) => go (k + 1) f (acc ++ [(msgK k, c)])
      | none => go (k + 1) f acc
  go 0 400 []

def smallMsg (P : Bytes) (layer tree leaf maxC : Nat) : Bytes × Nat :=
  (smallMsgs P layer tree leaf maxC 1).headD (msgK 0, 0)

def runKeygen (hk : JITHandle) (S : Bytes) (b : Nat) : IO Nat := do
  JIT.reset hk
  for x in S do
    JIT.setInput hk 0 0; JIT.setInput hk 2 1; JIT.setInput hk 3 x.toNat.toUInt64
    JIT.eval hk; JIT.tick hk
  JIT.setInput hk 2 0
  JIT.setInput hk 1 b.toUInt64; JIT.setInput hk 0 1
  JIT.eval hk; JIT.tick hk
  JIT.setInput hk 0 0
  let mut cyc := 1
  while cyc < 10000000 do
    JIT.eval hk
    if (← JIT.getOutput hk 1) != 0 then
      JIT.tick hk
      return cyc
    JIT.tick hk
    cyc := cyc + 1
  return 0

def main (args : List String) : IO UInt32 := do
  IO.println "=== htLayerHW (JIT) vs the reference signLayer ==="
  let sl ← layTopPriv.Sim.load
  let hl := sl.handle
  let sk ← kgTopPriv.Sim.load
  let hk := sk.handle
  JIT.reset hl
  let S := Sparkle.Tests.PQC.LeanSphincsRef.seed
  let (_, key2) := keygen S 2
  let P := key2.P
  let mut ok := true
  -- ---- the profile height 5, layers 0 and 1 (long; `full` runs only these)
  if args.contains "full" then
    let key10 : SecretKey := ⟨S, P, key2.prf, key2.root, 10, [], []⟩
    for (layer, tree, leaf) in [(0, 0, 0), (1, 5, 31)] do
      let (M, c) := smallMsg P layer tree leaf 150
      let index := if layer == 0 then tree * 32 + leaf else tree * 1024 + leaf * 32
      match signLayer key10 index layer M with
      | some want =>
        let r ← fullRun hl none P S layer tree leaf 5 100000 M 904
        let g := r.finished && accepts want r.sig r.root r.rdOk
        IO.println s!"  {mark g} full layer {layer} (tree {tree}, leaf {leaf}, h = 5, counter {c}): {r.cycles} cycles, signature {r.sig.length} B, equals signLayer"
        ok := ok && g
      | none => IO.println s!"  ✗ signLayer found no counter"; ok := false
    IO.println (if ok then "ALL PASS (full)" else "FAIL (full)")
    return (if ok then 0 else 1)
  -- ---- layer 0 and 1, height 2
  let mut orig : Option ((Bytes × Bytes) × Bytes) := none
  for (name, layer, tree, leaf) in [("layer 0 (tree 3, leaf 1)", 0, 3, 1), ("layer 1 (tree 5, leaf 2)", 1, 5, 2)] do
    let (M, c) := smallMsg P layer tree leaf 150
    match layerRef P S layer tree leaf 2 M with
    | some want =>
      let r ← fullRun hl none P S layer tree leaf 2 100000 M 844
      let g := r.finished && accepts want r.sig r.root r.rdOk
      IO.println s!"  {mark g} {name}, h = 2, counter {c}: {r.cycles} cycles, signature {r.sig.length} B"
      ok := ok && g
      if layer == 0 then orig := some (want, M)
    | none => IO.println s!"  ✗ {name}: reference found no counter"; ok := false
  -- ---- layer 2 from the keygen kept memory (b = 2)
  let kcyc ← runKeygen hk S 2
  IO.println s!"  keygen (b = 2) for the kept memory: {kcyc} cycles"
  let leaf2 := 3
  let (M2, c2) := smallMsg P 2 0 leaf2 150
  match signLayer key2 (leaf2 * 1024) 2 M2 with
  | some want =>
    let r ← fullRun hl (some hk) P S 2 0 leaf2 2 100000 M2 1204
    let g := r.finished && accepts want r.sig r.root r.rdOk
    IO.println s!"  {mark g} layer 2 (leaf {leaf2}, b = 2, counter {c2}): {r.cycles} cycles, signature {r.sig.length} B (path + surrogates from keygen), root = kept root"
    ok := ok && g
    -- meta-controls on the predicate, using this signature
    let sg := want.1
    let n := sg.length
    let flip (i : Nat) (b : Bytes) : Bytes := b.set i (b.getD i 0 ^^^ 1)
    let swapped := (sg.set 804 (sg.getD 824 0)).set 824 (sg.getD 804 0)
    let metas : List (String × Bool) :=
      [("accepts the unmutated result", accepts want sg want.2 true),
       ("rejects first byte flipped", !accepts want (flip 0 sg) want.2 true),
       ("rejects middle byte flipped", !accepts want (flip (n / 2) sg) want.2 true),
       ("rejects last byte flipped", !accepts want (flip (n - 1) sg) want.2 true),
       ("rejects short", !accepts want sg.dropLast want.2 true),
       ("rejects long", !accepts want (sg ++ [0]) want.2 true),
       ("rejects two path nodes swapped", sg.getD 804 0 == sg.getD 824 0 || !accepts want swapped want.2 true),
       ("rejects a wrong root", !accepts want sg (flip 0 want.2) true),
       ("rejects rdOk = false", !accepts want sg want.2 false)]
    for (nm, gd) in metas do
      IO.println s!"  {mark gd} meta: predicate {nm}"
      ok := ok && gd
    -- a different leaf of the same top tree: output differs, equals the reference
    let leafB := 1
    let (MB, cB) := smallMsg P 2 0 leafB 150
    match signLayer key2 (leafB * 1024) 2 MB with
    | some wantB =>
      let rB ← fullRun hl (some hk) P S 2 0 leafB 2 100000 MB 1204
      let gB := rB.finished && accepts wantB rB.sig rB.root rB.rdOk && rB.sig != r.sig
      IO.println s!"  {mark gB} control: layer 2 leaf {leafB} (counter {cB}) -> differs from leaf {leaf2}, equals the reference ({rB.cycles} cycles)"
      ok := ok && gB
    | none => ok := false
  | none => IO.println "  ✗ layer 2: reference found no counter"; ok := false
  -- ---- controls on layer 0 with h = 1 (two leaves): shorter runs
  let (M0, c0) := smallMsg P 0 0 1 150
  let ref0 := (layerRef P S 0 0 1 1 M0).getD ([], [])
  let base ← fullRun hl none P S 0 0 1 1 100000 M0 824
  let gb := base.finished && accepts ref0 base.sig base.root base.rdOk
  IO.println s!"  {mark gb} base for the controls: layer 0, h = 1, counter {c0}: {base.cycles} cycles"
  ok := ok && gb
  let ctrl (name : String) (P' S' : Bytes) (leaf : Nat) (M' : Bytes) : IO Bool := do
    match layerRef P' S' 0 0 leaf 1 M' with
    | some want =>
      let r ← fullRun hl none P' S' 0 0 leaf 1 100000 M' 824
      let g := r.finished && accepts want r.sig r.root r.rdOk && r.sig != base.sig
      IO.println s!"  {mark g} control: {name}: output differs from the base and equals the reference of the changed input ({r.cycles} cycles)"
      pure g
    | none => IO.println s!"  ✗ control {name}: reference found no counter"; pure false
  let Mother := ((smallMsgs P 0 0 1 150 2).getD 1 (msgK 1, 0)).1
  ok := ok && (← ctrl "another message" P S 1 Mother)
  ok := ok && (← ctrl "one bit of S flipped" P (S.set 9 (S.getD 9 0 ^^^ 4)) 1 M0)
  let (ML, _) := smallMsg P 0 0 0 150
  ok := ok && (← ctrl "another leaf (0)" P S 0 ML)
  -- ---- the encoding cap: cap = counter fails (no rdOk, no signature byte readable), cap = counter + 1 finds
  let cf ← fullRun hl none P S 0 0 1 1 c0 M0 824
  let g1 := cf.finished && cf.failed && !cf.rdOk && cf.sig.isEmpty && cf.root.all (· == 0)
  IO.println s!"  {mark g1} cap = counter ({c0}): fail, no rdOk, no signature and a zero root ({cf.cycles} cycles)"
  let co ← fullRun hl none P S 0 0 1 1 (c0 + 1) M0 824
  let g2 := co.finished && accepts ref0 co.sig co.root co.rdOk && !co.failed
  IO.println s!"  {mark g2} cap = counter + 1: found, equals the reference, fail flag cleared ({co.cycles} cycles)"
  ok := ok && g1 && g2
  -- ---- read gating and reset mid-run
  loadBytes hl 2 1 (P ++ S); loadBytes hl 2 3 M0
  startLayer hl 0 0 1 1 100000
  for _ in [0:30000] do stepPair hl none
  JIT.eval hl
  JIT.setInput hl 9 10
  JIT.eval hl; JIT.tick hl; JIT.eval hl; JIT.tick hl; JIT.eval hl
  let midBusy := (← JIT.getOutput hl 0) != 0
  let midGate := (← JIT.getOutput hl 3) == 0 && (← JIT.getOutput hl 4) == 0 && (← JIT.getOutput hl 6) == 0 && (← JIT.getOutput hl 8) == 0
  IO.println s!"  {mark (midBusy && midGate)} read gating: mid-run busy, rdOk low, rdData and root read 0"
  JIT.reset hl; JIT.eval hl
  JIT.setInput hl 9 10
  JIT.eval hl; JIT.tick hl; JIT.eval hl; JIT.tick hl; JIT.eval hl
  let idle := (← JIT.getOutput hl 0) == 0 && (← JIT.getOutput hl 3) == 0 && (← JIT.getOutput hl 4) == 0
  IO.println s!"  {mark idle} reset mid-run: idle, rdOk low, rdData reads 0"
  let clean ← fullRun hl none P S 0 0 1 1 100000 M0 824
  let g3 := clean.finished && accepts ref0 clean.sig clean.root clean.rdOk
  IO.println s!"  {mark g3} a clean run after the reset equals the reference ({clean.cycles} cycles)"
  loadBytes hl 2 1 (P ++ S); loadBytes hl 2 3 M0
  startLayer hl 0 0 1 1 100000
  JIT.setInput hl 9 10
  JIT.eval hl; JIT.tick hl; JIT.eval hl; JIT.tick hl; JIT.eval hl
  let g4 := (← JIT.getOutput hl 3) == 0 && (← JIT.getOutput hl 4) == 0
  IO.println s!"  {mark g4} read gating: right after a start the previous signature reads 0"
  ok := ok && (midBusy && midGate) && idle && g3 && g4
  IO.println (if ok then "ALL PASS" else "FAIL")
  return (if ok then 0 else 1)

end Sparkle.Tests.PQC.HtLayerHWJIT
