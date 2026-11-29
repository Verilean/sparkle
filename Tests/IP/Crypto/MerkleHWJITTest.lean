/-
  Cycle-accurate JIT co-sim of `MerkleHW.merkleRootHW`, the streaming Merkle accumulator
  (4 slots), with the SHA-256 combiner played by the testbench from the pure
  `Merkle.hashInternal`: when `combineReq` rises the combiner captures
  (`combineLeft`, `combineRight`) and answers `lat` cycles later (lat = 0: in the same
  cycle, a second `eval` after reading the operands) with `combineDone` for one cycle and
  `combineOut` = SHA-256(left ‖ right); `combineOut` is garbage when `combineDone` is low.

  Ports after `#sim` (256-bit values are 8 consecutive 32-bit words, low word first):
  inputs start = 0, push = 1, leafIn = 2..9, combineOut = 10..17, combineDone = 18;
  outputs slot0..3 = 0..7, 8..15, 16..23, 24..31, occ = 32, combineLeft = 33..40,
  combineRight = 41..48, combineReq = 49, ready = 50.

  Pure reference: the binary-counter accumulator of `Merkle` (leaf i = `hashLeaf`),
  the root of 2^k leaves = `Merkle.commit`.  Per accepted push (only offered while `ready`)
  checked on every cycle: `ready` low on exactly the cycles s+1 .. s+1+(lat+1)·k after a push at s
  that needs k combines (and never otherwise), exactly k `combineReq` requests with the
  expected (left, right) operands in order and none outside (the `combineReq` level is
  also compared on EVERY cycle with the expected request level train (high lat+1 cycles per combine), independent of the
  driver's response schedule, so an extra / stretched / missing req is seen; the level is held for the
  whole wait, so an extra request raised inside a wait is not distinguishable from the held level), and once ready again the
  occupancy mask = the bits of the leaf count, each occupied slot = the root of its
  subtree (the 2^k-leaf root of the first 2^k leaves = `commit`), unoccupied slots
  untouched.  Junk: `push` is pulsed with a garbage leaf on random cycles while busy (must
  be ignored) and `leafIn` is garbage on every other cycle; `start` mid-combine resets all
  slots/occupancy to 0 and a late `combineDone` after it is ignored.  Leaf counts 1..15
  (each a fresh run after `start`), lat = 0, 1, 3.  The 16th leaf is `merkle-hw-overflow-probe`.
-/
import IP.Crypto.Proof.Merkle
import IP.Crypto.MerkleHW
import Tests.IP.Crypto.DoneHWJITHarness
import Sparkle.Compiler.Elab

open Sparkle.Core.Domain
open Sparkle.Core.Signal
open Sparkle.Core.JIT
open Sparkle.IP.Crypto.MerkleHW
open Sparkle.IP.Crypto.Merkle (hashLeaf hashInternal commit Digest)
open Sparkle.Tests.IP.Crypto.DoneHW

namespace Sparkle.Tests.IP.Crypto.MerkleHWJITTest

set_option maxRecDepth 100000
set_option maxHeartbeats 40000000

def merkleTop (start push : Signal defaultDomain Bool) (leaf cout : Signal defaultDomain (BitVec 256))
    (cdone : Signal defaultDomain Bool) : MerkleOut defaultDomain :=
  merkleRootHW start push leaf cout cdone

#sim merkleTop

def digestToNat (d : Digest) : Nat := d.foldl (fun a b => (a <<< 8) ||| b.toNat) 0
def natToDigest (v : Nat) : Digest := (List.range 32).toArray.map fun i => UInt8.ofNat ((v >>> ((31 - i) * 8)) &&& 0xFF)
def combine (l r : Nat) : Nat := digestToNat (hashInternal (natToDigest l) (natToDigest r))
def leafD (i : Nat) : Nat := digestToNat (hashLeaf (100 + i))

structure Obs where
  slots : Array Nat
  occ : Nat
  left : Nat
  right : Nat
  req : Bool
  ready : Bool
  deriving Inhabited

/-- Reference accumulator: slots (4), push of leaf `x`; returns (new slots, occ, combine operand list). -/
def refPush (slots : Array Nat) (occ : Nat) (x : Nat) : Array Nat × Nat × Array (Nat × Nat) := Id.run do
  let mut s := slots
  let mut o := occ
  let mut carry := x
  let mut ops : Array (Nat × Nat) := #[]
  for k in [0:4] do
    if o.testBit k then
      ops := ops.push (s[k]!, carry)
      carry := combine s[k]! carry
      o := o - (1 <<< k)
    else
      s := s.set! k carry
      o := o + (1 <<< k)
      return (s, o, ops)
  return (s, o, ops)  -- overflow (not reachable below 16 leaves)

def readObs (h : JITHandle) : IO Obs := do
  let mut slots := #[]
  for k in [0:4] do slots := slots.push (← getWords h (8 * k) 8)
  let occ := (← JIT.getOutput h 32).toNat
  let left ← getWords h 33 8
  let right ← getWords h 41 8
  let req := (← JIT.getOutput h 49) != 0
  let ready := (← JIT.getOutput h 50) != 0
  pure { slots, occ, left, right, req, ready }

/-- One run: `start`, then pushes of `leaves`; each push offered on a ready cycle after
    `gap` idle cycles; garbage `push` pulses while busy.  Combiner latency `lat`.
    With `midPush = some m`, a second `start` is pulsed 2 cycles after push m (inside its
    combine for lat >= 2), `combineDone` is driven with garbage for 3 cycles after it, and
    the remaining leaves are pushed into the freshly reset tree.
    Returns the per-cycle trace, the push cycles, the combiner requests (cycle, left,
    right) and the cycle of the mid `start` (0 if none). -/
def run (h : JITHandle) (lat : Nat) (leaves : Array Nat) (gap : Nat) (midPush : Option Nat := none) :
    IO (Array Obs × Array Nat × Array (Nat × Nat × Nat) × Nat) := do
  JIT.reset h
  let mut tr : Array Obs := #[]
  let mut pushes : Array Nat := #[]
  let mut reqs : Array (Nat × Nat × Nat) := #[]
  let mut pending : Option (Nat × Nat) := none   -- (due cycle, out)
  let mut seed := 31
  let mut next := 0
  let mut idle := 0
  let mut c := 0
  let mut midCycle := 0
  let mut stale := 0
  while c < 40000 && (next < leaves.size || pending.isSome || tr.size < 4 || !(tr.back!.ready) || idle < 8) do
    seed := lcg seed
    let isMid := match midPush with
      | some m => midCycle == 0 && pushes.size == m + 1 && c == pushes[m]! + 2
      | none => false
    let doStart := c == 1 || isMid
    let staleNow := stale
    JIT.setInput h 0 (if doStart then 1 else 0)
    JIT.setInput h 1 0
    setWords h 2 8 (garbage seed 1 256)
    if stale > 0 then
      JIT.setInput h 18 1
      setWords h 10 8 (garbage seed 3 256)
      stale := stale - 1
    else
      JIT.setInput h 18 0
      setWords h 10 8 (garbage seed 2 256)
    JIT.eval h
    let mut o ← readObs h
    -- `ready` does not depend on the inputs: decide the push (real when ready, garbage when busy)
    let doPush := !doStart && c ≥ 3 && next < leaves.size && o.ready && idle ≥ gap && staleNow == 0
    let junkPush := !doStart && !doPush && !o.ready && (seed >>> 20) % 3 == 0
    if doPush || junkPush then
      JIT.setInput h 1 1
      if doPush then setWords h 2 8 leaves[next]!
      JIT.eval h
      o ← readObs h
    if o.req && pending.isNone && !doStart then
      pending := some (c + lat, combine o.left o.right)
      reqs := reqs.push (c, o.left, o.right)
    match pending with
    | some (due, out) =>
      if due == c && staleNow == 0 then
        JIT.setInput h 18 1
        setWords h 10 8 out
        JIT.eval h
        o ← readObs h
        pending := none
    | none => pure ()
    if isMid then
      pending := none
      midCycle := c
      stale := 3
    if doPush then
      pushes := pushes.push c
      next := next + 1
      idle := 0
    else idle := idle + 1
    tr := tr.push o
    JIT.tick h
    c := c + 1
  pure (tr, pushes, reqs, midCycle)

/-- Check a run (or a slice of one that starts right after a reset) against the reference
    accumulator.  `leaves[i]` is the leaf of `pushes[i]`. -/
def check1 (name : String) (lat : Nat) (leaves : Array Nat) (tr : Array Obs) (pushes : Array Nat)
    (reqs : Array (Nat × Nat × Nat)) (from0 : Nat := 2) : Array String := Id.run do
  let mut errs : Array String := #[]
  let mut slots : Array Nat := Array.replicate 4 0
  let mut occ := 0
  if pushes.size != leaves.size then
    errs := errs.push s!"{name}: {pushes.size} pushes issued, expected {leaves.size}"
  let first := if pushes.size > 0 then pushes[0]! else tr.size
  for c in [from0:first] do
    let o := tr[c]!
    if o.req || !o.ready || o.occ != 0 || o.slots != #[0, 0, 0, 0] then
      errs := errs.push s!"{name}: cycle {c} before the first push is not idle / all zero (req {o.req}, ready {o.ready}, occ {o.occ})"
      break
  let mut usedReqs := 0
  -- expected `combineReq` level train (high lat+1 cycles per combine, the design holds it until `combineDone`); compared with the live trace below
  let mut wantReq : Array Bool := Array.replicate tr.size false
  for i in [0:min pushes.size leaves.size] do
    let s := pushes[i]!
    let (slots', occ', ops) := refPush slots occ leaves[i]!
    let k := ops.size
    let busyLen := 1 + (lat + 1) * k
    -- `combineReq` is a level: high while the current level waits for `combineDone`, i.e. lat+1 cycles per combine
    for j in [0:k] do
      for t in [0:lat + 1] do wantReq := wantReq.set! (s + 1 + j * (lat + 1) + t) true
    let hi := if i + 1 < pushes.size then pushes[i+1]! else tr.size
    for c in [s+1:min hi tr.size] do
      let want := !(c ≤ s + busyLen)
      if tr[c]!.ready != want then
        errs := errs.push s!"{name} push {i} (cycle {s}): ready = {tr[c]!.ready} at +{c - s}, expected {want} (busy {busyLen} cycles, {k} combines)"
        break
    let rs := reqs.filter fun r => r.1 > s && r.1 ≤ s + busyLen
    usedReqs := usedReqs + rs.size
    if rs.size != k then
      errs := errs.push s!"{name} push {i}: {rs.size} combine requests, expected {k}"
    else
      for j in [0:k] do
        if rs[j]!.2.1 != ops[j]!.1 || rs[j]!.2.2 != ops[j]!.2 then
          errs := errs.push s!"{name} push {i}: combine {j} operands differ from the expected (slot, carry)"
        let wantC := s + 1 + j * (lat + 1)
        if rs[j]!.1 != wantC then
          errs := errs.push s!"{name} push {i}: combine {j} requested at +{rs[j]!.1 - s}, expected +{wantC - s}"
    let c := s + busyLen + 1
    if c < tr.size then
      let o := tr[c]!
      if o.occ != occ' then errs := errs.push s!"{name} push {i}: occ {o.occ} after the push, expected {occ'}"
      for b in [0:4] do
        if occ'.testBit b && o.slots[b]! != slots'[b]! then
          errs := errs.push s!"{name} push {i}: slot {b} differs from the expected subtree root"
    slots := slots'
    occ := occ'
  if usedReqs != reqs.size then
    errs := errs.push s!"{name}: {reqs.size - usedReqs} combine requests outside the push windows"
  -- `combineReq` as seen on EVERY cycle of the trace (not only the driver's recorded requests):
  -- must equal the expected level train (extra req while busy / idle, stretched req, missing req)
  let bad := (List.range tr.size).filter fun c => c ≥ from0 && tr[c]!.req != wantReq[c]!
  if !bad.isEmpty then
    let c := bad.head!
    errs := errs.push s!"{name}: combineReq is {tr[c]!.req} at cycle {c} (expected {wantReq[c]!}); {bad.length} cycle(s) differ"
  return errs

def leavesN (n : Nat) : Array Nat := (List.range n).toArray.map leafD

def main : IO Unit := do
  IO.println "=== merkleRootHW — cycle-accurate JIT co-sim (SHA-256 combiner modelled) ==="
  (← IO.getStdout).flush
  let sim ← merkleTop.Sim.load
  let h := sim.handle
  let mut ok := true
  for lat in [0, 1, 3] do
    let mut bad := 0
    let mut cycles := 0
    for n in [1:16] do
      let leaves := leavesN n
      let (tr, pushes, reqs, _) ← run h lat leaves (n % 3)
      cycles := cycles + tr.size
      let errs := check1 s!"lat={lat} n={n}" lat leaves tr pushes reqs
      if !errs.isEmpty then
        bad := bad + 1
        for e in errs.toList.take 4 do IO.println s!"  ✗ {e}"
    IO.println s!"  {if bad == 0 then "✓" else "✗"} lat={lat}: leaf counts 1..15, {cycles} cycles, {bad} failing"
    ok := (bad == 0) && ok
  -- start mid-combine resets everything; a late combineDone is ignored
  for lat in [2, 3, 5] do
    let leaves := leavesN 6
    let (tr, pushes, reqs, mid) ← run h lat leaves 0 (some 1)
    -- pushes 0,1 before the reset (push 1 needs a combine), pushes 2..5 after it
    let post := pushes.extract 2 pushes.size
    let errs := check1 s!"lat={lat} start-mid" lat (leaves.extract 2 6) (tr.extract mid tr.size) (post.map (· - mid))
      (reqs.filter (·.1 > mid) |>.map fun r => (r.1 - mid, r.2.1, r.2.2)) 1
    let zero := tr[mid + 1]!.occ == 0 && tr[mid + 1]!.slots == #[0, 0, 0, 0] && tr[mid + 1]!.ready && !tr[mid + 1]!.req
    for e in errs.toList.take 4 do IO.println s!"  ✗ {e}"
    IO.println s!"  {if errs.isEmpty && zero then "✓" else "✗"} lat={lat}: start at +2 after a combining push resets slots/occ, stale combineDone ignored, 4 further leaves ok"
    ok := (errs.isEmpty && zero) && ok
  IO.println "-- negative controls"
  let leaves := leavesN 7
  let (tr, pushes, reqs, _) ← run h 1 leaves 0
  ok := (← check "unmodified run passes" (check1 "x" 1 leaves tr pushes reqs).isEmpty) && ok
  ok := (← check "wrong combiner latency in the model flagged" (!(check1 "x" 2 leaves tr pushes reqs).isEmpty)) && ok
  ok := (← check "other leaves flagged" (!(check1 "x" 1 (leavesN 8 |>.extract 1 8) tr pushes reqs).isEmpty)) && ok
  let last := pushes.back! + 2   -- leaf 7 lands in the empty slot 0: no combine, state visible 2 cycles after the push
  ok := (← check "a flipped slot word flagged"
    (!(check1 "x" 1 leaves (tr.modify last fun o => { o with slots := o.slots.modify 0 (· ^^^ 1) }) pushes reqs).isEmpty)) && ok
  ok := (← check "a wrong occupancy flagged"
    (!(check1 "x" 1 leaves (tr.modify last fun o => { o with occ := o.occ ^^^ 8 }) pushes reqs).isEmpty)) && ok
  ok := (← check "ready stuck high during a combine flagged"
    (!(check1 "x" 1 leaves (tr.modify (pushes[1]! + 2) fun o => { o with ready := true }) pushes reqs).isEmpty)) && ok
  ok := (← check "a missing combine request flagged"
    (!(check1 "x" 1 leaves tr pushes (reqs.eraseIdx! 0)).isEmpty)) && ok
  ok := (← check "an extra combine request flagged"
    (!(check1 "x" 1 leaves tr pushes (reqs.push (3, 0, 0))).isEmpty)) && ok
  -- controls on the combineReq observation itself: injected into the LIVE trace (the driver's own
  -- `reqs` stay untouched, so only the per-cycle observation of `tr[c].req` can see them)
  for lat in [0, 1, 3] do
    let leaves := leavesN 7
    let (tr, pushes, reqs, _) ← run h lat leaves 0
    let nm := s!"combineReq lat={lat}"
    ok := (← check s!"{nm}: unmodified trace accepted" (check1 "x" lat leaves tr pushes reqs).isEmpty) && ok
    let c0 := reqs[0]!.1
    let flip (c : Nat) (v : Bool) := tr.modify c fun o => { o with req := v }
    ok := (← check s!"{nm}: extra req on the last busy cycle of a 2-combine push (cycle {pushes[3]! + 1 + 2 * (lat + 1)}) rejected"
      (!(check1 "x" lat leaves (flip (pushes[3]! + 1 + 2 * (lat + 1)) true) pushes reqs).isEmpty)) && ok
    ok := (← check s!"{nm}: req stretched by 1 cycle (cycle {c0 + lat + 1}) rejected"
      (!(check1 "x" lat leaves (flip (c0 + lat + 1) true) pushes reqs).isEmpty)) && ok
    ok := (← check s!"{nm}: extra req while idle (cycle {tr.size - 3}) rejected"
      (!(check1 "x" lat leaves (flip (tr.size - 3) true) pushes reqs).isEmpty)) && ok
    ok := (← check s!"{nm}: extra req while idle before the first push (cycle 3) rejected"
      (!(check1 "x" lat leaves (flip 3 true) pushes reqs).isEmpty)) && ok
    ok := (← check s!"{nm}: req dropped in the trace (cycle {c0}) rejected"
      (!(check1 "x" lat leaves (flip c0 false) pushes reqs).isEmpty)) && ok
  JIT.destroy h
  if !ok then
    IO.println "\nFAIL"
    IO.Process.exit 1
  IO.println "\nALL PASS"

/-- Probe: the 16th leaf.  The module doc promises up to 2^4 = 16 leaves, but the root of a full
    16-leaf tree would live in a fifth slot (the root of 2^k leaves is in slot k) which does not
    exist.  Checked: after the 16th push `ready` returns and the 16-leaf `Merkle.commit` root is
    visible in one of the slots. -/
def overflowMain : IO Unit := do
  IO.println "=== merkleRootHW — 16th leaf ==="
  (← IO.getStdout).flush
  let sim ← merkleTop.Sim.load
  let h := sim.handle
  let leaves := leavesN 16
  let (tr, pushes, reqs, _) ← run h 1 leaves 0
  let errs := check1 "16 leaves" 1 (leaves.extract 0 15) (tr.extract 0 pushes[15]!) (pushes.extract 0 15) (reqs.filter (·.1 ≤ pushes[15]!))
  let o := tr[tr.size - 1]!
  for e in errs.toList.take 4 do IO.println s!"  ✗ {e}"
  IO.println s!"  {if errs.isEmpty then "✓" else "✗"} the first 15 leaves behave"
  IO.println s!"  after the 16th push: occ {o.occ}, slot 3 (root of leaves 0..7) {if o.slots[3]! == digestToNat (commit ((List.range 8).toArray.map fun i => 100 + i)) then "still the 8-leaf root (stale)" else "other"}"
  let root := digestToNat (commit ((List.range 16).toArray.map fun i => 100 + i))
  let s := pushes[15]!
  let found := o.slots.any (· == root)
  IO.println s!"  final: ready {o.ready}, occ {o.occ}, slots hold the 16-leaf root: {found}"
  IO.println s!"  {if found then "✓" else "✗"} the 16-leaf root is observable after the 16th push (module doc: up to 16 leaves)"
  discard (pure s)
  JIT.destroy h
  if !found || !o.ready || !errs.isEmpty then
    IO.println "\nFAIL"
    IO.Process.exit 1
  IO.println "\nALL PASS"

end Sparkle.Tests.IP.Crypto.MerkleHWJITTest
