/-
  Cycle-accurate JIT co-sim of the multi-block GHASH engine `GHASHHW.ghashFullHW`
  (IDLE / BUSY FSM around `gmulHW`).  Ports after `#sim` (128-bit values are 4
  consecutive 32-bit words, low word first): inputs start = 0, hIn = 1..4, blockIn =
  5..8, blockValid = 9; outputs result = 0..3, ready = 4.

  Reference: `GHASH.gmul`, Y_i = (Y_{i-1} xor X_i) * H, Y_0 = 0 (pure data).
  `main` (CI) feeds blocks X_i = Y_{i-1} xor r_i with r_i EVEN, i.e. the multiplier operand
  (Y xor X) always has bit 0 clear, because `gmulHW` ignores bit 0 of its x operand (defect
  found by `gmul-hw-jit-test`; this test must not depend on it).  Per message (H, k blocks;
  k = 1, 2, 3, 5, 8 and H = the GCM test-case-2 hash key, all-ones, 1, random), on every
  cycle: after `start` (a pulse on an idle cycle) `result` = 0 and `ready` = 1; a block
  offered on a ready cycle (`blockValid` with `blockIn`) is accepted: `ready` is low on
  exactly the next 129 cycles, `result` keeps the previous Y during them and becomes Y_i
  on the cycle `ready` returns (+130), `blockValid` pulses with garbage blocks while busy
  are ignored, `blockIn` / `hIn` are garbage when not used (H is latched at `start`);
  blocks offered on the first ready cycle (back to back) and after 0..7 idle cycles; the
  result holds in the idle cycles.  Messages run back to back, each with a fresh `start`.
  NOT covered here: arbitrary blocks (see `ghash-hw-natural-blocks-probe`) and `start` while
  busy / together with `blockValid` (see `ghash-hw-start-busy-probe`).
-/
import IP.Crypto.Codec.GHASH
import IP.Crypto.GHASHHW
import Tests.IP.Crypto.DoneHWJITHarness
import Sparkle.Compiler.Elab

open Sparkle.Core.Domain
open Sparkle.Core.Signal
open Sparkle.Core.JIT
open Sparkle.IP.Crypto.GHASHHW
open Sparkle.Tests.IP.Crypto.DoneHW

namespace Sparkle.Tests.IP.Crypto.GHashFullHWJITTest

set_option maxRecDepth 100000
set_option maxHeartbeats 40000000

def ghTop (start : Signal defaultDomain Bool) (h b : Signal defaultDomain (BitVec 128))
    (v : Signal defaultDomain Bool) : GHashOut defaultDomain :=
  ghashFullHW start h b v

#sim ghTop

def gm (x y : Nat) : Nat :=
  (Sparkle.IP.Crypto.GHASH.gmul (BitVec.ofNat 128 x) (BitVec.ofNat 128 y)).toNat

structure S where
  h : JITHandle
  errs : IO.Ref (Array String)
  seed : IO.Ref Nat
  cycle : IO.Ref Nat

/-- One cycle with the given inputs; returns (result, ready). -/
def cyc (s : S) (start : Bool) (hIn blk : Nat) (valid : Bool) : IO (Nat × Bool) := do
  JIT.setInput s.h 0 (if start then 1 else 0)
  setWords s.h 1 4 hIn
  setWords s.h 5 4 blk
  JIT.setInput s.h 9 (if valid then 1 else 0)
  JIT.eval s.h
  let r ← getWords s.h 0 4
  let rd := (← JIT.getOutput s.h 4) != 0
  JIT.tick s.h
  s.cycle.modify (· + 1)
  pure (r, rd)

def junk (s : S) (salt : Nat) : IO (Nat × Nat) := do
  let sd ← s.seed.modifyGet fun x => let y := lcg x; (y, y)
  pure (garbage sd salt 128, garbage sd (salt + 1) 128)

def fail (s : S) (msg : String) : IO Unit := do
  let c ← s.cycle.get
  s.errs.modify (·.push s!"cycle {c}: {msg}")

def expectState (s : S) (what : String) (got : Nat × Bool) (y : Nat) (ready : Bool) : IO Unit := do
  if got.1 != y then fail s s!"{what}: result {hexN got.1} expected {hexN y}"
  if got.2 != ready then fail s s!"{what}: ready = {got.2} expected {ready}"

/-- One accepted block: the cycle with `blockValid`, 129 busy cycles, then the update. -/
def block (s : S) (hv : Nat) (y x : Nat) (junkValid : Bool) : IO Nat := do
  let y' := gm (y ^^^ x) hv
  let (jh, jb) ← junk s 3
  let r0 ← cyc s false jh x true      -- accepted here (ready was high before this cycle)
  expectState s "accept cycle" r0 y true
  for i in [0:129] do
    let (jh, jb) ← junk s (10 + i)
    let sd ← s.seed.get
    let v := junkValid && (sd >>> 21) % 3 == 0
    let r ← cyc s false jh jb v
    expectState s s!"busy +{i + 1}" r y false
  let (jh, jb) ← junk s 4
  let r ← cyc s false jh jb false
  expectState s "block done (+130)" r y' true
  pure y'

def message (s : S) (hv : Nat) (xs : Array Nat) (gap : Nat) (natural : Bool) : IO Unit := do
  let (jh, jb) ← junk s 5
  let r ← cyc s true hv jb false
  expectState s "start cycle (ready, old state)" r (r.1) true
  let (jh2, jb2) ← junk s 6
  let r ← cyc s false jh2 jb2 false
  expectState s "after start" r 0 true
  let mut y := 0
  for i in [0:xs.size] do
    for _ in [0:(gap + i) % 8] do
      let (jh, jb) ← junk s 7
      let r ← cyc s false jh jb false
      expectState s "idle hold" r y true
    let x := if natural then xs[i]! else (y ^^^ xs[i]!)
    y ← block s hv y x true

def evenRand (s : S) : IO Nat := do
  let (a, _) ← junk s 9
  pure (a &&& ((1 <<< 128) - 2))

def main : IO Unit := do
  IO.println "=== ghashFullHW — cycle-accurate JIT co-sim ==="
  (← IO.getStdout).flush
  let sim ← ghTop.Sim.load
  let h := sim.handle
  let s : S := { h, errs := ← IO.mkRef #[], seed := ← IO.mkRef 5, cycle := ← IO.mkRef 0 }
  let mut ok := true
  JIT.reset h
  -- 4 idle cycles: reset state is ready, result 0
  for _ in [0:4] do
    let r ← cyc s false 0 0 false
    expectState s "reset state" r 0 true
  let hs := #[0x66e94bd4ef8a2c3b884cfa59ca342b2e, (1 <<< 128) - 1, 1, 1 <<< 127, 0xdeadbeef]
  let ks := #[1, 2, 3, 5, 8]
  for m in [0:hs.size] do
    let mut xs : Array Nat := #[]
    for _ in [0:ks[m]!] do xs := xs.push (← evenRand s)
    message s hs[m]! xs m false
  let errs ← s.errs.get
  for e in errs.toList.take 8 do IO.println s!"  ✗ {e}"
  let cycles ← s.cycle.get
  IO.println s!"  {if errs.isEmpty then "✓" else "✗"} {hs.size} messages ({ks.toList} blocks), {cycles} cycles: ready / result / acceptance every cycle"
  ok := errs.isEmpty
  IO.println "-- negative controls"
  -- a wrong reference (other H) must be flagged on the live design
  s.errs.set #[]
  JIT.reset h
  let r ← cyc s false 0 0 false
  discard (pure r)
  let x ← evenRand s
  discard (cyc s true hs[0]! 0 false)
  discard (cyc s false 0 0 false)
  let _ ← block s hs[1]! 0 x false      -- model H differs from the latched H
  ok := (← check "a block checked against another H is flagged" (!(← s.errs.get).isEmpty)) && ok
  s.errs.set #[]
  JIT.reset h
  discard (cyc s false 0 0 false)
  discard (cyc s true hs[0]! 0 false)
  discard (cyc s false 0 0 false)
  let x2 ← evenRand s
  discard (cyc s false 0 x2 true)
  for _ in [0:128] do discard (cyc s false 0 0 false)
  let r2 ← cyc s false 0 0 false     -- cycle +129: still busy
  expectState s "probe +129" r2 0 true
  ok := (← check "ready expected one cycle early is flagged" (!(← s.errs.get).isEmpty)) && ok
  JIT.destroy h
  if !ok then
    IO.println "\nFAIL"
    IO.Process.exit 1
  IO.println "\nALL PASS"

/-- Probe: natural blocks (no restriction on Y xor X): exposes the `gmulHW` dropped-bit defect through
    the GHASH engine, e.g. the NIST GCM test case 2 block. -/
def naturalMain : IO Unit := do
  IO.println "=== ghashFullHW — natural blocks ==="
  (← IO.getStdout).flush
  let sim ← ghTop.Sim.load
  let h := sim.handle
  let s : S := { h, errs := ← IO.mkRef #[], seed := ← IO.mkRef 5, cycle := ← IO.mkRef 0 }
  JIT.reset h
  for _ in [0:2] do discard (cyc s false 0 0 false)
  message s 0x66e94bd4ef8a2c3b884cfa59ca342b2e #[0x0388dace60b6a392f328c2b971b2fe78, 0x5e2ec746917062882c85b0685353deb7, 1, 3] 0 true
  let errs ← s.errs.get
  for e in errs.toList.take 6 do IO.println s!"  ✗ {e}"
  IO.println s!"  {if errs.isEmpty then "✓" else "✗"} GHASH over natural blocks"
  JIT.destroy h
  if !errs.isEmpty then
    IO.println "\nFAIL"
    IO.Process.exit 1
  IO.println "\nALL PASS"

/-- Probe: `start` while busy must not leave a stale multiply behind (documented as a reset: state
    cleared), and `start` together with `blockValid` must not start a multiply. -/
def startBusyMain : IO Unit := do
  IO.println "=== ghashFullHW — start while busy ==="
  (← IO.getStdout).flush
  let sim ← ghTop.Sim.load
  let h := sim.handle
  let s : S := { h, errs := ← IO.mkRef #[], seed := ← IO.mkRef 5, cycle := ← IO.mkRef 0 }
  let hv := 0x66e94bd4ef8a2c3b884cfa59ca342b2e
  let mut ok := true
  -- A: start 50 cycles into a block, then nothing: Y must stay 0 for the next 300 cycles
  JIT.reset h
  discard (cyc s true hv 0 false)
  discard (cyc s false 0 0 false)
  discard (cyc s false 0 0x1234 true)            -- block accepted
  for _ in [0:49] do discard (cyc s false 0 0 false)
  discard (cyc s true hv 0 false)                -- start while busy
  s.errs.set #[]
  let mut firstBad := none
  for i in [0:300] do
    let r ← cyc s false 0 0 false
    if (r.1 != 0 || !r.2) && firstBad.isNone then firstBad := some (i + 1, r.1, r.2)
  match firstBad with
  | some (i, v, rd) => IO.println s!"  ✗ A: after a start mid-block, state changes by itself at +{i}: result {hexN v} ready {rd} (expected result 0, ready 1 for ever)"
  | none => IO.println "  ✓ A: a start mid-block leaves Y = 0 and ready = 1"
  ok := firstBad.isNone && ok
  -- B: start and blockValid in the same cycle
  JIT.reset h
  discard (cyc s false 0 0 false)
  discard (cyc s true hv 0x1000 true)
  let mut badB := none
  for i in [0:300] do
    let r ← cyc s false 0 0 false
    if (r.1 != 0 || !r.2) && badB.isNone then badB := some (i + 1, r.1, r.2)
  match badB with
  | some (i, v, rd) => IO.println s!"  ✗ B: start with blockValid in the same cycle: state changes by itself at +{i}: result {hexN v} ready {rd} (expected result 0, ready 1)"
  | none => IO.println "  ✓ B: start with blockValid in the same cycle leaves Y = 0, ready = 1"
  ok := badB.isNone && ok
  JIT.destroy h
  if !ok then
    IO.println "\nFAIL"
    IO.Process.exit 1
  IO.println "\nALL PASS"

end Sparkle.Tests.IP.Crypto.GHashFullHWJITTest
