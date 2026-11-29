/-
  Closed-loop cycle-accurate JIT co-sim of the Ed25519 point-op FSM (`pointOpHW`, extended twisted
  Edwards double / unified add) and the double-and-add scalar-mul FSM (`scalarMulHW`) (generic
  `DoneHWJITHarness` + `BlockEngineJITHarness`), same method as `secp256k1-jac-hw-jit-test` / `p256-jac-hw-jit-test`: the field
  multiplier under the point-op FSM computes a*b mod p, the point-op engine under the scalar-mul FSM
  computes the pure `Ed25519PointExt.double` / `.add` (complete formulas: no special cases), each
  answering `lat` cycles after its start pulse (garbage on the result ports otherwise).

  Ports after `#sim` (256-bit values = 8 consecutive 32-bit words, low word first):
  pointOp: inputs start = 0, opDouble = 1, x1,y1,z1,t1 = 2,10,18,26, x2,y2,z2,t2 = 34,42,50,58,
  mulResult = 66, mulDone = 74; outputs xOut,yOut,zOut,tOut = 0,8,16,24, done = 32, mulStart = 33,
  mulA = 34, mulB = 42.  scalarMul: inputs start = 0, k = 1, px,py,pz,pt = 9,17,25,33, poResX,Y,Z,T =
  41,49,57,65, poResDone = 73; outputs xOut,yOut,zOut,tOut = 0,8,16,24, done = 32, poStart = 33,
  poOpDouble = 34, poX1,Y1,Z1,T1 = 35,43,51,59, poX2,Y2,Z2,T2 = 67,75,83,91.

  Point-op FSM (lat 1 / 3; operands latched at start, garbage afterwards): 8 multiplier starts for a
  double and 9 for an add at start + 1 + k (lat + 1), `done` exactly once at start + n (lat + 1) + 1,
  (X, Y, Z, T) at `done` = the pure formula result, stable until the next start; doubles / adds of
  multiples of the base point (Z = 1 and Z-scaled representations), back to back and with gaps.
  NOT checked: the individual operand pairs.
  Scalar-mul FSM: the op sequence of the module doc (per bit 255..0: a double, then an add of P only
  when the bit is set; R starts at the identity (0, 1, 1, 0)) with the expected operands in order at
  start + 1 + k (lat + 1), `done` once at start + (256 + popcount k) (lat + 1) + 1, R at `done` =
  the model's R and its affine point = `Ed25519PointExt.mulScalar k P` (independent of the model);
  k = 0, 1, 2, 3, 0xff, 2^255, 2^256 - 1, 2^252 + 27742317777372353535851937790883648493 - 1 style
  patterns and seeded random k; base points B and 5B (Z-scaled).  The latency is data dependent
  (the add is skipped for a clear bit): checked exactly per request.
-/
import IP.Crypto.Proof.Ed25519Field
import IP.Crypto.Proof.Ed25519PointExt
import IP.Crypto.Proof.Ed25519Sign
import IP.Crypto.Ed25519PointOpHW
import IP.Crypto.Ed25519ScalarMulHW
import Tests.IP.Crypto.BlockEngineJITHarness
import Sparkle.Compiler.Elab

open Sparkle.Core.Domain
open Sparkle.Core.Signal
open Sparkle.Core.JIT
open Sparkle.Tests.IP.Crypto.DoneHW
open Sparkle.Tests.IP.Crypto.BlockEngine
open Sparkle.IP.Crypto.Ed25519PointExt (Point)

namespace Sparkle.Tests.IP.Crypto.Ed25519PointHWJITTest

set_option maxRecDepth 100000
set_option maxHeartbeats 40000000

abbrev D := defaultDomain

def edPO (s o : Signal D Bool) (x1 y1 z1 t1 x2 y2 z2 t2 mr : Signal D (BitVec 256)) (md : Signal D Bool) :=
  Sparkle.IP.Crypto.Ed25519PointOpHW.pointOpHW s o x1 y1 z1 t1 x2 y2 z2 t2 mr md
def edSM (s : Signal D Bool) (k px py pz pt rx ry rz rt : Signal D (BitVec 256)) (rd : Signal D Bool) :=
  Sparkle.IP.Crypto.Ed25519ScalarMulHW.scalarMulHW s k px py pz pt rx ry rz rt rd

#sim edPO
#sim edSM

def p : Nat := Sparkle.IP.Crypto.Ed25519Field.p
def Lord : Nat := Sparkle.IP.Crypto.Ed25519Sign.curveOrderL

abbrev T4 := Array Nat

def toP (a : T4) : Point := { x := a[0]!, y := a[1]!, z := a[2]!, t := a[3]! }
def ofP (q : Point) : T4 := #[q.x, q.y, q.z, q.t]

def scale (a : T4) (lam : Nat) : T4 := a.map fun v => v * lam % p

def multiple (j : Nat) (lam : Nat) : T4 :=
  scale (ofP (Sparkle.IP.Crypto.Ed25519PointExt.mulScalar j Sparkle.IP.Crypto.Ed25519PointExt.generator)) lam

def affine (a : T4) : Nat × Nat := Sparkle.IP.Crypto.Ed25519PointExt.toAffine (toP a)

def rdbl (a : T4) : T4 := ofP (Sparkle.IP.Crypto.Ed25519PointExt.double (toP a))
def radd (a b : T4) : T4 := ofP (Sparkle.IP.Crypto.Ed25519PointExt.add (toP a) (toP b))

def readT4 (h : JITHandle) (base : Nat) : IO (Array Nat) := do
  pure #[← getWords h base 8, ← getWords h (base + 8) 8, ← getWords h (base + 16) 8, ← getWords h (base + 24) 8]

def poDut (h : JITHandle) (hold : Bool) : Dut where
  handle := h
  hold := hold
  set := fun ins st => do
    JIT.setInput h 0 (if st then 1 else 0)
    JIT.setInput h 1 (UInt64.ofNat ins[0]!)
    for i in [0:8] do setWords h (2 + 8 * i) 8 ins[1 + i]!
  junk := fun seed => do
    JIT.setInput h 0 0
    JIT.setInput h 1 (UInt64.ofNat ((seed >>> 13) % 2))
    for i in [0:8] do setWords h (2 + 8 * i) 8 (garbage seed (1 + i) 256)
  read := do
    let outs ← readT4 h 0
    pure { done := (← JIT.getOutput h 32) != 0, outs }

def poEDut (h : JITHandle) (hold : Bool) (lat : Nat) : EDut where
  dut := poDut h hold
  setEngine := fun dn outs => do
    JIT.setInput h 74 (if dn then 1 else 0)
    let v := if dn then outs[0]! else outs.foldl (fun a w => (a <<< 32) ^^^ w) 0
    setWords h 66 8 v
  readEngine := do
    let bs := (← JIT.getOutput h 33) != 0
    pure (bs, { hIn := #[], win := #[← getWords h 34 8, ← getWords h 42 8] })
  model := fun b => #[b.win[0]! * b.win[1]! % p]
  lat := lat

def poReq (dbl : Bool) (a b : T4) : Req × Array Block :=
  let r := if dbl then rdbl a else radd a b
  ({ inputs := #[if dbl then 1 else 0] ++ a ++ b, expect := some r },
   Array.replicate (if dbl then 8 else 9) { hIn := #[], win := #[] })

def poReqs : Array (Req × Array Block) := Id.run do
  let pts : Array T4 := #[multiple 1 1, multiple 3 1, multiple 5 0x1234567, multiple 7 0xdeadbeef, multiple 11 3,
    multiple 12345 0xabcdef, multiple 1 5]
  let mut rs := #[]
  for i in [0:pts.size] do
    rs := rs.push (poReq true pts[i]! pts[i]!)
    rs := rs.push (poReq false pts[i]! pts[(i + 2) % pts.size]!)
  -- the unified add is complete: P + P and identity operands are fine
  rs := rs.push (poReq false pts[0]! pts[0]!)
  rs := rs.push (poReq false #[0, 1, 1, 0] pts[1]!)
  rs := rs.push (poReq true #[0, 1, 1, 0] #[0, 1, 1, 0])
  return rs

def smDut (h : JITHandle) (hold : Bool) : Dut where
  handle := h
  hold := hold
  set := fun ins st => do
    JIT.setInput h 0 (if st then 1 else 0)
    for i in [0:5] do setWords h (1 + 8 * i) 8 ins[i]!
  junk := fun seed => do
    JIT.setInput h 0 0
    for i in [0:5] do setWords h (1 + 8 * i) 8 (garbage seed (1 + i) 256)
  read := do
    let outs ← readT4 h 0
    pure { done := (← JIT.getOutput h 32) != 0, outs }

def smEDut (h : JITHandle) (hold : Bool) (lat : Nat) : EDut where
  dut := smDut h hold
  setEngine := fun dn outs => do
    JIT.setInput h 73 (if dn then 1 else 0)
    for i in [0:4] do
      let v := if dn then outs[i]! else outs.foldl (fun a w => (a <<< 32) ^^^ w) i
      setWords h (41 + 8 * i) 8 v
  readEngine := do
    let bs := (← JIT.getOutput h 33) != 0
    let dbl := (← JIT.getOutput h 34) != 0
    let op1 ← readT4 h 35
    let win ← if dbl then pure op1 else do pure (op1 ++ (← readT4 h 67))
    pure (bs, { hIn := #[if dbl then 1 else 0], win })
  model := fun b =>
    if b.hIn[0]! == 1 then rdbl b.win else radd (b.win.extract 0 4) (b.win.extract 4 8)
  lat := lat

def ladder (k : Nat) (pt : T4) : Array Block × T4 := Id.run do
  let mut r : T4 := #[0, 1, 1, 0]
  let mut blks : Array Block := #[]
  for ii in [0:256] do
    let i := 255 - ii
    blks := blks.push { hIn := #[1], win := r }
    r := rdbl r
    if k.testBit i then
      blks := blks.push { hIn := #[0], win := r ++ pt }
      r := radd r pt
  return (blks, r)

def smReq (k : Nat) (pt : T4) : Req × Array Block :=
  let (blks, r) := ladder k pt
  ({ inputs := #[k] ++ pt, expect := some r }, blks)

def smReqs : Array (Req × Array Block) := Id.run do
  let b1 := multiple 1 1
  let b5 := multiple 5 0xfeedface
  let mut ks : Array (Nat × T4) :=
    #[(0, b1), (1, b1), (2, b5), (3, b1), (0xff, b5), (1 <<< 255, b1), ((1 <<< 256) - 1, b5), (Lord - 1, b1), (0x10000, b1)]
  let mut x := 314159
  for _ in [0:3] do
    x := lcg x
    ks := ks.push (garbage x 3 256, if x % 2 == 0 then b1 else b5)
  return ks.map fun (k, pt) => smReq k pt

def exactErrors (name : String) (lat : Nat) (counts : Array Nat) (tr : Array Obs) (starts : Array Nat) : Array String := Id.run do
  let mut errs := #[]
  for i in [0:starts.size] do
    let want := starts[i]! + counts[i]! * (lat + 1) + 1
    if want >= tr.size || !(tr[want]!.done && !tr[want - 1]!.done) then
      errs := errs.push s!"{name} request {i}: done not rising at start + {counts[i]! * (lat + 1) + 1}"
  return errs

def main : IO Unit := do
  IO.println "=== Ed25519 point-op and double-and-add scalar-mul FSMs — closed-loop JIT co-sim ==="
  (← IO.getStdout).flush
  let mut ok := true
  let g := multiple 1 1
  ok := (← check "reference: B + 2B = 3B, 2 * 4B = 8B, affine(k B) = mulScalar"
    (affine (radd g (rdbl g)) == affine (multiple 3 1) && affine (rdbl (multiple 4 1)) == affine (multiple 8 1))) && ok
  let hp := (← edPO.Sim.load).handle
  let rs := poReqs
  let rq := rs.map (·.1)
  let ex := rs.map (·.2)
  let counts := ex.map (·.size)
  for (lat, hold, gaps) in [(1, true, #[0]), (3, false, #[2, 0, 5])] do
    let sp : Spec := { name := "ed25519 pointOpHW", minLat := 8 * (lat + 1) + 1, maxLat := 9 * (lat + 1) + 1 }
    let (er, dr) ← recordDrive ((poEDut hp hold lat))
    let (tr, starts, events) ← runEngine er rq gaps sp
    ok := (← driveCase "pointOp" hold (← dr.get) tr starts) && ok
    let errs := engineErrors sp.name lat starts events ex tr.size ++ doneErrors sp tr starts (rq.map (·.expect)) ++
      exactErrors sp.name lat counts tr starts
    IO.println s!"  · pointOp lat={lat} hold={hold}: {rq.size} requests, {tr.size} cycles, {events.size} multiplies"
    for x in errs.toList.take 6 do IO.println s!"  ✗ {x}"
    IO.println s!"  {if errs.isEmpty then "✓" else "✗"} pointOp lat={lat}: done once at the exact latency, (X,Y,Z,T) = pure formula, multiplier starts counted and timed"
    ok := errs.isEmpty && ok
  let sp1 : Spec := { name := "x", minLat := 8 * 2 + 1, maxLat := 9 * 2 + 1 }
  let (tr, starts, events) ← runEngine (poEDut hp true 1) rq #[1] sp1
  let rot := (List.range rq.size).toArray.map fun i => rq[(i + 1) % rq.size]!.expect
  ok := (← check "pointOp: unmodified run passes"
    ((doneErrors sp1 tr starts (rq.map (·.expect))).isEmpty && (engineErrors "x" 1 starts events ex tr.size).isEmpty)) && ok
  ok := (← check "pointOp: results of other requests flagged" (!(doneErrors sp1 tr starts rot).isEmpty)) && ok
  ok := (← check "pointOp: wrong engine latency in the expectation flagged" (!(engineErrors "x" 2 starts events ex tr.size).isEmpty)) && ok
  ok := (← check "pointOp: a missing multiply in the expectation flagged" (!(engineErrors "x" 1 starts events (ex.map (·.pop)) tr.size).isEmpty)) && ok
  ok := (← check "pointOp: exact latency one cycle off flagged" (!(exactErrors "x" 2 counts tr starts).isEmpty)) && ok
  JIT.destroy hp
  let hs := (← edSM.Sim.load).handle
  let ss := smReqs
  let sq := ss.map (·.1)
  let sx := ss.map (·.2)
  let scounts := sx.map (·.size)
  for (lat, hold, gaps) in [(1, true, #[0]), (3, false, #[3])] do
    let sp : Spec := { name := "ed25519 scalarMulHW", minLat := 256 * (lat + 1) + 1, maxLat := 512 * (lat + 1) + 1 }
    let (er, dr) ← recordDrive ((smEDut hs hold lat))
    let (tr, starts, events) ← runEngine er sq gaps sp
    ok := (← driveCase "scalarMul" hold (← dr.get) tr starts) && ok
    let errs := engineErrors sp.name lat starts events sx tr.size ++ doneErrors sp tr starts (sq.map (·.expect)) ++
      exactErrors sp.name lat scounts tr starts
    let mut affErrs : Array String := #[]
    for i in [0:sq.size] do
      let k := sq[i]!.inputs[0]!
      let pt := sq[i]!.inputs.extract 1 5
      let refAff := affine (ofP (Sparkle.IP.Crypto.Ed25519PointExt.mulScalar k (toP pt)))
      match (List.range tr.size).find? fun t => t ≥ starts[i]! && tr[t]!.done with
      | some t => if affine tr[t]!.outs != refAff then affErrs := affErrs.push s!"request {i} (k = {hexN k}): affine result differs from Ed25519PointExt.mulScalar"
      | none => affErrs := affErrs.push s!"request {i}: no done"
    for x in (errs ++ affErrs).toList.take 6 do IO.println s!"  ✗ {x}"
    IO.println s!"  {if errs.isEmpty && affErrs.isEmpty then "✓" else "✗"} scalarMul lat={lat} hold={hold}: {sq.size} scalars, {events.size} point-ops, done once at the data-dependent exact latency, R = ladder model, affine k·P = mulScalar"
    ok := errs.isEmpty && affErrs.isEmpty && ok
  let sp2 : Spec := { name := "x", minLat := 513, maxLat := 1025 }
  let (tr, starts, events) ← runEngine (smEDut hs true 1) sq #[1] sp2
  let sRot := (List.range sq.size).toArray.map fun i => sq[(i + 1) % sq.size]!.expect
  ok := (← check "scalarMul: unmodified run passes"
    ((doneErrors sp2 tr starts (sq.map (·.expect))).isEmpty && (engineErrors "x" 1 starts events sx tr.size).isEmpty)) && ok
  ok := (← check "scalarMul: results of other requests flagged" (!(doneErrors sp2 tr starts sRot).isEmpty)) && ok
  let sxRot := (List.range sx.size).toArray.map fun i => sx[(i + 1) % sx.size]!
  ok := (← check "scalarMul: operand sequences of other requests flagged" (!(engineErrors "x" 1 starts events sxRot tr.size).isEmpty)) && ok
  ok := (← check "scalarMul: exact latency one cycle off flagged" (!(exactErrors "x" 2 scounts tr starts).isEmpty)) && ok
  JIT.destroy hs
  if !ok then
    IO.println "\nFAIL"
    IO.Process.exit 1
  IO.println "\nALL PASS"

/-- Probe: a start pulse while a point op / a scalar multiplication is in flight must be ignored. -/
def probeMain : IO Unit := do
  IO.println "=== Ed25519 point-op and scalar-mul FSMs — start while busy ==="
  (← IO.getStdout).flush
  let mut ok := true
  let hp := (← edPO.Sim.load).handle
  let a := (poReq true (multiple 3 1) (multiple 3 1)).1
  let b := (poReq false (multiple 5 1) (multiple 7 1)).1
  let sp : Spec := { name := "ed25519 pointOpHW", minLat := 1, maxLat := 9 * 4 + 1 }
  ok := (← busyStartEngineCase (poEDut hp true 1) sp a b [1, 2, 5, 10]) && ok
  JIT.destroy hp
  let hs := (← edSM.Sim.load).handle
  let a := (smReq 5 (multiple 1 1)).1
  let b := (smReq 9 (multiple 7 1)).1
  let sp : Spec := { name := "ed25519 scalarMulHW", minLat := 1, maxLat := 512 * 2 + 1 }
  ok := (← busyStartEngineCase (smEDut hs true 1) sp a b [1, 2, 5, 100, 1000]) && ok
  JIT.destroy hs
  if !ok then
    IO.println "\nFAIL"
    IO.Process.exit 1
  IO.println "\nALL PASS"

end Sparkle.Tests.IP.Crypto.Ed25519PointHWJITTest
