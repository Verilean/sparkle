/-
  NOT IN CI only for time: passes (rc 0) but takes ~170 s including the build (Fp2 big-number models), over the
  ~2 min per-exe budget.

  Closed-loop cycle-accurate JIT co-sim of the BLS12-381 G2 point-op FSM (`g2PointOpHW`, Jacobian
  double / add over Fp2, Montgomery domain) and the Montgomery-ladder scalar-mul FSM
  (`g2ScalarMulHW`, bits 254..0) (generic `DoneHWJITHarness` + `BlockEngineJITHarness`), same method
  as `secp256k1-jac-hw-jit-test` / `p256-jac-hw-jit-test`: the Fp2 multiplier under the point-op FSM computes the Montgomery Fp2
  product ((a0 b0 - a1 b1) R^-1, (a0 b1 + a1 b0) R^-1 mod p), the point-op engine under the scalar-mul
  FSM computes the raw (branch-free) a = 0 Jacobian double / add over Fp2 on Montgomery coordinates
  (converted to the plain domain, operated on, converted back), each answering `lat` cycles after its
  start pulse (garbage on the result ports otherwise).

  Ports after `#sim` (an Fp2 coordinate is two 384-bit values = 12 words each, low word first):
  pointOp: inputs start = 0, opDouble = 1, x1_0,x1_1,y1_0,y1_1,z1_0,z1_1,x2_0,..,z2_1 = 2 + 12 i,
  fp2C0 = 146, fp2C1 = 158, fp2Done = 170; outputs x0Out,x1Out,y0Out,y1Out,z0Out,z1Out = 12 i,
  done = 72, fp2Start = 73, fp2A0 = 74, fp2A1 = 86, fp2B0 = 98, fp2B1 = 110.  scalarMul: inputs
  start = 0, k = 1 (256-bit), px0,px1,py0,py1,pz0,pz1 = 9 + 12 i, poResX0,..,poResZ1 = 81 + 12 i,
  poResDone = 153; outputs x0Out..z1Out = 12 i, done = 72, poStart = 73, poOpDouble = 74,
  poX1_0,..,poZ2_1 = 75 + 12 j.

  Point-op FSM (lat 1 / 3; operands latched at start): 7 Fp2-multiplier starts for a double, 16 for
  an add, at start + 1 + k (lat + 1), `done` once at start + n (lat + 1) + 1, the six output
  coordinates at `done` = the raw formula result (equal to the pure `G2.double` / `.add` converted to
  the Montgomery domain for non-degenerate inputs: asserted), stable until the next start.  NOT checked:
  the individual operand pairs.  Scalar-mul FSM: 510 point-op starts (an add then a double for each bit
  254..0) with the expected operands in order (ladder of the module doc, modelled here) at start + 1 +
  k (lat + 1), `done` once at start + 510 (lat + 1) + 1, R0 at `done` = the model's R0, its affine point
  (back in the plain domain) = `G2.mulScalar k P` (checked independently); k = 1, 3,
  2^254 + 1, r - 2, one random k < r (lat 1 only, to keep the run short), base points Q and 3Q (Z-scaled).  NOT checked: k = 0 / k = r - 1 /
  bit 255 (outside the 255-bit scalar range / degenerate ladder operands).
-/
import IP.Crypto.Proof.BLS12_381
import IP.Crypto.G2PointOpHW
import IP.Crypto.G2ScalarMulHW
import Tests.IP.Crypto.BlockEngineJITHarness
import Sparkle.Compiler.Elab

open Sparkle.Core.Domain
open Sparkle.Core.Signal
open Sparkle.Core.JIT
open Sparkle.Tests.IP.Crypto.DoneHW
open Sparkle.Tests.IP.Crypto.BlockEngine
open Sparkle.IP.Crypto.BLS12_381

namespace Sparkle.Tests.IP.Crypto.G2PointHWJITTest

set_option maxRecDepth 100000
set_option maxHeartbeats 40000000

abbrev D := defaultDomain

def g2PO (s o : Signal D Bool)
    (x10 x11 y10 y11 z10 z11 x20 x21 y20 y21 z20 z21 c0 c1 : Signal D (BitVec 384)) (cd : Signal D Bool) :=
  Sparkle.IP.Crypto.G2PointOpHW.g2PointOpHW s o x10 x11 y10 y11 z10 z11 x20 x21 y20 y21 z20 z21 c0 c1 cd
def g2SM (s : Signal D Bool) (k : Signal D (BitVec 256))
    (px0 px1 py0 py1 pz0 pz1 rx0 rx1 ry0 ry1 rz0 rz1 : Signal D (BitVec 384)) (rd : Signal D Bool) :=
  Sparkle.IP.Crypto.G2ScalarMulHW.g2ScalarMulHW s k px0 px1 py0 py1 pz0 pz1 rx0 rx1 ry0 ry1 rz0 rz1 rd

#sim g2PO
#sim g2SM

def p : Nat := Fp.p
def R : Nat := 2 ^ 384
def rInv : Nat :=
  0x14fec701e8fb0ce9ed5e64273c4f538b1797ab1458a88de9343ea97914956dc87fe11274d898fafbf4d38259380b4820
def toM (a : Nat) : Nat := a * R % p
def fromM (a : Nat) : Nat := a * rInv % p

/-- A point: [x0, x1, y0, y1, z0, z1] (Fp2 coordinates, each component a Nat < p). -/
abbrev T6 := Array Nat

def fpMul (a b : Nat) : Nat := a * b % p
def fpAdd (a b : Nat) : Nat := (a + b) % p
def fpSub (a b : Nat) : Nat := (a + p - b % p) % p

abbrev E := Fp2.El
def e (a b : Nat) : E := ⟨a, b⟩

def ofT6 (a : T6) : (E × E × E) := (e a[0]! a[1]!, e a[2]! a[3]!, e a[4]! a[5]!)
def toT6 (x y z : E) : T6 := #[x.c0, x.c1, y.c0, y.c1, z.c0, z.c1]

/-- raw (branch-free) a = 0 Jacobian ops over Fp2, plain domain -/
def rawDbl (a : T6) : T6 :=
  let (x, y, z) := ofT6 a
  let aa := Fp2.sq x
  let b := Fp2.sq y
  let c := Fp2.sq b
  let xb := Fp2.add x b
  let d := Fp2.scaleFp (Fp2.sub (Fp2.sq xb) (Fp2.add aa c)) 2
  let ee := Fp2.scaleFp aa 3
  let f := Fp2.sq ee
  let x3 := Fp2.sub f (Fp2.scaleFp d 2)
  let y3 := Fp2.sub (Fp2.mul ee (Fp2.sub d x3)) (Fp2.scaleFp c 8)
  let z3 := Fp2.scaleFp (Fp2.mul y z) 2
  toT6 x3 y3 z3

def rawAdd (a b : T6) : T6 :=
  let (x1, y1, z1) := ofT6 a
  let (x2, y2, z2) := ofT6 b
  let z1z1 := Fp2.sq z1
  let z2z2 := Fp2.sq z2
  let u1 := Fp2.mul x1 z2z2
  let u2 := Fp2.mul x2 z1z1
  let s1 := Fp2.mul y1 (Fp2.mul z2 z2z2)
  let s2 := Fp2.mul y2 (Fp2.mul z1 z1z1)
  let h := Fp2.sub u2 u1
  let i := Fp2.sq (Fp2.scaleFp h 2)
  let j := Fp2.mul h i
  let rr := Fp2.scaleFp (Fp2.sub s2 s1) 2
  let v := Fp2.mul u1 i
  let x3 := Fp2.sub (Fp2.sub (Fp2.sq rr) j) (Fp2.scaleFp v 2)
  let y3 := Fp2.sub (Fp2.mul rr (Fp2.sub v x3)) (Fp2.scaleFp (Fp2.mul s1 j) 2)
  let z3 := Fp2.mul (Fp2.sub (Fp2.sq (Fp2.add z1 z2)) (Fp2.add z1z1 z2z2)) h
  toT6 x3 y3 z3

def toMont (a : T6) : T6 := a.map toM
def fromMont (a : T6) : T6 := a.map fromM

/-- the same ops on Montgomery coordinates -/
def mDbl (a : T6) : T6 := toMont (rawDbl (fromMont a))
def mAdd (a b : T6) : T6 := toMont (rawAdd (fromMont a) (fromMont b))

def affineOf (a : T6) : E × E :=   -- a is in the plain domain
  let (x, y, z) := ofT6 a
  G2.toAffine ⟨x, y, z, false⟩

/-- Montgomery coordinates of the multiple j Q of the generator, with a Z-scaling lam (Fp) -/
def multiple (j lam : Nat) : T6 :=
  let q := G2.mulScalar j G2.generator
  let l := e lam 0
  let l2 := Fp2.sq l
  let l3 := Fp2.mul l2 l
  toMont (toT6 (Fp2.mul q.x l2) (Fp2.mul q.y l3) (Fp2.mul q.z l))

def readT6 (h : JITHandle) (base : Nat) : IO (Array Nat) := do
  let mut out := #[]
  for i in [0:6] do out := out.push (← getWords h (base + 12 * i) 12)
  pure out

def poDut (h : JITHandle) (hold : Bool) : Dut where
  handle := h
  hold := hold
  set := fun ins st => do
    JIT.setInput h 0 (if st then 1 else 0)
    JIT.setInput h 1 (UInt64.ofNat ins[0]!)
    for i in [0:12] do setWords h (2 + 12 * i) 12 ins[1 + i]!
  junk := fun seed => do
    JIT.setInput h 0 0
    JIT.setInput h 1 (UInt64.ofNat ((seed >>> 13) % 2))
    for i in [0:12] do setWords h (2 + 12 * i) 12 (garbage seed (1 + i) 384)
  read := do
    let outs ← readT6 h 0
    pure { done := (← JIT.getOutput h 72) != 0, outs }

/-- Fp2 Montgomery product -/
def fp2MulM (a0 a1 b0 b1 : Nat) : Nat × Nat :=
  (fpSub (fpMul a0 b0) (fpMul a1 b1) * rInv % p, fpAdd (fpMul a0 b1) (fpMul a1 b0) * rInv % p)

def poEDut (h : JITHandle) (hold : Bool) (lat : Nat) : EDut where
  dut := poDut h hold
  setEngine := fun dn outs => do
    JIT.setInput h 170 (if dn then 1 else 0)
    let g := fun (i : Nat) => outs.foldl (fun a w => (a <<< 32) ^^^ w) i
    setWords h 146 12 (if dn then outs[0]! else g 0)
    setWords h 158 12 (if dn then outs[1]! else g 1)
  readEngine := do
    let bs := (← JIT.getOutput h 73) != 0
    pure (bs, { hIn := #[], win := #[← getWords h 74 12, ← getWords h 86 12, ← getWords h 98 12, ← getWords h 110 12] })
  model := fun b => let (c0, c1) := fp2MulM b.win[0]! b.win[1]! b.win[2]! b.win[3]!; #[c0, c1]
  lat := lat

def poReq (dbl : Bool) (a b : T6) : Req × Array Block :=
  let r := if dbl then mDbl a else mAdd a b
  ({ inputs := #[if dbl then 1 else 0] ++ a ++ b, expect := some r },
   Array.replicate (if dbl then 7 else 16) { hIn := #[], win := #[] })

def poReqs : Array (Req × Array Block) := Id.run do
  let pts : Array T6 := #[multiple 1 1, multiple 3 1, multiple 5 0x1234567, multiple 7 0xdeadbeef, multiple 2 3]
  let mut rs := #[]
  for i in [0:pts.size] do
    rs := rs.push (poReq true pts[i]! pts[i]!)
    rs := rs.push (poReq false pts[i]! pts[(i + 2) % pts.size]!)
  return rs

def smDut (h : JITHandle) (hold : Bool) : Dut where
  handle := h
  hold := hold
  set := fun ins st => do
    JIT.setInput h 0 (if st then 1 else 0)
    setWords h 1 8 ins[0]!
    for i in [0:6] do setWords h (9 + 12 * i) 12 ins[1 + i]!
  junk := fun seed => do
    JIT.setInput h 0 0
    setWords h 1 8 (garbage seed 1 256)
    for i in [0:6] do setWords h (9 + 12 * i) 12 (garbage seed (2 + i) 384)
  read := do
    let outs ← readT6 h 0
    pure { done := (← JIT.getOutput h 72) != 0, outs }

def smEDut (h : JITHandle) (hold : Bool) (lat : Nat) : EDut where
  dut := smDut h hold
  setEngine := fun dn outs => do
    JIT.setInput h 153 (if dn then 1 else 0)
    for i in [0:6] do
      let v := if dn then outs[i]! else outs.foldl (fun a w => (a <<< 32) ^^^ w) i
      setWords h (81 + 12 * i) 12 v
  readEngine := do
    let bs := (← JIT.getOutput h 73) != 0
    let dbl := (← JIT.getOutput h 74) != 0
    let op1 ← readT6 h 75
    let win ← if dbl then pure op1 else do pure (op1 ++ (← readT6 h 147))
    pure (bs, { hIn := #[if dbl then 1 else 0], win })
  model := fun b =>
    if b.hIn[0]! == 1 then mDbl b.win else mAdd (b.win.extract 0 6) (b.win.extract 6 12)
  lat := lat

def ladder (k : Nat) (pt : T6) : Array Block × T6 := Id.run do
  let mut r0 : T6 := Array.replicate 6 0
  let mut r1 := pt
  let mut inf := true
  let mut blks : Array Block := #[]
  for ii in [0:255] do
    let i := 254 - ii
    let bit := k.testBit i
    blks := blks.push { hIn := #[0], win := r0 ++ r1 }
    let sumRaw := mAdd r0 r1
    let sum := if inf then r1 else sumRaw
    if bit then
      r0 := sum
      if inf then inf := false
    else r1 := sum
    let d := if bit then r1 else r0
    blks := blks.push { hIn := #[1], win := d }
    let dbl := mDbl d
    if bit then r1 := dbl else r0 := dbl
  return (blks, r0)

def smReq (k : Nat) (pt : T6) : Req × Array Block :=
  let (blks, r0) := ladder k pt
  ({ inputs := #[k] ++ pt, expect := some r0 }, blks)

def smReqs : Array (Req × Array Block) := Id.run do
  let q1 := multiple 1 1
  let q3 := multiple 3 0xfeedface
  let mut ks : Array (Nat × T6) :=
    #[(1, q1), (3, q3), ((1 <<< 254) + 1, q3), (Sparkle.IP.Crypto.BLS12_381.r - 2, q1)]
  let mut x := 161803
  for _ in [0:1] do
    x := lcg x
    ks := ks.push (garbage x 3 256 % Sparkle.IP.Crypto.BLS12_381.r, if x % 2 == 0 then q1 else q3)
  return ks.map fun (k, pt) => smReq k pt

def exactErrors (name : String) (lat : Nat) (counts : Array Nat) (tr : Array Obs) (starts : Array Nat) : Array String := Id.run do
  let mut errs := #[]
  for i in [0:starts.size] do
    let want := starts[i]! + counts[i]! * (lat + 1) + 1
    if want >= tr.size || !(tr[want]!.done && !tr[want - 1]!.done) then
      errs := errs.push s!"{name} request {i}: done not rising at start + {counts[i]! * (lat + 1) + 1}"
  return errs

def main : IO Unit := do
  IO.println "=== BLS12-381 G2 point-op and ladder scalar-mul FSMs — closed-loop JIT co-sim ==="
  (← IO.getStdout).flush
  let mut ok := true
  -- reference sanity: raw formulas on the Montgomery domain = pure G2 ops
  let a := multiple 3 0x55
  let b := multiple 5 0x77
  let pa : G2.Point := let (x, y, z) := ofT6 (fromMont a); ⟨x, y, z, false⟩
  let pb : G2.Point := let (x, y, z) := ofT6 (fromMont b); ⟨x, y, z, false⟩
  let dd := G2.double pa
  let aa := G2.add pa pb
  ok := (← check "reference: raw Montgomery-domain double / add = G2.double / G2.add, 3Q + 5Q = 8Q"
    (fromMont (mDbl a) == toT6 dd.x dd.y dd.z && fromMont (mAdd a b) == toT6 aa.x aa.y aa.z &&
     affineOf (fromMont (mAdd a b)) == G2.toAffine (G2.mulScalar 8 G2.generator))) && ok
  let hp := (← g2PO.Sim.load).handle
  let rs := poReqs
  let rq := rs.map (·.1)
  let ex := rs.map (·.2)
  let counts := ex.map (·.size)
  for (lat, hold, gaps) in [(1, true, #[0]), (3, false, #[2, 0, 5])] do
    let sp : Spec := { name := "g2PointOpHW", minLat := 7 * (lat + 1) + 1, maxLat := 16 * (lat + 1) + 1 }
    let (er, dr) ← recordDrive ((poEDut hp hold lat))
    let (tr, starts, events) ← runEngine er rq gaps sp
    ok := (← driveCase "pointOp" hold (← dr.get) tr starts) && ok
    let errs := engineErrors sp.name lat starts events ex tr.size ++ doneErrors sp tr starts (rq.map (·.expect)) ++
      exactErrors sp.name lat counts tr starts
    IO.println s!"  · pointOp lat={lat} hold={hold}: {rq.size} requests, {tr.size} cycles, {events.size} Fp2 multiplies"
    for x in errs.toList.take 6 do IO.println s!"  ✗ {x}"
    IO.println s!"  {if errs.isEmpty then "✓" else "✗"} pointOp lat={lat}: done once at the exact latency, six coordinates = raw formula, Fp2-multiplier starts counted and timed"
    ok := errs.isEmpty && ok
  let sp1 : Spec := { name := "x", minLat := 7 * 2 + 1, maxLat := 16 * 2 + 1 }
  let (tr, starts, events) ← runEngine (poEDut hp true 1) rq #[1] sp1
  let rot := (List.range rq.size).toArray.map fun i => rq[(i + 1) % rq.size]!.expect
  ok := (← check "pointOp: unmodified run passes"
    ((doneErrors sp1 tr starts (rq.map (·.expect))).isEmpty && (engineErrors "x" 1 starts events ex tr.size).isEmpty)) && ok
  ok := (← check "pointOp: results of other requests flagged" (!(doneErrors sp1 tr starts rot).isEmpty)) && ok
  ok := (← check "pointOp: wrong engine latency in the expectation flagged" (!(engineErrors "x" 2 starts events ex tr.size).isEmpty)) && ok
  ok := (← check "pointOp: a missing multiply in the expectation flagged" (!(engineErrors "x" 1 starts events (ex.map (·.pop)) tr.size).isEmpty)) && ok
  ok := (← check "pointOp: exact latency one cycle off flagged" (!(exactErrors "x" 2 counts tr starts).isEmpty)) && ok
  JIT.destroy hp
  let hs := (← g2SM.Sim.load).handle
  let ss := smReqs
  let sq := ss.map (·.1)
  let sx := ss.map (·.2)
  let scounts := sx.map (·.size)
  for (lat, hold, gaps) in [(1, true, #[0]), (3, false, #[2])] do
    let sp : Spec := { name := "g2ScalarMulHW", minLat := 510 * (lat + 1) + 1, maxLat := 510 * (lat + 1) + 1, fixedLatency := true }
    let (er, dr) ← recordDrive ((smEDut hs hold lat))
    let (tr, starts, events) ← runEngine er sq gaps sp
    ok := (← driveCase "scalarMul" hold (← dr.get) tr starts) && ok
    let errs := engineErrors sp.name lat starts events sx tr.size ++ doneErrors sp tr starts (sq.map (·.expect)) ++
      exactErrors sp.name lat scounts tr starts
    let mut affErrs : Array String := #[]
    for i in [0:sq.size] do
      let k := sq[i]!.inputs[0]!
      let (x, y, z) := ofT6 (fromMont (sq[i]!.inputs.extract 1 7))
      let refAff := G2.toAffine (G2.mulScalar k ⟨x, y, z, false⟩)
      match (List.range tr.size).find? fun t => t ≥ starts[i]! && tr[t]!.done with
      | some t => if affineOf (fromMont tr[t]!.outs) != refAff then affErrs := affErrs.push s!"request {i} (k = {hexN k}): affine result differs from G2.mulScalar"
      | none => affErrs := affErrs.push s!"request {i}: no done"
    for x in (errs ++ affErrs).toList.take 6 do IO.println s!"  ✗ {x}"
    IO.println s!"  {if errs.isEmpty && affErrs.isEmpty then "✓" else "✗"} scalarMul lat={lat} hold={hold}: {sq.size} scalars, {events.size} point-ops, done once, R0 = ladder model, affine k·P = G2.mulScalar"
    ok := errs.isEmpty && affErrs.isEmpty && ok
  let sp2 : Spec := { name := "x", minLat := 1021, maxLat := 1021, fixedLatency := true }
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
  IO.println "=== G2 point-op and scalar-mul FSMs — start while busy ==="
  (← IO.getStdout).flush
  let mut ok := true
  let hp := (← g2PO.Sim.load).handle
  let a := (poReq true (multiple 3 1) (multiple 3 1)).1
  let b := (poReq false (multiple 5 1) (multiple 7 1)).1
  let sp : Spec := { name := "g2PointOpHW", minLat := 1, maxLat := 16 * 4 + 1 }
  ok := (← busyStartEngineCase (poEDut hp true 1) sp a b [1, 2, 5, 10]) && ok
  JIT.destroy hp
  let hs := (← g2SM.Sim.load).handle
  let a := (smReq 5 (multiple 1 1)).1
  let b := (smReq 9 (multiple 3 1)).1
  let sp : Spec := { name := "g2ScalarMulHW", minLat := 1, maxLat := 510 * 2 + 1 }
  ok := (← busyStartEngineCase (smEDut hs true 1) sp a b [1, 2, 5, 100, 1000]) && ok
  JIT.destroy hs
  if !ok then
    IO.println "\nFAIL"
    IO.Process.exit 1
  IO.println "\nALL PASS"

end Sparkle.Tests.IP.Crypto.G2PointHWJITTest
