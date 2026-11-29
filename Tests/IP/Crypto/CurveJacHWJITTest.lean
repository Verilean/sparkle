/-
  Closed-loop cycle-accurate JIT co-sim of the Jacobian point-op FSM (`pointOpHW`) and the
  Montgomery-ladder scalar-mul FSM (`scalarMulHW`) of secp256k1 and P-256 (generic
  `DoneHWJITHarness` + `BlockEngineJITHarness`).  The engines below each controller are
  played by the testbench: the point-op FSM's field multiplier computes a*b mod p, and the
  scalar-mul FSM's point-op engine computes the raw Jacobian double / generic add of the curve
  (the formulas of the pure `PointJac` modules without their infinity / equal-operand branches,
  which is what the point-op FSM implements); each answers `lat` cycles after its start pulse
  (garbage on the result ports otherwise).

  Ports after `#sim` (256-bit values = 8 consecutive 32-bit words, low word first):
  pointOp: inputs start = 0, opDouble = 1, x1,y1,z1 = 2,10,18, x2,y2,z2 = 26,34,42, mulResult = 50,
  mulDone = 58; outputs xOut,yOut,zOut = 0,8,16, done = 24, mulStart = 25, mulA = 26, mulB = 34.
  scalarMul: inputs start = 0, k = 1, px,py,pz = 9,17,25, poResX,Y,Z = 33,41,49, poResDone = 57;
  outputs xOut,yOut,zOut = 0,8,16, done = 24, poStart = 25, poOpDouble = 26, poX1,Y1,Z1 =
  27,35,43, poX2,Y2,Z2 = 51,59,67.

  Point-op FSM, per request (lat 1 / 3, operands latched at start: garbage afterwards): exactly 7
  (secp256k1) / 8 (P-256) multiplier starts for a double and 16 for an add, at start + 1 + k (lat + 1),
  `done` exactly once at start + n (lat + 1) + 1, (X, Y, Z) at `done` = the raw formula result (equal
  to `PointJac.double` / `.add` for non-degenerate inputs: asserted), stable until the next start.
  Requests: doubles and adds of multiples of G, Z = 1 and Z-scaled representations, back to back and
  with gaps.  NOT checked: the individual operand pairs (only the count, timing and the final
  coordinates), degenerate inputs (infinity, P = Q: the generic add is invalid there by design).

  Scalar-mul FSM, per request: 512 point-op starts (an add then a double per bit, bits 255..0) with the
  expected operands in order (the ladder of the module doc, modelled in the test) at start + 1 +
  k (lat + 1), `done` once at start + 512 (lat + 1) + 1, R0 at `done` = the model's R0 and its affine
  point = `PointJac.mulScalar k P` (checked independently of the model); k = 1, 2, 3, 5, 0xff, 2^255,
  2^255 + 1, n - 2, leading-zero scalars, seeded random k < n, base points G and 7G (Z-scaled), lat 1 / 3.
  NOT checked: k = 0 (the module returns the (0, 0, 0) sentinel; asserted equal to the model only),
  k = n - 1 (equal ladder operands: the generic add is invalid, documented), start while busy
  (`curve-jac-busy-start-probe`: the pulse is not ignored).
-/
import IP.Crypto.Proof.Secp256k1Field
import IP.Crypto.Proof.Secp256k1PointJac
import IP.Crypto.Proof.P256Field
import IP.Crypto.Proof.P256PointJac
import IP.Crypto.Secp256k1PointOpHW
import IP.Crypto.Secp256k1ScalarMulHW
import IP.Crypto.P256PointOpHW
import IP.Crypto.P256ScalarMulHW
import Tests.IP.Crypto.BlockEngineJITHarness
import Sparkle.Compiler.Elab

open Sparkle.Core.Domain
open Sparkle.Core.Signal
open Sparkle.Core.JIT
open Sparkle.Tests.IP.Crypto.DoneHW
open Sparkle.Tests.IP.Crypto.BlockEngine

namespace Sparkle.Tests.IP.Crypto.CurveJacHWJITTest

set_option maxRecDepth 100000
set_option maxHeartbeats 40000000

abbrev D := defaultDomain

def secpPO (s o : Signal D Bool) (x1 y1 z1 x2 y2 z2 mr : Signal D (BitVec 256)) (md : Signal D Bool) :=
  Sparkle.IP.Crypto.Secp256k1PointOpHW.pointOpHW s o x1 y1 z1 x2 y2 z2 mr md
def secpSM (s : Signal D Bool) (k px py pz rx ry rz : Signal D (BitVec 256)) (rd : Signal D Bool) :=
  Sparkle.IP.Crypto.Secp256k1ScalarMulHW.scalarMulHW s k px py pz rx ry rz rd
def p256PO (s o : Signal D Bool) (x1 y1 z1 x2 y2 z2 mr : Signal D (BitVec 256)) (md : Signal D Bool) :=
  Sparkle.IP.Crypto.P256PointOpHW.pointOpHW s o x1 y1 z1 x2 y2 z2 mr md
def p256SM (s : Signal D Bool) (k px py pz rx ry rz : Signal D (BitVec 256)) (rd : Signal D Bool) :=
  Sparkle.IP.Crypto.P256ScalarMulHW.scalarMulHW s k px py pz rx ry rz rd

#sim secpPO
#sim secpSM
#sim p256PO
#sim p256SM

abbrev T3 := Nat × Nat × Nat

structure Curve where
  name : String
  p : Nat
  n : Nat
  nDbl : Nat
  rawDouble : T3 → T3
  rawAdd : T3 → T3 → T3
  /-- affine k * (x, y, z) by the pure double-and-add reference -/
  refMul : Nat → T3 → Nat × Nat
  /-- generic pure add / double (for the equality assertions) -/
  pureDouble : T3 → T3
  pureAdd : T3 → T3 → T3
  toAff : T3 → Nat × Nat
  gen : T3
  loadPO : IO JITHandle
  loadSM : IO JITHandle

section Formulas
variable (p : Nat)

def fMul (a b : Nat) : Nat := a * b % p
def fAdd (a b : Nat) : Nat := (a + b) % p
def fSub (a b : Nat) : Nat := (a + p - b % p) % p

/-- raw add-2007-bl (both curves) -/
def rawAddG (a b : T3) : T3 :=
  let (x1, y1, z1) := a
  let (x2, y2, z2) := b
  let z1z1 := fMul p z1 z1
  let z2z2 := fMul p z2 z2
  let u1 := fMul p x1 z2z2
  let u2 := fMul p x2 z1z1
  let s1 := fMul p y1 (fMul p z2 z2z2)
  let s2 := fMul p y2 (fMul p z1 z1z1)
  let h := fSub p u2 u1
  let i := fMul p (fMul p 2 h) (fMul p 2 h)
  let j := fMul p h i
  let rr := fMul p 2 (fSub p s2 s1)
  let v := fMul p u1 i
  let x3 := fSub p (fSub p (fMul p rr rr) j) (fMul p 2 v)
  let y3 := fSub p (fMul p rr (fSub p v x3)) (fMul p 2 (fMul p s1 j))
  let sz := fAdd p z1 z2
  let z3 := fMul p (fSub p (fMul p sz sz) (fAdd p z1z1 z2z2)) h
  (x3, y3, z3)

/-- raw dbl-2009-l (a = 0) -/
def rawDblSecp (a : T3) : T3 :=
  let (x, y, z) := a
  let aa := fMul p x x
  let b := fMul p y y
  let c := fMul p b b
  let xb := fAdd p x b
  let d := fMul p 2 (fSub p (fMul p xb xb) (fAdd p aa c))
  let e := fMul p 3 aa
  let f := fMul p e e
  let x3 := fSub p f (fMul p 2 d)
  let y3 := fSub p (fMul p e (fSub p d x3)) (fMul p 8 c)
  let z3 := fMul p 2 (fMul p y z)
  (x3, y3, z3)

/-- raw dbl-2001-b (a = -3) -/
def rawDblP256 (a : T3) : T3 :=
  let (x, y, z) := a
  let delta := fMul p z z
  let gamma := fMul p y y
  let beta := fMul p x gamma
  let alpha := fMul p 3 (fMul p (fSub p x delta) (fAdd p x delta))
  let x3 := fSub p (fMul p alpha alpha) (fMul p 8 beta)
  let yz := fAdd p y z
  let z3 := fSub p (fSub p (fMul p yz yz) gamma) delta
  let y3 := fSub p (fMul p alpha (fSub p (fMul p 4 beta) x3)) (fMul p 8 (fMul p gamma gamma))
  (x3, y3, z3)
end Formulas

def secpCurve : Curve :=
  let p := Sparkle.IP.Crypto.Secp256k1Field.p
  let J := Sparkle.IP.Crypto.Secp256k1PointJac.Point
  { name := "secp256k1", p, n := Sparkle.IP.Crypto.Secp256k1PointJac.curveOrderN, nDbl := 7,
    rawDouble := rawDblSecp p, rawAdd := rawAddG p,
    refMul := fun k (x, y, z) =>
      Sparkle.IP.Crypto.Secp256k1PointJac.toAffine (Sparkle.IP.Crypto.Secp256k1PointJac.mulScalar k ⟨x, y, z, false⟩),
    pureDouble := fun (x, y, z) => let r := Sparkle.IP.Crypto.Secp256k1PointJac.double ⟨x, y, z, false⟩; (r.x, r.y, r.z),
    pureAdd := fun (x1, y1, z1) (x2, y2, z2) =>
      let r := Sparkle.IP.Crypto.Secp256k1PointJac.add ⟨x1, y1, z1, false⟩ ⟨x2, y2, z2, false⟩; (r.x, r.y, r.z),
    toAff := fun (x, y, z) => Sparkle.IP.Crypto.Secp256k1PointJac.toAffine ⟨x, y, z, false⟩,
    gen := (Sparkle.IP.Crypto.Secp256k1PointJac.baseX, Sparkle.IP.Crypto.Secp256k1PointJac.baseY, 1),
    loadPO := do pure (← secpPO.Sim.load).handle, loadSM := do pure (← secpSM.Sim.load).handle }

def p256Curve : Curve :=
  let p := Sparkle.IP.Crypto.P256Field.p
  { name := "P-256", p, n := Sparkle.IP.Crypto.P256PointJac.curveOrderN, nDbl := 8,
    rawDouble := rawDblP256 p, rawAdd := rawAddG p,
    refMul := fun k (x, y, z) =>
      Sparkle.IP.Crypto.P256PointJac.toAffine (Sparkle.IP.Crypto.P256PointJac.mulScalar k ⟨x, y, z, false⟩),
    pureDouble := fun (x, y, z) => let r := Sparkle.IP.Crypto.P256PointJac.double ⟨x, y, z, false⟩; (r.x, r.y, r.z),
    pureAdd := fun (x1, y1, z1) (x2, y2, z2) =>
      let r := Sparkle.IP.Crypto.P256PointJac.add ⟨x1, y1, z1, false⟩ ⟨x2, y2, z2, false⟩; (r.x, r.y, r.z),
    toAff := fun (x, y, z) => Sparkle.IP.Crypto.P256PointJac.toAffine ⟨x, y, z, false⟩,
    gen := (Sparkle.IP.Crypto.P256PointJac.baseX, Sparkle.IP.Crypto.P256PointJac.baseY, 1),
    loadPO := do pure (← p256PO.Sim.load).handle, loadSM := do pure (← p256SM.Sim.load).handle }

/-- a Jacobian representation of the same point with Z = lam (X lam^2, Y lam^3, Z lam) -/
def scale (c : Curve) (pt : T3) (lam : Nat) : T3 :=
  let (x, y, z) := pt
  (fMul c.p x (fMul c.p lam lam), fMul c.p y (fMul c.p lam (fMul c.p lam lam)), fMul c.p z lam)

def multiple (c : Curve) (j : Nat) (lam : Nat) : T3 :=
  let (x, y) := c.refMul j c.gen
  scale c (x, y, 1) lam

/-! ## Point-op FSM -/

def readT3 (h : JITHandle) (base : Nat) : IO (Array Nat) := do
  pure #[← getWords h base 8, ← getWords h (base + 8) 8, ← getWords h (base + 16) 8]

def poDut (h : JITHandle) (hold : Bool) : Dut where
  handle := h
  hold := hold
  set := fun ins st => do
    JIT.setInput h 0 (if st then 1 else 0)
    JIT.setInput h 1 (UInt64.ofNat ins[0]!)
    for i in [0:6] do setWords h (2 + 8 * i) 8 ins[1 + i]!
  junk := fun seed => do
    JIT.setInput h 0 0
    JIT.setInput h 1 (UInt64.ofNat ((seed >>> 13) % 2))
    for i in [0:6] do setWords h (2 + 8 * i) 8 (garbage seed (1 + i) 256)
  read := do
    let outs ← readT3 h 0
    pure { done := (← JIT.getOutput h 24) != 0, outs }

def poEDut (c : Curve) (h : JITHandle) (hold : Bool) (lat : Nat) : EDut where
  dut := poDut h hold
  setEngine := fun dn outs => do
    JIT.setInput h 58 (if dn then 1 else 0)
    let v := if dn then outs[0]! else outs.foldl (fun a w => (a <<< 32) ^^^ w) 0
    setWords h 50 8 v
  readEngine := do
    let bs := (← JIT.getOutput h 25) != 0
    pure (bs, { hIn := #[], win := #[← getWords h 26 8, ← getWords h 34 8] })
  model := fun b => #[b.win[0]! * b.win[1]! % c.p]
  lat := lat

def poReq (c : Curve) (dbl : Bool) (a b : T3) : Req × Array Block :=
  let (x1, y1, z1) := a
  let (x2, y2, z2) := b
  let (rx, ry, rz) := if dbl then c.rawDouble a else c.rawAdd a b
  ({ inputs := #[if dbl then 1 else 0, x1, y1, z1, x2, y2, z2], expect := some #[rx, ry, rz] },
   Array.replicate (if dbl then c.nDbl else 16) { hIn := #[], win := #[] })

def poReqs (c : Curve) : Array (Req × Array Block) := Id.run do
  let pts : Array T3 := #[multiple c 1 1, multiple c 3 1, multiple c 5 0x1234567, multiple c 7 0xdeadbeef, multiple c 11 3,
    multiple c 12345 0xabcdef, multiple c 1 5]
  let mut rs := #[]
  for i in [0:pts.size] do
    rs := rs.push (poReq c true pts[i]! pts[i]!)
    rs := rs.push (poReq c false pts[i]! pts[(i + 2) % pts.size]!)
  return rs

def poSpecs (c : Curve) (lat : Nat) : Spec :=
  { name := s!"{c.name} pointOpHW", minLat := c.nDbl * (lat + 1) + 1, maxLat := 16 * (lat + 1) + 1 }

/-- exact done latency per request -/
def poExact (c : Curve) (lat : Nat) (reqs : Array (Req × Array Block)) (tr : Array Obs) (starts : Array Nat) : Array String := Id.run do
  let mut errs := #[]
  for i in [0:reqs.size] do
    let want := starts[i]! + reqs[i]!.2.size * (lat + 1) + 1
    if !(tr[want]!.done && (want == 0 || !tr[want - 1]!.done)) then
      errs := errs.push s!"{c.name} pointOp request {i}: done not rising at start + {reqs[i]!.2.size * (lat + 1) + 1}"
  return errs

/-! ## Scalar-mul FSM -/

def smDut (h : JITHandle) (hold : Bool) : Dut where
  handle := h
  hold := hold
  set := fun ins st => do
    JIT.setInput h 0 (if st then 1 else 0)
    for i in [0:4] do setWords h (1 + 8 * i) 8 ins[i]!
  junk := fun seed => do
    JIT.setInput h 0 0
    for i in [0:4] do setWords h (1 + 8 * i) 8 (garbage seed (1 + i) 256)
  read := do
    let outs ← readT3 h 0
    pure { done := (← JIT.getOutput h 24) != 0, outs }

def smEDut (c : Curve) (h : JITHandle) (hold : Bool) (lat : Nat) : EDut where
  dut := smDut h hold
  setEngine := fun dn outs => do
    JIT.setInput h 57 (if dn then 1 else 0)
    for i in [0:3] do
      let v := if dn then outs[i]! else outs.foldl (fun a w => (a <<< 32) ^^^ w) i
      setWords h (33 + 8 * i) 8 v
  readEngine := do
    let bs := (← JIT.getOutput h 25) != 0
    let dbl := (← JIT.getOutput h 26) != 0
    let op1 ← readT3 h 27
    let win ← if dbl then pure op1 else do
      let op2 := #[← getWords h 51 8, ← getWords h 59 8, ← getWords h 67 8]
      pure (op1 ++ op2)
    pure (bs, { hIn := #[if dbl then 1 else 0], win })
  model := fun b =>
    let a : T3 := (b.win[0]!, b.win[1]!, b.win[2]!)
    if b.hIn[0]! == 1 then let (x, y, z) := c.rawDouble a; #[x, y, z]
    else let (x, y, z) := c.rawAdd a (b.win[3]!, b.win[4]!, b.win[5]!); #[x, y, z]
  lat := lat

/-- The ladder of the module doc, modelled with the raw ops: returns the 512 expected engine
    blocks and the final R0. -/
def ladder (c : Curve) (k : Nat) (pt : T3) : Array Block × T3 := Id.run do
  let mut r0 : T3 := (0, 0, 0)
  let mut r1 := pt
  let mut inf := true
  let mut blks : Array Block := #[]
  for ii in [0:256] do
    let i := 255 - ii
    let bit := k.testBit i
    -- add
    blks := blks.push { hIn := #[0], win := #[r0.1, r0.2.1, r0.2.2, r1.1, r1.2.1, r1.2.2] }
    let sumRaw := c.rawAdd r0 r1
    let sum := if inf then r1 else sumRaw
    if bit then
      r0 := sum
      if inf then inf := false
    else r1 := sum
    -- double
    let d := if bit then r1 else r0
    blks := blks.push { hIn := #[1], win := #[d.1, d.2.1, d.2.2] }
    let dbl := c.rawDouble d
    if bit then r1 := dbl else r0 := dbl
  return (blks, r0)

def smReq (c : Curve) (k : Nat) (pt : T3) : Req × Array Block :=
  let (blks, r0) := ladder c k pt
  ({ inputs := #[k, pt.1, pt.2.1, pt.2.2], expect := some #[r0.1, r0.2.1, r0.2.2] }, blks)

def smReqs (c : Curve) : Array (Req × Array Block) := Id.run do
  let p1 := multiple c 1 1
  let p7 := multiple c 7 0xfeedface
  let n := c.n
  let mut ks : Array (Nat × T3) :=
    #[(1, p1), (2, p1), (3, p7), (5, p1), (0xff, p7), (1 <<< 255, p1), ((1 <<< 255) + 1, p7), (n - 2, p1), (0x10000, p1),
      (0, p1)]
  let mut x := 271828
  for _ in [0:3] do
    x := lcg x
    ks := ks.push (garbage x 3 256 % n, if x % 2 == 0 then p1 else p7)
  return ks.map fun (k, pt) => smReq c k pt

def smExact (c : Curve) (lat : Nat) (tr : Array Obs) (starts : Array Nat) : Array String := Id.run do
  let mut errs := #[]
  for i in [0:starts.size] do
    let want := starts[i]! + 512 * (lat + 1) + 1
    if !(tr[want]!.done && !tr[want - 1]!.done) then
      errs := errs.push s!"{c.name} scalarMul request {i}: done not rising at start + {512 * (lat + 1) + 1}"
  return errs

def runCurve (c : Curve) : IO Bool := do
  let mut ok := true
  -- reference sanity: raw formulas = pure Jac ops on non-degenerate inputs
  let a := multiple c 3 0x55
  let b := multiple c 5 0x77
  let sane := c.toAff (c.rawDouble a) == c.toAff (c.pureDouble a) && c.rawDouble a == c.pureDouble a &&
    c.rawAdd a b == c.pureAdd a b && c.toAff (c.rawAdd a b) == c.refMul 8 c.gen
  ok := (← check s!"{c.name}: raw double / add = PointJac double / add, 3G + 5G = 8G" sane) && ok
  -- point-op FSM
  let hp ← c.loadPO
  let rs := poReqs c
  let rq := rs.map (·.1)
  let ex := rs.map (·.2)
  for (lat, hold, gaps) in [(1, true, #[0]), (3, false, #[2, 0, 5])] do
    let e := poEDut c hp hold lat
    let sp := poSpecs c lat
    let (er, dr) ← recordDrive (e)
    let (tr, starts, events) ← runEngine er rq gaps sp
    ok := (← driveCase "pointOp" hold (← dr.get) tr starts) && ok
    let errs := engineErrors sp.name lat starts events ex tr.size ++ doneErrors sp tr starts (rq.map (·.expect)) ++
      poExact c lat rs tr starts
    IO.println s!"  · {c.name} pointOp lat={lat} hold={hold}: {rq.size} requests, {tr.size} cycles, {events.size} multiplies"
    for x in errs.toList.take 6 do IO.println s!"  ✗ {x}"
    IO.println s!"  {if errs.isEmpty then "✓" else "✗"} {c.name} pointOp lat={lat}: done once at the exact latency, (X,Y,Z) = raw formula, multiplier starts counted and timed"
    ok := errs.isEmpty && ok
  -- negative controls
  let sp := poSpecs c 1
  let (tr, starts, events) ← runEngine (poEDut c hp true 1) rq #[1] sp
  let rot := (List.range rq.size).toArray.map fun i => rq[(i + 1) % rq.size]!.expect
  ok := (← check s!"{c.name} pointOp: unmodified run passes"
    ((doneErrors sp tr starts (rq.map (·.expect))).isEmpty && (engineErrors "x" 1 starts events ex tr.size).isEmpty)) && ok
  ok := (← check s!"{c.name} pointOp: results of other requests flagged" (!(doneErrors sp tr starts rot).isEmpty)) && ok
  ok := (← check s!"{c.name} pointOp: wrong engine latency in the expectation flagged" (!(engineErrors "x" 2 starts events ex tr.size).isEmpty)) && ok
  ok := (← check s!"{c.name} pointOp: a missing multiply in the expectation flagged" (!(engineErrors "x" 1 starts events (ex.map (·.pop)) tr.size).isEmpty)) && ok
  ok := (← check s!"{c.name} pointOp: exact latency one cycle off flagged" (!(poExact c 2 rs tr starts).isEmpty)) && ok
  JIT.destroy hp
  -- scalar-mul FSM
  let hs ← c.loadSM
  let ss := smReqs c
  let sq := ss.map (·.1)
  let sx := ss.map (·.2)
  for (lat, hold, gaps) in [(1, true, #[0]), (3, false, #[3])] do
    let e := smEDut c hs hold lat
    let sp : Spec := { name := s!"{c.name} scalarMulHW", minLat := 512 * (lat + 1) + 1, maxLat := 512 * (lat + 1) + 1, fixedLatency := true }
    let (er, dr) ← recordDrive (e)
    let (tr, starts, events) ← runEngine er sq gaps sp
    ok := (← driveCase "scalarMul" hold (← dr.get) tr starts) && ok
    let errs := engineErrors sp.name lat starts events sx tr.size ++ doneErrors sp tr starts (sq.map (·.expect)) ++
      smExact c lat tr starts
    -- affine result vs the pure double-and-add reference (independent of the ladder model)
    let mut affErrs : Array String := #[]
    for i in [0:sq.size] do
      let k := sq[i]!.inputs[0]!
      if k != 0 then
        let pt : T3 := (sq[i]!.inputs[1]!, sq[i]!.inputs[2]!, sq[i]!.inputs[3]!)
        let refAff := c.refMul k pt
        let dn := (List.range tr.size).find? fun t => t ≥ starts[i]! && tr[t]!.done
        match dn with
        | some t =>
          let o := tr[t]!.outs
          if c.toAff (o[0]!, o[1]!, o[2]!) != refAff then
            affErrs := affErrs.push s!"{c.name} scalarMul request {i} (k = {hexN k}): affine result differs from PointJac.mulScalar"
        | none => affErrs := affErrs.push s!"{c.name} scalarMul request {i}: no done"
    for x in (errs ++ affErrs).toList.take 6 do IO.println s!"  ✗ {x}"
    IO.println s!"  {if errs.isEmpty && affErrs.isEmpty then "✓" else "✗"} {c.name} scalarMul lat={lat} hold={hold}: {sq.size} scalars, {events.size} point-ops, done once, R0 = ladder model, affine k·P = PointJac.mulScalar"
    ok := errs.isEmpty && affErrs.isEmpty && ok
  let e1 := smEDut c hs true 1
  let sp1 : Spec := { name := "x", minLat := 1025, maxLat := 1025, fixedLatency := true }
  let (tr, starts, events) ← runEngine e1 sq #[1] sp1
  let sRot := (List.range sq.size).toArray.map fun i => sq[(i + 1) % sq.size]!.expect
  ok := (← check s!"{c.name} scalarMul: unmodified run passes"
    ((doneErrors sp1 tr starts (sq.map (·.expect))).isEmpty && (engineErrors "x" 1 starts events sx tr.size).isEmpty)) && ok
  ok := (← check s!"{c.name} scalarMul: results of other requests flagged" (!(doneErrors sp1 tr starts sRot).isEmpty)) && ok
  let sxRot := (List.range sx.size).toArray.map fun i => sx[(i + 1) % sx.size]!
  ok := (← check s!"{c.name} scalarMul: operand sequences of other requests flagged" (!(engineErrors "x" 1 starts events sxRot tr.size).isEmpty)) && ok
  ok := (← check s!"{c.name} scalarMul: exact latency one cycle off flagged" (!(smExact c 2 tr starts).isEmpty)) && ok
  JIT.destroy hs
  return ok

def mainFor (c : Curve) : IO Unit := do
  IO.println s!"=== {c.name} Jacobian point-op and ladder scalar-mul FSMs — closed-loop JIT co-sim ==="
  (← IO.getStdout).flush
  let ok ← runCurve c
  if !ok then
    IO.println "\nFAIL"
    IO.Process.exit 1
  IO.println "\nALL PASS"

def mainSecp : IO Unit := mainFor secpCurve
def mainP256 : IO Unit := mainFor p256Curve

/-- Probe: a start pulse while a point op / a scalar multiplication is in flight must be ignored. -/
def probeMain : IO Unit := do
  IO.println "=== Jacobian point-op and ladder scalar-mul FSMs — start while busy ==="
  (← IO.getStdout).flush
  let mut ok := true
  for c in [secpCurve, p256Curve] do
    let hp ← c.loadPO
    let a := (poReq c true (multiple c 3 1) (multiple c 3 1)).1
    let b := (poReq c false (multiple c 5 1) (multiple c 7 1)).1
    let sp : Spec := { name := s!"{c.name} pointOpHW", minLat := 1, maxLat := 16 * 4 + 1 }
    ok := (← busyStartEngineCase (poEDut c hp true 1) sp a b [1, 2, 5, 10]) && ok
    JIT.destroy hp
    let hs ← c.loadSM
    let a := (smReq c 5 (multiple c 1 1)).1
    let b := (smReq c 9 (multiple c 7 1)).1
    let sp : Spec := { name := s!"{c.name} scalarMulHW", minLat := 1, maxLat := 512 * 2 + 1 }
    ok := (← busyStartEngineCase (smEDut c hs true 1) sp a b [1, 2, 5, 100, 1000]) && ok
    JIT.destroy hs
  if !ok then
    IO.println "\nFAIL"
    IO.Process.exit 1
  IO.println "\nALL PASS"

end Sparkle.Tests.IP.Crypto.CurveJacHWJITTest
