/-
  IP.PQC.Proof.ClientContract — the port contract a unit sees for ONE request, from the unit's side
  (notes/pqc/shared-sponge.md, section 15.5). It is the common contract of the two environments: a dedicated sponge
  wired to the unit (`svc_clientOK`), and the unit's slice of the shared arbiter (IP/PQC/Proof/ArbClientOK.lean).

  `ClientOK P F ds len w d`: over the cycles `w .. d` (the request's window; `d` is the first `done` from `w`)
  * `func`   : the bytes received are `F ds len ins` of the pairs accepted (when those are well formed);  [= Svc.func]
  * `ordered`: an output byte comes only after the pair flagged last was accepted (earlier in the window);   [NEW]
  * `doneByte`: `done` comes with an output byte (the last one);                                          [NEW]
  * `afterLast`: nothing is accepted after the pair flagged last.                                         [NEW]
  `Svc.OK` (IP/PQC/Proof/SpArbiter.lean) does not contain the three clauses marked NEW: it lets a sponge answer
  before it has the whole input, and lets `done` come on a cycle without a byte. A unit that reacts to each output
  byte as it arrives (the digest shifts it into R or d, and rotates R while it absorbs) can then end in a different
  state for the same `F`. They are the clauses of `SvcOrdered` below, stated once and used for both environments.
-/
import IP.PQC.Proof.SpArbiter

namespace Sparkle.IP.PQC.Proof.ClientContract

open Sparkle.IP.PQC.Proof.SpArbiter (acc Svc)

/-- The port signals of one client, as cycle streams: its request side and the responses it sees. -/
structure Port where
  inV : Nat → Bool
  inB : Nat → BitVec 8
  inL : Nat → Bool
  rdy : Nat → Bool
  ov : Nat → Bool
  ob : Nat → BitVec 8
  dn : Nat → Bool

/-- The pairs accepted (`inV && rdy`) over the cycles `a .. a+n-1`. -/
def Port.ins (P : Port) (a n : Nat) : List (BitVec 8 × Bool) :=
  acc (fun t => P.inV t && P.rdy t) (fun t => (P.inB t, P.inL t)) a n

/-- The bytes received over the cycles `a .. a+n-1`. -/
def Port.outs (P : Port) (a n : Nat) : List (BitVec 8) := acc P.ov P.ob a n

/-- The pair flagged last is accepted at cycle `v`. -/
def Port.accLast (P : Port) (v : Nat) : Bool := P.inV v && P.rdy v && P.inL v

/-- The client-side contract of one request window `w .. d` (see the header). -/
structure ClientOK (P : Port) (F : BitVec 8 → BitVec 16 → List (BitVec 8 × Bool) → List (BitVec 8))
    (ds : BitVec 8) (len : BitVec 16) (w d : Nat) : Prop where
  le : w ≤ d
  done : P.dn d = true
  first : ∀ t, w ≤ t → t < d → P.dn t = false
  func : Svc.WF (P.ins w (d + 1 - w)) → P.outs w (d + 1 - w) = F ds len (P.ins w (d + 1 - w))
  ordered : ∀ u, w ≤ u → u ≤ d → P.ov u = true → ∃ v, w ≤ v ∧ v < u ∧ P.accLast v = true
  doneByte : P.ov d = true
  afterLast : ∀ v u, w ≤ v → v < u → u ≤ d → P.accLast v = true → (P.inV u && P.rdy u) = false

/-- The ordering clauses added to `Svc.OK` (the same for a dedicated sponge and for the shared one): within a
    request (from an accepted `start` to the first `done`), an output byte comes only after the pair flagged last was
    accepted, `done` comes with an output byte, and nothing is accepted after the pair flagged last. -/
structure SvcOrdered {dom : Sparkle.Core.Domain.DomainConfig} (S : Svc dom) : Prop where
  ordered : ∀ t0 u, S.start.val t0 = true → S.busy t0 = false → t0 ≤ u → (∀ t, t0 ≤ t → t < u → S.done.val t = false) →
    S.outValid.val u = true →
    ∃ v, t0 ≤ v ∧ v < u ∧ (S.inV.val v && S.inReady.val v && S.inL.val v) = true
  doneByte : ∀ t, S.done.val t = true → S.outValid.val t = true
  afterLast : ∀ t0 v u, S.start.val t0 = true → S.busy t0 = false → t0 ≤ v → v < u →
    (∀ t, t0 ≤ t → t < u → S.done.val t = false) →
    (S.inV.val v && S.inReady.val v && S.inL.val v) = true → (S.inV.val u && S.inReady.val u) = false

/-- A DEDICATED sponge wired straight to a client (its request side drives `inV`/`inB`/`inL`, its responses are the
    port): if it satisfies `Svc.OK` and `Svc.Ordered`, every request started at `t0` (idle) and answered by the first
    `done` at `d` is a `ClientOK` window `t0 .. d` with the `ds`/`len` latched at `t0`. -/
theorem svc_clientOK {dom : Sparkle.Core.Domain.DomainConfig} (S : Svc dom) (hS : S.OK) (hO : SvcOrdered S)
    (t0 d : Nat) (hst : S.start.val t0 = true) (hidle : S.busy t0 = false) (hle : t0 ≤ d)
    (hd : S.done.val d = true) (hfirst : ∀ t, t0 ≤ t → t < d → S.done.val t = false) :
    ClientOK ⟨fun t => S.inV.val t, fun t => S.inB.val t, fun t => S.inL.val t, fun t => S.inReady.val t,
      fun t => S.outValid.val t, fun t => S.outByte.val t, fun t => S.done.val t⟩ S.F (S.ds.val t0) (S.len.val t0) t0 d where
  le := hle
  done := hd
  first := hfirst
  func := fun hwf => hS.func t0 d hst hidle hle hd hfirst hwf
  ordered := fun u h1 h2 hu => hO.ordered t0 u hst hidle h1
    (fun t a b => hfirst t a (Nat.lt_of_lt_of_le b h2)) hu
  doneByte := hO.doneByte d hd
  afterLast := fun v u h1 h2 h3 hv => hO.afterLast t0 v u hst hidle h1 h2
    (fun t a b => hfirst t a (Nat.lt_of_lt_of_le b h3)) hv

end Sparkle.IP.PQC.Proof.ClientContract

#print axioms Sparkle.IP.PQC.Proof.ClientContract.svc_clientOK
