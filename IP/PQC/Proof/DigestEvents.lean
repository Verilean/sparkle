/-
  IP.PQC.Proof.DigestEvents — one cycle of the digest model `dPhi` while it waits on the sponge, by port event
  (notes/pqc/shared-sponge.md, section 15.5): the next state depends on the cycle's inputs only through the event
  (an accepted byte, an output byte, an output byte with `done`, or nothing), the waiting state is kept until `done`,
  and `endR` (all bytes offered) is set exactly by accepting the byte flagged last.
-/
import IP.PQC.Proof.DigestModel

set_option linter.unusedVariables false

namespace Sparkle.IP.PQC.Proof.DigestModel

open Sparkle.Core
open Sparkle.IP.PQC.Proof.DigestStep
open Sparkle.IP.PQC.Proof.SpArbiterBridge (clInits clNext CS)

/-- `endR`: the digest has offered its last byte of the request. -/
abbrev dEnd (s : DSt) : Bool := s.L.2.2.2.2.2.2.1
/-- The digest's `inValid` (`opRunR && !endR`). -/
abbrev dInV (s : DSt) : Bool := s.L.2.2.1 && !dEnd s
/-- The pair the digest offers (`theByte`, `inLastS`); they do not read the cycle's inputs (`d_byte_last_x`). -/
def dOffer (s : DSt) : BitVec 8 × Bool :=
  (dLet_theByte s.L false false 0#8 0#5 0#33 false false 0#8 false s.D,
   dLet_inLastS s.L false false 0#8 0#5 0#33 false false 0#8 false s.D)

/-- Canonical inputs of the three port events. -/
def accX : DInV := ⟨false, false, 0#8, 0#5, 0#33, true, false, 0#8, false⟩
def outX (b : BitVec 8) : DInV := ⟨false, false, 0#8, 0#5, 0#33, false, true, b, false⟩
def outDoneX (b : BitVec 8) : DInV := ⟨false, false, 0#8, 0#5, 0#33, false, true, b, true⟩

macro "dcase" : tactic => `(tactic| first
    | (simp [dStep, vmux]; done)
    | (simp [clNext]; done)
    | (funext a; simp [dPort_dMem_we, dPort_dMem_wa, dPort_dMem_wd]; done)
    | (simp [dPort_dMem_ra, vmux]; done))

set_option maxHeartbeats 64000000 in
/-- Waiting is kept by every cycle without `done`. -/
theorem d_wait_step (s : DSt) (x : DInV) (hw : dWaitR s.L) (hdn : x.dn = false) : dWaitR (dPhi s x).L := by
  rcases s with ⟨⟨st, la, op, ki, ix, ph, en, rr, dd, bb, cn, cp, fo, fa, dn, wp, pf, pp, pt, pm, ⟨⟩⟩, ⟨rq, ds, ln, ⟨⟩⟩, M, D⟩
  rcases x with ⟨xs, xl, xd, xb, xc, xr, xo, xob, xdn⟩
  obtain ⟨hst, hla, hdn'⟩ := hw
  simp only at hst hla hdn' hdn
  subst hla hdn' hdn
  rcases hst with rfl | rfl <;> simp [dWaitR, dPhi, dStep, vmux]

set_option maxHeartbeats 64000000 in
/-- `endR` after a waiting cycle without `done`: kept, or set by accepting the byte flagged last. -/
theorem d_end_step (s : DSt) (x : DInV) (hw : dWaitR s.L) (hdn : x.dn = false) :
    dEnd (dPhi s x) = (dEnd s || (dInV s && x.rdy && (dOffer s).2)) := by
  rcases s with ⟨⟨st, la, op, ki, ix, ph, en, rr, dd, bb, cn, cp, fo, fa, dn, wp, pf, pp, pt, pm, ⟨⟩⟩, ⟨rq, ds, ln, ⟨⟩⟩, M, D⟩
  rcases x with ⟨xs, xl, xd, xb, xc, xr, xo, xob, xdn⟩
  obtain ⟨hst, hla, hdn'⟩ := hw
  simp only at hst hla hdn' hdn
  subst hla hdn' hdn
  rcases hst with rfl | rfl <;> cases op <;> cases en <;> cases xr <;> simp [dEnd, dInV, dPhi, dStep, vmux, dOffer, dLet_inLastS] <;> rfl

set_option maxHeartbeats 64000000 in
/-- An accepted byte: the next state is the one of the canonical accept input. -/
theorem d_acc_det (s : DSt) (x : DInV) (hw : dWaitR s.L) (hv : dInV s = true) (hr : x.rdy = true)
    (hov : x.ov = false) (hdn : x.dn = false) : dPhi s x = dPhi s accX := by
  rcases s with ⟨⟨st, la, op, ki, ix, ph, en, rr, dd, bb, cn, cp, fo, fa, dn, wp, pf, pp, pt, pm, ⟨⟩⟩, ⟨rq, ds, ln, ⟨⟩⟩, M, D⟩
  rcases x with ⟨xs, xl, xd, xb, xc, xr, xo, xob, xdn⟩
  obtain ⟨hst, hla, hdn'⟩ := hw
  simp only [dInV, dEnd] at hst hla hdn' hdn hv hr hov
  subst hla hdn' hdn hr hov
  simp only [Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at hv
  obtain ⟨rfl, rfl⟩ := hv
  simp only [dPhi, accX, DSt.mk.injEq]
  rcases hst with rfl | rfl <;> refine ⟨?_, ?_, ?_, ?_⟩ <;> dcase

set_option maxHeartbeats 64000000 in
/-- An output byte without `done` (nothing offered): the next state is the one of the canonical output input. -/
theorem d_out_det (s : DSt) (x : DInV) (hw : dWaitR s.L) (hv : dInV s = false) (hov : x.ov = true)
    (hdn : x.dn = false) : dPhi s x = dPhi s (outX x.ob) := by
  rcases s with ⟨⟨st, la, op, ki, ix, ph, en, rr, dd, bb, cn, cp, fo, fa, dn, wp, pf, pp, pt, pm, ⟨⟩⟩, ⟨rq, ds, ln, ⟨⟩⟩, M, D⟩
  rcases x with ⟨xs, xl, xd, xb, xc, xr, xo, xob, xdn⟩
  obtain ⟨hst, hla, hdn'⟩ := hw
  simp only [dInV, dEnd] at hst hla hdn' hdn hv hov
  subst hla hdn' hdn hov
  simp only [dPhi, outX, DSt.mk.injEq]
  rcases hst with rfl | rfl <;> cases op <;> cases en <;> simp at hv <;> refine ⟨?_, ?_, ?_, ?_⟩ <;> dcase

set_option maxHeartbeats 64000000 in
/-- The output byte with `done` (nothing offered): the next state is the one of the canonical input. -/
theorem d_outdone_det (s : DSt) (x : DInV) (hw : dWaitR s.L) (hv : dInV s = false) (hov : x.ov = true)
    (hdn : x.dn = true) : dPhi s x = dPhi s (outDoneX x.ob) := by
  rcases s with ⟨⟨st, la, op, ki, ix, ph, en, rr, dd, bb, cn, cp, fo, fa, dn, wp, pf, pp, pt, pm, ⟨⟩⟩, ⟨rq, ds, ln, ⟨⟩⟩, M, D⟩
  rcases x with ⟨xs, xl, xd, xb, xc, xr, xo, xob, xdn⟩
  obtain ⟨hst, hla, hdn'⟩ := hw
  simp only [dInV, dEnd] at hst hla hdn' hdn hv hov
  subst hla hdn' hdn hov
  simp only [dPhi, outDoneX, DSt.mk.injEq]
  rcases hst with rfl | rfl <;> cases op <;> cases en <;> simp at hv <;> refine ⟨?_, ?_, ?_, ?_⟩ <;> dcase

end Sparkle.IP.PQC.Proof.DigestModel

#print axioms Sparkle.IP.PQC.Proof.DigestModel.d_wait_step
#print axioms Sparkle.IP.PQC.Proof.DigestModel.d_end_step
#print axioms Sparkle.IP.PQC.Proof.DigestModel.d_acc_det
#print axioms Sparkle.IP.PQC.Proof.DigestModel.d_out_det
#print axioms Sparkle.IP.PQC.Proof.DigestModel.d_outdone_det
