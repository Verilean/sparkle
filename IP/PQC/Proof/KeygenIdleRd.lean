/-
  IP.PQC.Proof.KeygenIdleRd — keygen's idle read port with INDEPENDENT read delays on the two sides
  (notes/pqc/shared-sponge.md, section 15.10; reviewer note on `top_keygen_idle_rddata`).

  `top_keygen_idle_rddata` (IP/PQC/Proof/KeygenResult.lean) compares reads presented the SAME number `m` of cycles
  after the first idle cycle on both sides. The HT layer reads keygen's kept memory at a time set by its own
  sequencer, which may differ between the configurations (the two runs are compared modulo waits). Here each side
  has its own delay: `m1` on the dedicated side, `m2` in the top. The argument: at the first idle cycle the two states
  are equal up to `nrm` (`k_idle_core` with `m = 0`); on EACH side separately, while that side gets no keygen
  command, its state is held up to `nrm` (`k_idle_run`: no write is pending at an idle cycle, so no kept bank changes);
  so the state at each side's read cycle and one cycle later is the state at the first idle cycle up to `nrm`, and
  with the same read inputs the read address (`rdLevel`, `rdIdx`, `rdByte`, `bR`) and the kept banks agree, hence
  `rdData` two cycles after each side's own read agrees (`k_rd_port`).

  Left to the sequencer side (not proved here): the same read inputs at the two read cycles, and no keygen command on
  each side from its first idle cycle up to and including its own read.
-/
import IP.PQC.Proof.KeygenResult

set_option linter.unusedVariables false

namespace Sparkle.IP.PQC.Proof.KeygenIdleRd

open Sparkle.Core Sparkle.Core.Domain Sparkle.Core.Signal
open Sparkle.IP.PQC.Proof.KeygenStep Sparkle.IP.PQC.Proof.KeygenModel Sparkle.IP.PQC.Proof.KeygenSplit
open Sparkle.IP.PQC.Proof.KeygenLink (KIn kU kState kInAt)
open Sparkle.IP.PQC.Proof.TopKeygenChain (k_R top_keygen_runOK)
open Sparkle.IP.PQC.Proof.KeygenResult
open Sparkle.IP.PQC.Proof.ClientContract Sparkle.IP.PQC.Proof.SpArbiter

set_option maxHeartbeats 0
set_option maxRecDepth 1000000

variable {dom : DomainConfig}

/-- One side: from an idle cycle `t`, with no command at `t .. t + m`, the state at `t + m` and at `t + m + 1` is the
    state at `t` up to `nrm`. -/
theorem k_idle_two (x : Nat → KInV) (hq : ∀ t, kReq (R x t) = false → (x t).dn = false) (t : Nat)
    (h0 : kr_stR (R x t) = 0#6) (m : Nat) (hm : ∀ j, j < m + 1 → kNoCmd (x (t + j))) :
    nrm (R x (t + m)) = nrm (R x t) ∧ nrm (R x (t + m + 1)) = nrm (R x t) :=
  ⟨k_idle_run x hq t h0 m (fun j hj => hm j (by omega)), k_idle_run x hq t h0 (m + 1) hm⟩

/-- `rdData` WITH INDEPENDENT DELAYS: in the setting of `top_keygen_idle_rddata`, a read presented `m1` cycles after
    the dedicated side's first idle cycle and `m2` cycles after the top's (each side with no keygen command from its
    first idle cycle up to and including its own read cycle) with the same `rdLevel`, `rdIdx`, `rdByte` gives the
    same `rdData` two cycles after each side's own read. Both kept-bank states are the ones at the first idle cycle
    (no bank changes on either side meanwhile), which agree. -/
theorem top_keygen_idle_rddata2 (x : SpArbiterTop.TIn dom) (busy : Nat → Bool)
    (F : BitVec 8 → BitVec 16 → List (BitVec 8 × Bool) → List (BitVec 8))
    (hS : (SpArbiterTopArb.tArb (SpArbiterTop.tInt x) busy F).S.OK)
    (hO : SvcOrdered (SpArbiterTopArb.tArb (SpArbiterTop.tInt x) busy F).S) :
    ∃ i : KIn dom, (SpArbiterTop.tInt x).kg = kU i ∧
    ∀ (i1 : KIn dom) (S' : Svc dom), S'.OK → SvcOrdered S' → KDedWired (kInAt i1) S' → S'.F = F →
      (∀ T1 T2, kcmds (kInAt i1) T1 <+: kcmds (kInAt i) T2 ∨ kcmds (kInAt i) T2 <+: kcmds (kInAt i1) T1) →
      ∀ d1 d2, (kInAt i1 d1).dn = true → (kInAt i d2).dn = true → kndone (kInAt i1) d1 = kndone (kInAt i) d2 →
      ∀ k, (∀ j, j < k → kr_stR (kState i1 (d1 + 1 + j)) ≠ 0#6 ∧ kLaunchH (kState i1 (d1 + 1 + j)) = false) →
        kr_stR (kState i1 (d1 + 1 + k)) = 0#6 →
      ∀ m1 m2, (∀ j, j < m1 + 1 → kNoCmd (kInAt i1 (d1 + 1 + k + j))) →
        (∀ j, j < m2 + 1 → kNoCmd (kInAt i (d2 + 1 + k + j))) →
        (kInAt i1 (d1 + 1 + k + m1)).rdLevel = (kInAt i (d2 + 1 + k + m2)).rdLevel →
        (kInAt i1 (d1 + 1 + k + m1)).rdIdx = (kInAt i (d2 + 1 + k + m2)).rdIdx →
        (kInAt i1 (d1 + 1 + k + m1)).rdByte = (kInAt i (d2 + 1 + k + m2)).rdByte →
        (kU i1).rdData.val (d1 + 1 + k + m1 + 2) = (kU i).rdData.val (d2 + 1 + k + m2 + 2) := by
  obtain ⟨i, hkg, hok2⟩ := top_keygen_runOK x busy F hS hO
  have H := k_idle_core i F hok2
  refine ⟨i, hkg, fun i1 S' hS' hO' hW hF hext d1 d2 hd1 hd2 hn k hk h0 m1 m2 hm1 hm2 hL hI hB => ?_⟩
  have hok1 : KRunOK (kInAt i1) F := hF ▸ k_ded_runOK (kInAt i1) S' hS' hO' hW
  have hq1 : ∀ t, kReq (R (kInAt i1) t) = false → (kInAt i1 t).dn = false := fun t h => (hok1.quiet t h).2
  have hq2 : ∀ t, kReq (R (kInAt i) t) = false → (kInAt i t).dn = false := fun t h => (hok2.quiet t h).2
  -- at the first idle cycle the two states are equal up to `nrm`
  obtain ⟨e0, -⟩ := H i1 S' hS' hO' hW hF hext d1 d2 hd1 hd2 hn k hk h0 0 (fun j hj => absurd hj (by omega))
  simp only [Nat.add_zero, ← k_R] at e0
  have h0' : kr_stR (R (kInAt i1) (d1 + 1 + k)) = 0#6 := by rw [k_R]; exact h0
  have h0'' : kr_stR (R (kInAt i) (d2 + 1 + k)) = 0#6 := by
    have := congrArg kr_stR e0; rw [← h0']; exact this.symm
  obtain ⟨a1, b1⟩ := k_idle_two (kInAt i1) hq1 (d1 + 1 + k) h0' m1 hm1
  obtain ⟨a2, b2⟩ := k_idle_two (kInAt i) hq2 (d2 + 1 + k) h0'' m2 hm2
  have e : nrm (R (kInAt i1) (d1 + 1 + k + m1)) = nrm (R (kInAt i) (d2 + 1 + k + m2)) := by rw [a1, a2, e0]
  have e' : nrm (R (kInAt i1) (d1 + 1 + k + m1 + 1)) = nrm (R (kInAt i) (d2 + 1 + k + m2 + 1)) := by
    rw [b1, b2, e0]
  have hst1 : kr_stR (R (kInAt i1) (d1 + 1 + k + m1)) = 0#6 := by
    have := congrArg kr_stR a1; rw [← h0']; exact this
  have hst2 : kr_stR (R (kInAt i) (d2 + 1 + k + m2)) = 0#6 := by
    have := congrArg kr_stR a2; rw [← h0'']; exact this
  obtain ⟨hla1, hop1, -⟩ := idle_ctl _ hq1 _ hst1
  obtain ⟨hla2, hop2, -⟩ := idle_ctl _ hq2 _ hst2
  have hA : kl_rdAddr (R (kInAt i1) (d1 + 1 + k + m1)) (kInAt i1 (d1 + 1 + k + m1)) =
      kl_rdAddr (R (kInAt i) (d2 + 1 + k + m2)) (kInAt i (d2 + 1 + k + m2)) := by
    rw [← rdAddr_nrm (R (kInAt i1) _), e, rdAddr_nrm]; exact rdAddr_in _ _ _ hL hI hB
  have m0 : (R (kInAt i1) (d1 + 1 + k + m1 + 1)).Mk0 = (R (kInAt i) (d2 + 1 + k + m2 + 1)).Mk0 := by
    have := congrArg KSt.Mk0 e'; exact this
  have m1' : (R (kInAt i1) (d1 + 1 + k + m1 + 1)).Mk1 = (R (kInAt i) (d2 + 1 + k + m2 + 1)).Mk1 := by
    have := congrArg KSt.Mk1 e'; exact this
  have m2' : (R (kInAt i1) (d1 + 1 + k + m1 + 1)).Mk2 = (R (kInAt i) (d2 + 1 + k + m2 + 1)).Mk2 := by
    have := congrArg KSt.Mk2 e'; exact this
  rw [(k_outs i1 _).2, (k_outs i _).2]
  simp only [← k_R]
  rw [k_rd_port _ _ hst1 hla1 hop1, k_rd_port _ _ hst2 hla2 hop2, hA]
  simp only [keptRdAt, m0, m1', m2']

end Sparkle.IP.PQC.Proof.KeygenIdleRd

#print axioms Sparkle.IP.PQC.Proof.KeygenIdleRd.k_idle_two
#print axioms Sparkle.IP.PQC.Proof.KeygenIdleRd.top_keygen_idle_rddata2
