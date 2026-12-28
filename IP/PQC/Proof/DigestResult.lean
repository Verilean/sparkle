/-
  IP.PQC.Proof.DigestResult — the digest's own outputs after its last request (notes/pqc/shared-sponge.md, 15.6).

  After the `n`-th `done` of the sponge port (`top_digest_chain`: same state), the digest goes on without its port:
  RL / RD / FE / FAIL steps read no input (`d_det`) until it launches again or becomes idle. `d_after`: the two runs stay
  in the same state in lock step over that stretch; it includes the first idle cycle, where `DigestOut.done` (= `doneR`) is
  pulsed. `d_out_fn`: every one of the digest's 18 non-port outputs (`busy`, `done`, `found`, `fail`, `stage`, `attempts`,
  `rHi` .. `rLo`, `index`, `bitHi` .. `bitLo`, `tree0`, `leaf0`, `tree1`, `leaf1`, `leaf2`) at a cycle is a function of the
  register state at that cycle only (kernel `rfl`). `top_digest_result`: hence the digest in the top and a dedicated
  digest circuit agree on all of those outputs over that stretch, in particular at the `done` pulse.
  As in `top_digest_chain`, the comparison is between completions of the same rank (`ndone` counts the port's `done`s),
  and the command sequences need only be prefix-compatible (one side may have presented fewer commands so far).
-/
import IP.PQC.Proof.TopDigestChain

set_option linter.unusedVariables false

namespace Sparkle.IP.PQC.Proof.DigestModel

open Sparkle.Core
open Sparkle.IP.PQC.Proof.DigestStep
open Sparkle.IP.PQC.Proof.Stutter (run)

/-- After a request (no request running), the two runs stay in the same state while neither is idle nor launches. -/
theorem d_after (x1 x2 : Nat → DInV) (F : BitVec 8 → BitVec 16 → List (BitVec 8 × Bool) → List (BitVec 8))
    (ok1 : RunOK x1 F) (ok2 : RunOK x2 F) (a1 a2 : Nat) (heq : R x1 a1 = R x2 a2) (hop : dOpRun (R x1 a1) = false) :
    ∀ k, (∀ j, j < k → dSt (R x1 (a1 + j)) ≠ 0#3 ∧ dLaunch (R x1 (a1 + j)) = false) →
      R x1 (a1 + k) = R x2 (a2 + k) ∧ dOpRun (R x1 (a1 + k)) = false := by
  intro k
  induction k with
  | zero => intro _; exact ⟨heq, hop⟩
  | succ k ih =>
    intro h
    obtain ⟨e, o⟩ := ih (fun j hj => h j (by omega))
    obtain ⟨hs, hl⟩ := h k (by omega)
    have o2 : dOpRun (R x2 (a2 + k)) = false := e ▸ o
    obtain ⟨v1, d1⟩ := ok1.quiet _ o
    obtain ⟨v2, d2⟩ := ok2.quiet _ o2
    have s1 : R x1 (a1 + (k + 1)) = dPhi (R x1 (a1 + k)) (x1 (a1 + k)) := rfl
    have s2 : R x2 (a2 + (k + 1)) = dPhi (R x2 (a2 + k)) (x2 (a2 + k)) := rfl
    refine ⟨?_, ?_⟩
    · rw [s1, s2, d_det _ _ hs o v1 d1, e, ← d_det _ _ (e ▸ hs) o2 v2 d2]
    · rw [s1, d_opRun_step, hl, o, d1]; rfl

end Sparkle.IP.PQC.Proof.DigestModel

namespace Sparkle.IP.PQC.Proof.DigestResult

open Sparkle.Core Sparkle.Core.Domain Sparkle.Core.Signal
open Sparkle.IP.PQC.Proof.DigestStep Sparkle.IP.PQC.Proof.DigestModel Sparkle.IP.PQC.Proof.DigestStutter
open Sparkle.IP.PQC.Proof.ClientContract Sparkle.IP.PQC.Proof.SpArbiter
open Sparkle.IP.PQC.Proof.Stutter (run)

set_option maxHeartbeats 0
set_option maxRecDepth 1000000

variable {dom : DomainConfig}

/-- The quiet inputs (the outputs below do not read the inputs). -/
def j0 : DIn dom := ⟨Signal.pure false, Signal.pure false, Signal.pure 0#8, Signal.pure 0#5, Signal.pure 0#33,
  Signal.pure false, Signal.pure false, Signal.pure 0#8, Signal.pure false⟩

/-- The 18 non-port outputs of the digest at cycle `t`. -/
def dOuts (o : Sparkle.IP.PQC.DigestHWPortMem.DigestOut dom) (t : Nat) :=
  (o.busy.val t, o.done.val t, o.found.val t, o.fail.val t, o.stage.val t, o.attempts.val t, o.rHi.val t, o.rMid.val t,
   o.rLo.val t, o.index.val t, o.bitHi.val t, o.bitMid.val t, o.bitLo.val t, o.tree0.val t, o.leaf0.val t,
   o.tree1.val t, o.leaf1.val t, o.leaf2.val t)

/-- Each non-port output of the digest at cycle `t` is a function of the register state at `t` (kernel `rfl`). -/
theorem d_out_fn (i : DIn dom) (t : Nat) :
    dOuts (dU i) t = dOuts (dV (j0 (dom := dom)) (Signal.pure ((dLoop i).val t))).out 0 := by
  rw [d_out]
  kernel_rfl'

/-- THE DIGEST'S RESULTS: the digest in the top and a dedicated digest circuit `i1` (wired to a dedicated sponge as in
    `top_digest_chain`), after their `n`-th port `done`s, are in the same state and show the same 18 outputs at every
    cycle until either launches again or becomes idle (included: the first idle cycle, which carries `done`). -/
theorem top_digest_result (x : SpArbiterTop.TIn dom) (busy : Nat → Bool)
    (F : BitVec 8 → BitVec 16 → List (BitVec 8 × Bool) → List (BitVec 8))
    (hS : (SpArbiterTopArb.tArb (SpArbiterTop.tInt x) busy F).S.OK)
    (hO : SvcOrdered (SpArbiterTopArb.tArb (SpArbiterTop.tInt x) busy F).S) :
    ∃ i : DIn dom, (SpArbiterTop.tInt x).dig = dU i ∧
    ∀ (i1 : DIn dom) (S' : Svc dom), S'.OK → SvcOrdered S' → DedWired (inAt i1) S' → S'.F = F →
      (∀ T1 T2, cmds (inAt i1) T1 <+: cmds (inAt i) T2 ∨ cmds (inAt i) T2 <+: cmds (inAt i1) T1) →
      ∀ d1 d2, (inAt i1 d1).dn = true → (inAt i d2).dn = true → ndone (inAt i1) d1 = ndone (inAt i) d2 →
      ∀ k, (∀ j, j < k → dSt (dState i1 (d1 + 1 + j)) ≠ 0#3 ∧ dLaunch (dState i1 (d1 + 1 + j)) = false) →
        dState i1 (d1 + 1 + k) = dState i (d2 + 1 + k) ∧ dOuts (dU i1) (d1 + 1 + k) = dOuts (dU i) (d2 + 1 + k) := by
  obtain ⟨i, hdig, hok2⟩ := TopDigestChain.top_digest_runOK x busy F hS hO
  refine ⟨i, hdig, fun i1 S' hS' hO' hW hF hext d1 d2 hd1 hd2 hn k hk => ?_⟩
  have hok1 : RunOK (inAt i1) F := hF ▸ ded_runOK (inAt i1) S' hS' hO' hW
  obtain ⟨heq, -, -, -⟩ := d_chain (inAt i1) (inAt i) F hok1 hok2 hext d1 d2 hd1 hd2 hn
  -- no request runs after a port `done`
  have inv := run_inv (inAt i1) (fun t h => (hok1.quiet t h).2)
  have hop : dOpRun (R (inAt i1) (d1 + 1)) = false := by
    have hrun : dOpRun (R (inAt i1) d1) = true := by
      cases h : dOpRun (R (inAt i1) d1)
      · rw [(hok1.quiet d1 h).2] at hd1; exact absurd hd1 (by simp)
      · rfl
    have hla : dLaunch (R (inAt i1) d1) = false := ((inv d1).2 hrun).2.1
    show dOpRun (dPhi (R (inAt i1) d1) (inAt i1 d1)) = false
    rw [d_opRun_step, hla, hd1]; rfl
  have hRs : ∀ (j : DIn dom) t, R (inAt j) t = dState j t := fun j t => d_run_eq j t
  have hk' : ∀ j, j < k → dSt (R (inAt i1) (d1 + 1 + j)) ≠ 0#3 ∧ dLaunch (R (inAt i1) (d1 + 1 + j)) = false := by
    intro j hj; rw [hRs]; exact hk j hj
  obtain ⟨e, -⟩ := d_after (inAt i1) (inAt i) F hok1 hok2 (d1 + 1) (d2 + 1) heq hop k hk'
  rw [hRs, hRs] at e
  refine ⟨e, ?_⟩
  rw [d_out_fn, d_out_fn]
  have hL : (dLoop i1).val (d1 + 1 + k) = (dLoop i).val (d2 + 1 + k) := congrArg DSt.L e
  rw [hL]

end Sparkle.IP.PQC.Proof.DigestResult

#print axioms Sparkle.IP.PQC.Proof.DigestModel.d_after
#print axioms Sparkle.IP.PQC.Proof.DigestResult.d_out_fn
#print axioms Sparkle.IP.PQC.Proof.DigestResult.top_digest_result
