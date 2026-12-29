/-
  IP.PQC.Proof.TopLayerChain — THE HT LAYER INSIDE THE GENERATED TOP against the DEDICATED configuration, completion
  after completion over the union of its four ports (notes section 15.10.2 item 3).

  Generic per-port facts (one sponge port with a request register `r` that rises one cycle after a launch `la` and is
  cleared by its `done`): `ded_quiet` / `ded_win` (a dedicated sponge `S` with `Svc.OK` and `SvcOrdered`, wired by
  `DedPort`: `start` = rising edge of `r`, `ds` / `len` = the adapter's latched values, the port = the sponge's
  signals) and `arb_quiet` / `arb_win` (client `k` of the top's arbiter, from `arb_clientOK`; the launch -> grant wait
  lies inside the window, where the client is not the owner and its port shows nothing).
  `LDedWired`: four dedicated sponges, one per port (clients 3..6). `l_ded_runOK`: the dedicated configuration
  satisfies `LRunOK` (quiet and windows DERIVED for the dedicated side too). `top_layer_runOK`: the layer instance of
  `signerTopHWSharedAllKept3Tm` satisfies `LRunOK` when the top's shared sponge satisfies `Svc.OK` and `SvcOrdered`.
  `top_layer_chain`: with four dedicated sponges (same `F`), prefix-compatible idle commands and the per-capture keygen
  read obligation `LKAgree` up to the two `n`-th completions (at the `k`-th capture of each configuration before
  them, the same read address gives the same captured word; no fixed address -> word function, so re-keygen between
  layer runs is allowed), after the `n`-th completion (counted over the union of the four ports) of each the two
  layer states are `LSim`, the completion is on the same port, and the requests, accepted pairs, received bytes and
  capture counts agree up to there. Scope: completions of the same rank; command sequences prefix-compatible; no
  liveness. The sequencer obligations (same idle commands, `LKAgree`) are hypotheses.
-/
import IP.PQC.Proof.LayerChain
import IP.PQC.Proof.TopLayerInv
import IP.PQC.Proof.TopKeygenChain

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Sparkle.IP.PQC.Proof.TopLayerChain

open Sparkle.Core Sparkle.Core.Domain Sparkle.Core.Signal
open Sparkle.IP.PQC.Proof.ClientContract Sparkle.IP.PQC.Proof.ArbClientOK Sparkle.IP.PQC.Proof.ArbInv
open Sparkle.IP.PQC.Proof.SpArbiter Sparkle.IP.PQC.Proof.SpArbiter.Arb
open Sparkle.IP.PQC.Proof.TopDigestChain (own_until)
open Sparkle.IP.PQC.Proof.DigestModel (clientOK_extend)

variable {dom : DomainConfig}

/-- The rising edge of a request register. -/
def redge (r : Nat → Bool) : Nat → Bool
  | 0 => r 0
  | t + 1 => r (t + 1) && !r t

/-- A dedicated sponge `S` wired to one port: `start` = rising edge of the request register `r`, `ds` / `len` = the
    adapter's latched values, the port's signals = the sponge's. -/
structure DedPort (S : Svc dom) (r : Nat → Bool) (dsf : Nat → BitVec 8) (lenf : Nat → BitVec 16) (P : Port) : Prop where
  start : ∀ t, S.start.val t = redge r t
  ds : ∀ t, S.ds.val t = dsf t
  len : ∀ t, S.len.val t = lenf t
  port : P = ⟨fun t => S.inV.val t, fun t => S.inB.val t, fun t => S.inL.val t, fun t => S.inReady.val t,
    fun t => S.outValid.val t, fun t => S.outByte.val t, fun t => S.done.val t⟩

theorem ded_busy (S : Svc dom) (hS : S.OK) (r la : Nat → Bool) (dsf : Nat → BitVec 8) (lenf : Nat → BitVec 16)
    (P : Port) (hW : DedPort S r dsf lenf P) (hstep : ∀ t, r (t + 1) = (la t || (r t && !P.dn t))) :
    ∀ t, S.busy t = true → r t = true := by
  have hdn : ∀ t, P.dn t = S.done.val t := fun t => by rw [hW.port]
  intro t
  induction t with
  | zero => intro h; rw [hS.busy0] at h; exact absurd h (by decide)
  | succ t ih =>
    intro h
    rw [hS.busyStep] at h
    rw [hstep]
    by_cases hb : S.busy t = true
    · rw [if_pos hb] at h
      have hd : P.dn t = false := by rw [hdn]; simpa using h
      simp [hd, ih hb]
    · rw [if_neg hb, hW.start] at h
      have hr : r t = true := by
        cases t with
        | zero => exact h
        | succ t => simp only [redge, Bool.and_eq_true] at h; exact h.1
      have hd : P.dn t = false := by
        rw [hdn]
        cases hx : S.done.val t
        · rfl
        · exact absurd (hS.doneBusy t hx) hb
      simp [hd, hr]

/-- A dedicated port is quiet while its request register is low. -/
theorem ded_quiet (S : Svc dom) (hS : S.OK) (r la : Nat → Bool) (dsf : Nat → BitVec 8) (lenf : Nat → BitVec 16)
    (P : Port) (hW : DedPort S r dsf lenf P) (hstep : ∀ t, r (t + 1) = (la t || (r t && !P.dn t))) :
    ∀ t, r t = false → P.ov t = false ∧ P.dn t = false := by
  intro t h
  have hb : S.busy t = false := by
    cases hx : S.busy t
    · rfl
    · rw [ded_busy S hS r la dsf lenf P hW hstep t hx] at h; exact absurd h (by decide)
  rw [hW.port]
  refine ⟨?_, ?_⟩
  · show S.outValid.val t = false
    cases hx : S.outValid.val t
    · rfl
    · rw [hS.validBusy t hx] at hb; exact absurd hb (by decide)
  · show S.done.val t = false
    cases hx : S.done.val t
    · rfl
    · rw [hS.doneBusy t hx] at hb; exact absurd hb (by decide)

/-- Every request window of a dedicated port is a `ClientOK` window. -/
theorem ded_win (S : Svc dom) (hS : S.OK) (hO : SvcOrdered S) (r la : Nat → Bool) (dsf : Nat → BitVec 8)
    (lenf : Nat → BitVec 16) (P : Port) (hW : DedPort S r dsf lenf P)
    (hstep : ∀ t, r (t + 1) = (la t || (r t && !P.dn t))) (hlaq : ∀ t, la t = true → r t = false) :
    ∀ L d, la L = true → L + 1 ≤ d → P.dn d = true → (∀ u, L + 1 ≤ u → u < d → P.dn u = false) →
      ClientOK P S.F (dsf (L + 1)) (lenf (L + 1)) (L + 1) d := by
  intro L d hla hle hd hfirst
  have hdn : ∀ t, P.dn t = S.done.val t := fun t => by rw [hW.port]
  have hreqL := hlaq L hla
  have hreq1 : r (L + 1) = true := by rw [hstep, hla]; rfl
  have hst : S.start.val (L + 1) = true := by rw [hW.start]; simp [redge, hreq1, hreqL]
  have hidle : S.busy (L + 1) = false := by
    rw [hS.busyStep]
    have hbL : S.busy L = false := by
      cases hx : S.busy L
      · rfl
      · rw [ded_busy S hS r la dsf lenf P hW hstep L hx] at hreqL; exact absurd hreqL (by decide)
    rw [if_neg (by simp [hbL]), hW.start]
    cases L with
    | zero => show r 0 = false; exact hreqL
    | succ L => simp [redge, hreqL]
  have hok := svc_clientOK S hS hO (L + 1) d hst hidle hle (by rw [← hdn]; exact hd)
    (fun t a b => by rw [← hdn]; exact hfirst t a b)
  rw [← hW.port, hW.ds, hW.len] at hok
  exact hok

/-- A client of the top's arbiter is quiet while its request register is low. -/
theorem arb_quiet {w : Nat} (A : Arb dom w) (hA : A.Spec) (k : BitVec w)
    (hsr : ∀ g, A.cg.val g = true → (A.req (A.sel.val g)).val g = true)
    (r la : Nat → Bool) (P : Port) (hr : ∀ t, (A.req k).val t = r t) (hP : cPort A k = P)
    (hstep : ∀ t, r (t + 1) = (la t || (r t && !P.dn t))) :
    (∀ t, A.own_ k t = false → P.rdy t = false ∧ P.ov t = false ∧ P.dn t = false) ∧
    (∀ t, A.own_ k t = true → r t = true) ∧ (∀ t, r t = false → P.ov t = false ∧ P.dn t = false) := by
  have hdn : ∀ t, P.dn t = A.dn k t := fun t => by rw [← hP]; rfl
  have silent : ∀ t, A.own_ k t = false → P.rdy t = false ∧ P.ov t = false ∧ P.dn t = false := by
    intro t h
    obtain ⟨h1, h2, h3⟩ := waiting_silent (A := A) k t h
    rw [← hP]; exact ⟨h1, h2, h3⟩
  have hreq : ∀ t, (A.req k).val t = true → (A.req k).val (t + 1) = true ∨ A.dn k t = true := by
    intro t h
    rw [hr] at h ⊢
    rw [hstep, h]
    by_cases hd : P.dn t = true
    · right; rw [← hdn]; exact hd
    · left; simp at hd; simp [hd]
  have hown : ∀ t, A.own_ k t = true → r t = true := fun t h => (hr t) ▸ req_of_own A hA k hreq hsr t h
  refine ⟨silent, hown, fun t h => ?_⟩
  have ho : A.own_ k t = false := by
    cases hx : A.own_ k t
    · rfl
    · rw [hown t hx] at h; exact absurd h (by decide)
  exact ⟨(silent t ho).2.1, (silent t ho).2.2⟩

/-- Every request window of a client of the top's arbiter is a `ClientOK` window (`arb_clientOK`, extended back over
    the launch -> grant wait). -/
theorem arb_win {w : Nat} (A : Arb dom w) (hA : A.Spec) (hS : A.S.OK) (hO : SvcOrdered A.S) (k : BitVec w)
    (hsr : ∀ g, A.cg.val g = true → (A.req (A.sel.val g)).val g = true)
    (r la : Nat → Bool) (P : Port) (dsf : Nat → BitVec 8) (lenf : Nat → BitVec 16)
    (hr : ∀ t, (A.req k).val t = r t) (hP : cPort A k = P)
    (hds : ∀ t, (A.cDs k).val t = dsf t) (hlen : ∀ t, (A.cLen k).val t = lenf t)
    (hstep : ∀ t, r (t + 1) = (la t || (r t && !P.dn t)))
    (hdsc : ∀ t, la t = false → dsf (t + 1) = dsf t ∧ lenf (t + 1) = lenf t)
    (hlaq : ∀ t, la t = true → r t = false) :
    ∀ L d, la L = true → L + 1 ≤ d → P.dn d = true → (∀ u, L + 1 ≤ u → u < d → P.dn u = false) →
      ClientOK P A.S.F (dsf (L + 1)) (lenf (L + 1)) (L + 1) d := by
  intro L dd hla hle hd hfirst
  obtain ⟨silent, hown, -⟩ := arb_quiet A hA k hsr r la P hr hP hstep
  have hdnA : ∀ t, P.dn t = A.dn k t := fun t => by rw [← hP]; rfl
  have hreqL := hlaq L hla
  have hdn : A.dn k dd = true := (hdnA dd) ▸ hd
  have hown_d : A.own_ k dd = true := by simp only [dn, Bool.and_eq_true] at hdn; exact hdn.1
  have hSd : A.S.done.val dd = true := by simp only [dn, Bool.and_eq_true] at hdn; exact hdn.2
  have hact_d : A.act.val dd = true := by simp only [own_, Bool.and_eq_true] at hown_d; exact hown_d.1
  obtain ⟨g, hgd, hcg, hown_g, hnd⟩ := grant_origin A hA dd hact_d
  have hsel : A.sel.val g = k := by
    simp only [own_, Bool.and_eq_true, decide_eq_true_eq] at hown_d; rw [← hown_g]; exact hown_d.2
  have hreqg : r g = true := by rw [← hr, ← hsel]; exact hsr g hcg
  have hact_g : A.act.val g = false := ((hA.cgDef g).1 hcg).1
  have hgL : L + 1 ≤ g := by
    by_cases h : L + 1 ≤ g
    · exact h
    · exfalso
      have persist : ∀ n, g + n ≤ L → r (g + n) = true := by
        intro n
        induction n with
        | zero => intro _; exact hreqg
        | succ n ih =>
          intro hn
          have hdn_u : P.dn (g + n) = false := by
            rw [hdnA (g + n)]
            by_cases hn0 : n = 0
            · subst hn0; simp [dn, own_, hact_g]
            · simp [dn, hnd (g + n) (by omega) (by omega)]
          rw [show g + (n + 1) = (g + n) + 1 by omega, hstep, hdn_u, ih (by omega)]; simp
      have := persist (L - g) (by omega)
      rw [show g + (L - g) = L by omega, hreqL] at this
      exact absurd this (by decide)
  -- the request persists from `L + 1` to `dd`, so no launch there and `ds` / `len` are constant
  have hpers : ∀ n, L + 1 + n ≤ dd → r (L + 1 + n) = true := by
    intro n
    induction n with
    | zero => intro _; rw [hstep, hla]; rfl
    | succ n ih =>
      intro hn
      rw [show L + 1 + (n + 1) = (L + 1 + n) + 1 by omega, hstep, ih (by omega),
        hfirst (L + 1 + n) (by omega) (by omega)]
      simp
  have hconst : ∀ n, L + 1 + n ≤ dd → dsf (L + 1 + n) = dsf (L + 1) ∧ lenf (L + 1 + n) = lenf (L + 1) := by
    intro n
    induction n with
    | zero => intro _; exact ⟨rfl, rfl⟩
    | succ n ih =>
      intro hn
      have hl : la (L + 1 + n) = false := by
        cases hx : la (L + 1 + n)
        · rfl
        · have := hpers n (by omega); rw [hlaq _ hx] at this; exact absurd this (by decide)
      rw [show L + 1 + (n + 1) = (L + 1 + n) + 1 by omega]
      obtain ⟨a1, a2⟩ := hdsc _ hl
      obtain ⟨b1, b2⟩ := ih (by omega)
      exact ⟨a1.trans b1, a2.trans b2⟩
  have hok := arb_clientOK A hA hS hO g dd hcg (clean_at_grant A hA hS g hcg) (by omega) hSd hnd
  have hc := hconst (g - (L + 1)) (by omega)
  rw [show L + 1 + (g - (L + 1)) = g by omega] at hc
  rw [hsel, hP, hds, hlen, hc.1, hc.2] at hok
  refine clientOK_extend P A.S.F _ _ (L + 1) (g + 1) dd (by omega) hok (fun u h1 h2 => ?_)
  have hou : A.own_ k u = false := by
    cases hx : A.own_ k u
    · rfl
    · exfalso
      have hog : A.own_ k (u + (g - u)) = false := by
        rw [show u + (g - u) = g by omega]; simp [own_, hact_g]
      obtain ⟨v, a1, a2, a3⟩ := own_until A hA k u hx (g - u) hog
      have := hfirst v (by omega) (by omega)
      rw [hdnA v, a3] at this
      exact absurd this (by decide)
  obtain ⟨s1, s2, s3⟩ := silent u hou
  refine ⟨s2, s3, ?_⟩
  rw [s1]; simp


open Sparkle.IP.PQC.Proof.WencLink Sparkle.IP.PQC.Proof.WsgnLink Sparkle.IP.PQC.Proof.WpkLink Sparkle.IP.PQC.Proof.LayerLink
open Sparkle.IP.PQC.Proof.WencSplit Sparkle.IP.PQC.Proof.WsgnSplit Sparkle.IP.PQC.Proof.WpkSplit Sparkle.IP.PQC.Proof.LayerSplit
open Sparkle.IP.PQC.Proof.LayerPhi Sparkle.IP.PQC.Proof.LayerInv Sparkle.IP.PQC.Proof.LayerSim
open Sparkle.IP.PQC.Proof.LayerHold Sparkle.IP.PQC.Proof.LayerWin Sparkle.IP.PQC.Proof.LayerChain
open Sparkle.IP.PQC.Proof.TopLayerInv (l_ports_state l_R)
open Sparkle.IP.PQC.Proof.SpArbiterBridge (clNext CS)

theorem cl_req (c : HList CS) (st : Bool) (ds : BitVec 8) (ln : BitVec 16) (dn : Bool) :
    (clNext c st ds ln dn).1 = (st || (c.1 && !dn)) := by
  simp only [clNext]; cases st <;> cases dn <;> simp

theorem cl_ds (c : HList CS) (ds : BitVec 8) (ln : BitVec 16) (dn : Bool) :
    LayerChain.cDs (clNext c false ds ln dn) = LayerChain.cDs c ∧ LayerChain.cLen (clNext c false ds ln dn) = LayerChain.cLen c := by
  simp [clNext, LayerChain.cDs, LayerChain.cLen]

/-- The four ports' request registers step as `launch || (req && !done)`, and `ds` / `len` move only at a launch. -/
theorem port_steps (x : Nat → LInV) (t : Nat) :
    eReq (R x (t + 1)).E = (eL (R x t) || (eReq (R x t).E && !(ePort (R x) x).dn t)) ∧
    gReq (R x (t + 1)).G = (gL (R x t) || (gReq (R x t).G && !(gPort (R x) x).dn t)) ∧
    kReq (R x (t + 1)).K = (kL (R x t) || (kReq (R x t).K && !(kPort (R x) x).dn t)) ∧
    lReq (R x (t + 1)) = (nL (R x t) || (lReq (R x t) && !(nPort (R x) x).dn t)) := by
  refine ⟨cl_req _ _ _ _ _, cl_req _ _ _ _ _, cl_req _ _ _ _ _, cl_req _ _ _ _ _⟩

theorem port_ds (x : Nat → LInV) (t : Nat) :
    (eL (R x t) = false → LayerChain.cDs (R x (t + 1)).E.C = LayerChain.cDs (R x t).E.C ∧ LayerChain.cLen (R x (t + 1)).E.C = LayerChain.cLen (R x t).E.C) ∧
    (gL (R x t) = false → LayerChain.cDs (R x (t + 1)).G.C = LayerChain.cDs (R x t).G.C ∧ LayerChain.cLen (R x (t + 1)).G.C = LayerChain.cLen (R x t).G.C) ∧
    (kL (R x t) = false → LayerChain.cDs (R x (t + 1)).K.C = LayerChain.cDs (R x t).K.C ∧ LayerChain.cLen (R x (t + 1)).K.C = LayerChain.cLen (R x t).K.C) ∧
    (nL (R x t) = false → LayerChain.cDs (R x (t + 1)).C = LayerChain.cDs (R x t).C ∧ LayerChain.cLen (R x (t + 1)).C = LayerChain.cLen (R x t).C) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · show LayerChain.cDs (clNext _ (wer_launchR (R x t).E) _ _ _) = _ ∧ LayerChain.cLen (clNext _ (wer_launchR (R x t).E) _ _ _) = _
    have h' : wer_launchR (R x t).E = false := h
    rw [h']; exact cl_ds _ _ _ _
  · show LayerChain.cDs (clNext _ (wsr_launchR (R x t).G && wsl_isHash (R x t).G) _ _ _) = _ ∧
      LayerChain.cLen (clNext _ (wsr_launchR (R x t).G && wsl_isHash (R x t).G) _ _ _) = _
    have h' : (wsr_launchR (R x t).G && wsl_isHash (R x t).G) = false := h
    rw [h']; exact cl_ds _ _ _ _
  · show LayerChain.cDs (clNext _ (wpr_launchR (R x t).K && wpl_isHash (R x t).K) _ _ _) = _ ∧
      LayerChain.cLen (clNext _ (wpr_launchR (R x t).K && wpl_isHash (R x t).K) _ _ _) = _
    have h' : (wpr_launchR (R x t).K && wpl_isHash (R x t).K) = false := h
    rw [h']; exact cl_ds _ _ _ _
  · show LayerChain.cDs (clNext _ (lr_launchR (R x t)) _ _ _) = _ ∧ LayerChain.cLen (clNext _ (lr_launchR (R x t)) _ _ _) = _
    have h' : lr_launchR (R x t) = false := h
    rw [h']; exact cl_ds _ _ _ _

/-- A launch happens only while that port does not request. -/
theorem port_laq (s : LSt) (hI : LInv s) :
    (eL s = true → eReq s.E = false) ∧ (gL s = true → gReq s.G = false) ∧
    (kL s = true → kReq s.K = false) ∧ (nL s = true → lReq s = false) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · rw [hI.E.req]; exact (hI.E.la h).2
  · rw [hI.G.req, (hI.G.la (Bool.and_eq_true _ _ |>.mp h).1).2]; rfl
  · rw [hI.K.req, (hI.K.la (Bool.and_eq_true _ _ |>.mp h).1).2]; rfl
  · rw [hI.req]; exact (hI.la h).2

/-- The DEDICATED configuration of the layer: four sponges, one per port (clients 3..6). -/
structure LDedWired (x : Nat → LInV) (SE SG SK SN : Svc dom) : Prop where
  e : DedPort SE (fun t => eReq (R x t).E) (fun t => LayerChain.cDs (R x t).E.C) (fun t => LayerChain.cLen (R x t).E.C) (ePort (R x) x)
  g : DedPort SG (fun t => gReq (R x t).G) (fun t => LayerChain.cDs (R x t).G.C) (fun t => LayerChain.cLen (R x t).G.C) (gPort (R x) x)
  k : DedPort SK (fun t => kReq (R x t).K) (fun t => LayerChain.cDs (R x t).K.C) (fun t => LayerChain.cLen (R x t).K.C) (kPort (R x) x)
  n : DedPort SN (fun t => lReq (R x t)) (fun t => LayerChain.cDs (R x t).C) (fun t => LayerChain.cLen (R x t).C) (nPort (R x) x)

/-- THE DEDICATED CONFIGURATION SATISFIES THE LAYER'S RUN CONTRACT (quiet and windows derived on the dedicated side
    too, port by port). -/
theorem l_ded_runOK (x : Nat → LInV) (SE SG SK SN : Svc dom) (hE : SE.OK) (hG : SG.OK) (hK : SK.OK) (hN : SN.OK)
    (oE : SvcOrdered SE) (oG : SvcOrdered SG) (oK : SvcOrdered SK) (oN : SvcOrdered SN)
    (hW : LDedWired x SE SG SK SN) (fG : SG.F = SE.F) (fK : SK.F = SE.F) (fN : SN.F = SE.F) : LRunOK x SE.F := by
  have st := port_steps x
  have qE := ded_quiet SE hE _ _ _ _ _ hW.e (fun t => (st t).1)
  have qG := ded_quiet SG hG _ _ _ _ _ hW.g (fun t => (st t).2.1)
  have qK := ded_quiet SK hK _ _ _ _ _ hW.k (fun t => (st t).2.2.1)
  have qN := ded_quiet SN hN _ _ _ _ _ hW.n (fun t => (st t).2.2.2)
  have quiet : ∀ t, LQuietOV (R x t) (x t) := fun t => ⟨qE t, qG t, qK t, qN t⟩
  have inv := l_inv2_run x (fun t => quiet_of _ _ (quiet t))
  have laq := fun t => port_laq _ (inv t).1
  refine ⟨quiet, ?_, ?_, ?_, ?_⟩
  · exact ded_win SE hE oE _ _ _ _ _ hW.e (fun t => (st t).1) (fun t => (laq t).1)
  · rw [← fG]; exact ded_win SG hG oG _ _ _ _ _ hW.g (fun t => (st t).2.1) (fun t => (laq t).2.1)
  · rw [← fK]; exact ded_win SK hK oK _ _ _ _ _ hW.k (fun t => (st t).2.2.1) (fun t => (laq t).2.2.1)
  · rw [← fN]; exact ded_win SN hN oN _ _ _ _ _ hW.n (fun t => (st t).2.2.2) (fun t => (laq t).2.2.2)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
/-- The layer's port outputs (the four adapters' `ds` / `len` and the offered streams) are read from its state
    (kernel `rfl`). -/
theorem l_ports_full (i : LIn dom) (t : Nat) :
    (lU i).eDs.val t = LayerChain.cDs (lState i t).E.C ∧ (lU i).eLen.val t = LayerChain.cLen (lState i t).E.C ∧
    (lU i).eInValid.val t = wel_inValidS (lState i t).E ∧ (lU i).eInByte.val t = wel_theByte (lState i t).E ∧
    (lU i).eInLast.val t = wel_inLastS (lState i t).E ∧
    (lU i).sDs.val t = LayerChain.cDs (lState i t).G.C ∧ (lU i).sLen.val t = LayerChain.cLen (lState i t).G.C ∧
    (lU i).sInValid.val t = wsl_inValidS (lState i t).G ∧ (lU i).sInByte.val t = wsl_theByte (lState i t).G ∧
    (lU i).sInLast.val t = wsl_inLastS (lState i t).G ∧
    (lU i).pDs.val t = LayerChain.cDs (lState i t).K.C ∧ (lU i).pLen.val t = LayerChain.cLen (lState i t).K.C ∧
    (lU i).pInValid.val t = wpl_inValidS (lState i t).K ∧ (lU i).pInByte.val t = wpl_theByte (lState i t).K ∧
    (lU i).pInLast.val t = wpl_inLastS (lState i t).K ∧
    (lU i).lDs.val t = LayerChain.cDs (lState i t).C ∧ (lU i).lLen.val t = LayerChain.cLen (lState i t).C ∧
    (lU i).lInValid.val t = ll_inValidS (lState i t) ∧ (lU i).lInByte.val t = ll_theByte (lState i t) ∧
    (lU i).lInLast.val t = ll_inLastS (lState i t) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> kernel_rfl'


set_option maxHeartbeats 8000000 in
open Sparkle.IP.PQC.Proof.SpArbiterTop Sparkle.IP.PQC.Proof.SpArbiterTopArb Sparkle.IP.PQC.Proof.SpArbiterCausal in
/-- THE LAYER IN THE TOP SATISFIES THE RUN CONTRACT `LRunOK` for its four ports (clients 3..6), when the top's shared
    sponge satisfies `Svc.OK` and `SvcOrdered`, for ANY input record `i` of the layer instance whose port arguments are
    the arbiter's views of clients 3..6 (`PortOK`). -/
theorem top_layer_runOK_of (x : TIn dom) (busy : Nat → Bool)
    (F : BitVec 8 → BitVec 16 → List (BitVec 8 × Bool) → List (BitVec 8))
    (hS : (tArb (tInt x) busy F).S.OK) (hO : SvcOrdered (tArb (tInt x) busy F).S)
    (i : LIn dom) (hlay : (tInt x).lay = lU i)
    (hp3 : PortOK (tInt x) 3#3 i.eInReady i.eOutValid i.eDone i.eOutByte)
    (hp4 : PortOK (tInt x) 4#3 i.sInReady i.sOutValid i.sDone i.sOutByte)
    (hp5 : PortOK (tInt x) 5#3 i.pInReady i.pOutValid i.pDone i.pOutByte)
    (hp6 : PortOK (tInt x) 6#3 i.lInReady i.lOutValid i.lDone i.lOutByte) :
    LRunOK (lInAt i) F := by
  let A := tArb (tInt x) busy F
  have hA : A.Spec := top_spec' x busy F
  have hsr : ∀ g, A.cg.val g = true → (A.req (A.sel.val g)).val g = true :=
    sel_req A hA 7 (by decide) (by decide) (fun t j hj => top_none x busy F t j hj) (fun t => top_sel' x busy F t)
  obtain ⟨-, -, -, hc3, hc4, hc5, hc6⟩ := tArb_clients (tInt x) busy F
  have hRl : ∀ t, R (lInAt i) t = lState i t := fun t => l_R i t
  have peE := fun t => port_eq (tInt x) busy F 3#3 i.eInReady i.eOutValid i.eDone i.eOutByte hp3 t
  have hrE : ∀ t, (A.req 3#3).val t = eReq (R (lInAt i) t).E := fun t => by
    rw [hRl]; show (A.req 3#3).val t = _; rw [hc3.1, hlay]; exact (l_ports_state i t).1
  have hPE : cPort A 3#3 = ePort (R (lInAt i)) (lInAt i) := by
    show _ = Port.mk _ _ _ _ _ _ _
    unfold cPort
    congr 1 <;> funext t
    · show (A.cInValid 3#3).val t = wel_inValidS (R (lInAt i) t).E
      rw [hc3.2.2.2.1, hlay, (l_ports_full i t).2.2.1, hRl]
    · show (A.cInByte 3#3).val t = wel_theByte (R (lInAt i) t).E
      rw [hc3.2.2.2.2.1, hlay, (l_ports_full i t).2.2.2.1, hRl]
    · show (A.cInLast 3#3).val t = wel_inLastS (R (lInAt i) t).E
      rw [hc3.2.2.2.2.2, hlay, (l_ports_full i t).2.2.2.2.1, hRl]
    · exact (peE t).1.symm
    · exact (peE t).2.1.symm
    · exact (peE t).2.2.1.symm
    · exact (peE t).2.2.2.symm
  have hdsE : ∀ t, (A.cDs 3#3).val t = LayerChain.cDs (R (lInAt i) t).E.C := fun t => by
    rw [hc3.2.1, hlay, (l_ports_full i t).1, hRl]
  have hlnE : ∀ t, (A.cLen 3#3).val t = LayerChain.cLen (R (lInAt i) t).E.C := fun t => by
    rw [hc3.2.2.1, hlay, (l_ports_full i t).2.1, hRl]
  have aqE := arb_quiet A hA 3#3 hsr _ _ _ hrE hPE (fun t => (port_steps (lInAt i) t).1)
  have peG := fun t => port_eq (tInt x) busy F 4#3 i.sInReady i.sOutValid i.sDone i.sOutByte hp4 t
  have hrG : ∀ t, (A.req 4#3).val t = gReq (R (lInAt i) t).G := fun t => by
    rw [hRl]; show (A.req 4#3).val t = _; rw [hc4.1, hlay]; exact (l_ports_state i t).2.1
  have hPG : cPort A 4#3 = gPort (R (lInAt i)) (lInAt i) := by
    show _ = Port.mk _ _ _ _ _ _ _
    unfold cPort
    congr 1 <;> funext t
    · show (A.cInValid 4#3).val t = wsl_inValidS (R (lInAt i) t).G
      rw [hc4.2.2.2.1, hlay, (l_ports_full i t).2.2.2.2.2.2.2.1, hRl]
    · show (A.cInByte 4#3).val t = wsl_theByte (R (lInAt i) t).G
      rw [hc4.2.2.2.2.1, hlay, (l_ports_full i t).2.2.2.2.2.2.2.2.1, hRl]
    · show (A.cInLast 4#3).val t = wsl_inLastS (R (lInAt i) t).G
      rw [hc4.2.2.2.2.2, hlay, (l_ports_full i t).2.2.2.2.2.2.2.2.2.1, hRl]
    · exact (peG t).1.symm
    · exact (peG t).2.1.symm
    · exact (peG t).2.2.1.symm
    · exact (peG t).2.2.2.symm
  have hdsG : ∀ t, (A.cDs 4#3).val t = LayerChain.cDs (R (lInAt i) t).G.C := fun t => by
    rw [hc4.2.1, hlay, (l_ports_full i t).2.2.2.2.2.1, hRl]
  have hlnG : ∀ t, (A.cLen 4#3).val t = LayerChain.cLen (R (lInAt i) t).G.C := fun t => by
    rw [hc4.2.2.1, hlay, (l_ports_full i t).2.2.2.2.2.2.1, hRl]
  have aqG := arb_quiet A hA 4#3 hsr _ _ _ hrG hPG (fun t => (port_steps (lInAt i) t).2.1)
  have peK := fun t => port_eq (tInt x) busy F 5#3 i.pInReady i.pOutValid i.pDone i.pOutByte hp5 t
  have hrK : ∀ t, (A.req 5#3).val t = kReq (R (lInAt i) t).K := fun t => by
    rw [hRl]; show (A.req 5#3).val t = _; rw [hc5.1, hlay]; exact (l_ports_state i t).2.2.1
  have hPK : cPort A 5#3 = kPort (R (lInAt i)) (lInAt i) := by
    show _ = Port.mk _ _ _ _ _ _ _
    unfold cPort
    congr 1 <;> funext t
    · show (A.cInValid 5#3).val t = wpl_inValidS (R (lInAt i) t).K
      rw [hc5.2.2.2.1, hlay, (l_ports_full i t).2.2.2.2.2.2.2.2.2.2.2.2.1, hRl]
    · show (A.cInByte 5#3).val t = wpl_theByte (R (lInAt i) t).K
      rw [hc5.2.2.2.2.1, hlay, (l_ports_full i t).2.2.2.2.2.2.2.2.2.2.2.2.2.1, hRl]
    · show (A.cInLast 5#3).val t = wpl_inLastS (R (lInAt i) t).K
      rw [hc5.2.2.2.2.2, hlay, (l_ports_full i t).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hRl]
    · exact (peK t).1.symm
    · exact (peK t).2.1.symm
    · exact (peK t).2.2.1.symm
    · exact (peK t).2.2.2.symm
  have hdsK : ∀ t, (A.cDs 5#3).val t = LayerChain.cDs (R (lInAt i) t).K.C := fun t => by
    rw [hc5.2.1, hlay, (l_ports_full i t).2.2.2.2.2.2.2.2.2.2.1, hRl]
  have hlnK : ∀ t, (A.cLen 5#3).val t = LayerChain.cLen (R (lInAt i) t).K.C := fun t => by
    rw [hc5.2.2.1, hlay, (l_ports_full i t).2.2.2.2.2.2.2.2.2.2.2.1, hRl]
  have aqK := arb_quiet A hA 5#3 hsr _ _ _ hrK hPK (fun t => (port_steps (lInAt i) t).2.2.1)
  have peN := fun t => port_eq (tInt x) busy F 6#3 i.lInReady i.lOutValid i.lDone i.lOutByte hp6 t
  have hrN : ∀ t, (A.req 6#3).val t = lReq (R (lInAt i) t) := fun t => by
    rw [hRl]; show (A.req 6#3).val t = _; rw [hc6.1, hlay]; exact (l_ports_state i t).2.2.2
  have hPN : cPort A 6#3 = nPort (R (lInAt i)) (lInAt i) := by
    show _ = Port.mk _ _ _ _ _ _ _
    unfold cPort
    congr 1 <;> funext t
    · show (A.cInValid 6#3).val t = ll_inValidS (R (lInAt i) t)
      rw [hc6.2.2.2.1, hlay, (l_ports_full i t).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hRl]
    · show (A.cInByte 6#3).val t = ll_theByte (R (lInAt i) t)
      rw [hc6.2.2.2.2.1, hlay, (l_ports_full i t).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hRl]
    · show (A.cInLast 6#3).val t = ll_inLastS (R (lInAt i) t)
      rw [hc6.2.2.2.2.2, hlay, (l_ports_full i t).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2, hRl]
    · exact (peN t).1.symm
    · exact (peN t).2.1.symm
    · exact (peN t).2.2.1.symm
    · exact (peN t).2.2.2.symm
  have hdsN : ∀ t, (A.cDs 6#3).val t = LayerChain.cDs (R (lInAt i) t).C := fun t => by
    rw [hc6.2.1, hlay, (l_ports_full i t).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hRl]
  have hlnN : ∀ t, (A.cLen 6#3).val t = LayerChain.cLen (R (lInAt i) t).C := fun t => by
    rw [hc6.2.2.1, hlay, (l_ports_full i t).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hRl]
  have aqN := arb_quiet A hA 6#3 hsr _ _ _ hrN hPN (fun t => (port_steps (lInAt i) t).2.2.2)
  have quiet : ∀ t, LQuietOV (R (lInAt i) t) (lInAt i t) := fun t =>
    ⟨aqE.2.2 t, aqG.2.2 t, aqK.2.2 t, aqN.2.2 t⟩
  have inv := l_inv2_run (lInAt i) (fun t => quiet_of _ _ (quiet t))
  have laq := fun t => port_laq _ (inv t).1
  refine ⟨quiet, ?_, ?_, ?_, ?_⟩
  · exact arb_win A hA hS hO 3#3 hsr _ _ _ _ _ hrE hPE hdsE hlnE (fun t => (port_steps (lInAt i) t).1)
      (fun t => (port_ds (lInAt i) t).1) (fun t => (laq t).1)
  · exact arb_win A hA hS hO 4#3 hsr _ _ _ _ _ hrG hPG hdsG hlnG (fun t => (port_steps (lInAt i) t).2.1)
      (fun t => (port_ds (lInAt i) t).2.1) (fun t => (laq t).2.1)
  · exact arb_win A hA hS hO 5#3 hsr _ _ _ _ _ hrK hPK hdsK hlnK (fun t => (port_steps (lInAt i) t).2.2.1)
      (fun t => (port_ds (lInAt i) t).2.2.1) (fun t => (laq t).2.2.1)
  · exact arb_win A hA hS hO 6#3 hsr _ _ _ _ _ hrN hPN hdsN hlnN (fun t => (port_steps (lInAt i) t).2.2.2)
      (fun t => (port_ds (lInAt i) t).2.2.2) (fun t => (laq t).2.2.2)

open Sparkle.IP.PQC.Proof.SpArbiterTop Sparkle.IP.PQC.Proof.SpArbiterTopArb in
/-- `top_layer_runOK_of` for the layer instance's input record read from `top_units`. -/
theorem top_layer_runOK (x : TIn dom) (busy : Nat → Bool)
    (F : BitVec 8 → BitVec 16 → List (BitVec 8 × Bool) → List (BitVec 8))
    (hS : (tArb (tInt x) busy F).S.OK) (hO : SvcOrdered (tArb (tInt x) busy F).S) :
    ∃ i : LIn dom, (tInt x).lay = lU i ∧ LRunOK (lInAt i) F := by
  obtain ⟨-, -, -, -, ⟨a, b, c, d, e, f, g, h, i0, j, k, r1, o1, b1, d1, r2, o2, b2, d2, r3, o3, b3, d3, r4, o4, b4, d4,
    hlay, hp3, hp4, hp5, hp6⟩⟩ := top_units x
  let i : LIn dom := ⟨a, b, c, d, e, f, g, h, i0, j, k, r1, o1, b1, d1, r2, o2, b2, d2, r3, o3, b3, d3, r4, o4, b4, d4⟩
  exact ⟨i, hlay, top_layer_runOK_of x busy F hS hO i hlay hp3 hp4 hp5 hp6⟩

/-- THE CHAIN FOR ANY LAYER RUN WITH THE RUN CONTRACT (in the top: `lInAt i` for an input record `i` of the layer
    instance with `top_layer_runOK_of`), against any dedicated configuration, with the idle command sequences
    compared only up to the target completions (`LCmdPre x1 (lInAt i) (d1 + 1) (d2 + 1)`). -/
theorem top_layer_chain_of (i : LIn dom) (F : BitVec 8 → BitVec 16 → List (BitVec 8 × Bool) → List (BitVec 8))
    (hok2 : LRunOK (lInAt i) F) :
    ∀ (x1 : Nat → LInV) (SE SG SK SN : Svc dom), SE.OK → SG.OK → SK.OK → SN.OK →
      SvcOrdered SE → SvcOrdered SG → SvcOrdered SK → SvcOrdered SN → LDedWired x1 SE SG SK SN →
      SE.F = F → SG.F = F → SK.F = F → SN.F = F →
      ∀ d1 d2, LCmdPre x1 (lInAt i) (d1 + 1) (d2 + 1) →
      lDn (x1 d1) = true → lDn (lInAt i d2) = true → lnd x1 d1 = lnd (lInAt i) d2 →
      LKAgree x1 (lInAt i) d1 d2 →
        LSim (R x1 (d1 + 1)) (lState i (d2 + 1)) ∧ tagOf (x1 d1) = tagOf (lInAt i d2) ∧
        lobs x1 (d1 + 1) = lobs (lInAt i) (d2 + 1) ∧ lncap x1 (d1 + 1) = lncap (lInAt i) (d2 + 1) := by
  intro x1 SE SG SK SN hE hG hK hN oE oG oK oN hW fE fG fK fN d1 d2 hext hd1 hd2 hn hka
  have hok1 : LRunOK x1 F := fE ▸ l_ded_runOK x1 SE SG SK SN hE hG hK hN oE oG oK oN hW (fG.trans fE.symm)
    (fK.trans fE.symm) (fN.trans fE.symm)
  obtain ⟨h1, -, h2, h3, h4⟩ :=
    l_chain_loc x1 (lInAt i) F hok1 hok2 (d1 + 1) (d2 + 1) hext d1 d2 (by omega) (by omega) hd1 hd2 hn hka
  have hRl : R (lInAt i) (d2 + 1) = lState i (d2 + 1) := l_R i (d2 + 1)
  rw [hRl] at h1
  exact ⟨h1, h2, h3, h4⟩

open Sparkle.IP.PQC.Proof.SpArbiterTop Sparkle.IP.PQC.Proof.SpArbiterTopArb in
/-- THE HT LAYER IN THE TOP vs THE DEDICATED CONFIGURATION, COMPLETION AFTER COMPLETION (see the header). -/
theorem top_layer_chain (x : TIn dom) (busy : Nat → Bool)
    (F : BitVec 8 → BitVec 16 → List (BitVec 8 × Bool) → List (BitVec 8))
    (hS : (tArb (tInt x) busy F).S.OK) (hO : SvcOrdered (tArb (tInt x) busy F).S) :
    ∃ i : LIn dom, (tInt x).lay = lU i ∧
    ∀ (x1 : Nat → LInV) (SE SG SK SN : Svc dom), SE.OK → SG.OK → SK.OK → SN.OK →
      SvcOrdered SE → SvcOrdered SG → SvcOrdered SK → SvcOrdered SN → LDedWired x1 SE SG SK SN →
      SE.F = F → SG.F = F → SK.F = F → SN.F = F →
      (∀ T1 T2, lcmds x1 T1 <+: lcmds (lInAt i) T2 ∨ lcmds (lInAt i) T2 <+: lcmds x1 T1) →
      ∀ d1 d2, lDn (x1 d1) = true → lDn (lInAt i d2) = true → lnd x1 d1 = lnd (lInAt i) d2 →
      LKAgree x1 (lInAt i) d1 d2 →
        LSim (R x1 (d1 + 1)) (lState i (d2 + 1)) ∧ tagOf (x1 d1) = tagOf (lInAt i d2) ∧
        lobs x1 (d1 + 1) = lobs (lInAt i) (d2 + 1) ∧ lncap x1 (d1 + 1) = lncap (lInAt i) (d2 + 1) := by
  obtain ⟨i, hlay, hok2⟩ := top_layer_runOK x busy F hS hO
  refine ⟨i, hlay, fun x1 SE SG SK SN hE hG hK hN oE oG oK oN hW fE fG fK fN hext d1 d2 hd1 hd2 hn hka => ?_⟩
  have hok1 : LRunOK x1 F := fE ▸ l_ded_runOK x1 SE SG SK SN hE hG hK hN oE oG oK oN hW (fG.trans fE.symm)
    (fK.trans fE.symm) (fN.trans fE.symm)
  obtain ⟨h1, -, h2, h3, h4⟩ := l_chain x1 (lInAt i) F hok1 hok2 hext d1 d2 hd1 hd2 hn hka
  have hRl : R (lInAt i) (d2 + 1) = lState i (d2 + 1) := l_R i (d2 + 1)
  rw [hRl] at h1
  exact ⟨h1, h2, h3, h4⟩

end Sparkle.IP.PQC.Proof.TopLayerChain

#print axioms Sparkle.IP.PQC.Proof.TopLayerChain.ded_quiet
#print axioms Sparkle.IP.PQC.Proof.TopLayerChain.ded_win
#print axioms Sparkle.IP.PQC.Proof.TopLayerChain.arb_quiet
#print axioms Sparkle.IP.PQC.Proof.TopLayerChain.arb_win
#print axioms Sparkle.IP.PQC.Proof.TopLayerChain.l_ded_runOK
#print axioms Sparkle.IP.PQC.Proof.TopLayerChain.l_ports_full
#print axioms Sparkle.IP.PQC.Proof.TopLayerChain.top_layer_runOK_of
#print axioms Sparkle.IP.PQC.Proof.TopLayerChain.top_layer_runOK
#print axioms Sparkle.IP.PQC.Proof.TopLayerChain.top_layer_chain_of
#print axioms Sparkle.IP.PQC.Proof.TopLayerChain.top_layer_chain
