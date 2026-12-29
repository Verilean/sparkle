/-
  IP.PQC.Proof.LayerChain — the HT layer's whole run, completion after completion, over the UNION of its four sponge
  ports (notes section 15.10.2 item 3), the analogue of KeygenChain / ForsChain for a unit with four ports.

  Two runs of the layer from reset (inputs `x1`, `x2`), each with the run contract `LRunOK` (every port quiet while
  its adapter does not request; every request window of every port, from the cycle after its launch to its first
  `done`, a `ClientOK` window, the same `F`) and the same idle commands (`lcmds`, prefix-compatible). The keygen read
  obligation is PER CAPTURE and only up to the target: `LKAgree x1 x2 D1 D2` = at the `k`-th capture cycle (`lCap`,
  counted by `lncap`) of each run before `D1` / `D2`, the same read address gives the same captured `kRdData`. No
  address -> word function fixed for all time is assumed (with re-keygen the word at an address changes between keys;
  each pair of corresponding captures may read its own key generation); the single-key form `LKRd x kw` implies it
  (`lkagree_of_kw`). Completions are counted over the union of the four ports (`ltags`: the port tag of every `done`;
  by `l_excl` and `LQuiet` at most one port completes at a cycle). `l_chain`: for every `n`, if `LKAgree` holds up to
  the two `n`-th completions, after them the two states are `LSim`, the completion's port tag is the same (DERIVED:
  `LSim` at the previous completion fixes which port the layer launches next), and up to there the two runs made the
  same requests (`ds` / `len` latched at each launch) on every port, had the same pairs accepted and received the same
  bytes on every port, presented the same idle commands and made the same number of captures (the induction carries
  the capture count, so the `k`-th captures of the two runs are paired). Scope: completions of the same rank are
  compared; command sequences need only be prefix-compatible; no liveness is claimed. Phase facts used by the result
  (LayerResult): `done_wait` (a completion comes in a wait state), `l_wait_next` (a wait state never steps into
  `IDLE`).
-/
import IP.PQC.Proof.LayerWin
import IP.PQC.Proof.LayerKRead
import IP.PQC.Proof.DigestChain

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Sparkle.IP.PQC.Proof.LayerChain

open Sparkle.Core
open Sparkle.IP.PQC.Proof.WencLink Sparkle.IP.PQC.Proof.WsgnLink Sparkle.IP.PQC.Proof.WpkLink Sparkle.IP.PQC.Proof.LayerLink
open Sparkle.IP.PQC.Proof.WencSplit Sparkle.IP.PQC.Proof.WsgnSplit Sparkle.IP.PQC.Proof.WpkSplit Sparkle.IP.PQC.Proof.LayerSplit
open Sparkle.IP.PQC.Proof.LayerPhi Sparkle.IP.PQC.Proof.LayerInv Sparkle.IP.PQC.Proof.LayerSimSub
open Sparkle.IP.PQC.Proof.LayerSim Sparkle.IP.PQC.Proof.LayerHold Sparkle.IP.PQC.Proof.LayerWin
open Sparkle.IP.PQC.Proof.ClientContract
open Sparkle.IP.PQC.Proof.WencWin (eWait)
open Sparkle.IP.PQC.Proof.WsgnWin (gWait GLat)
open Sparkle.IP.PQC.Proof.WpkWin (pWait PLat)
open Sparkle.IP.PQC.Proof.LayerNodeWin (ndWait)
open Sparkle.IP.PQC.Proof.LayerKRead (lCap)
open Sparkle.IP.PQC.Proof.SpArbiter (acc acc_succ acc_nil)
open Sparkle.IP.PQC.Proof.Stutter (run acc_append)
open Sparkle.IP.PQC.Proof.DigestModel (acc_step prefix_last)
open Sparkle.IP.PQC.Proof.DigestStep (vmux band_def bor_def bnot_def)
open scoped Sparkle.IP.PQC.Proof.DigestStep
open Sparkle.IP.PQC.Proof.SpArbiterBridge (clNext CS)

/-- The layer's run on inputs `x`. -/
abbrev R (x : Nat → LInV) (t : Nat) : LSt := run lP lS0 x t

/-- The four ports: 3 encoding, 4 sign, 5 public key, 6 the node hash. -/
inductive LTag | e | g | k | n
  deriving DecidableEq

/-- A completion on one of the four ports. -/
def lDn (y : LInV) : Bool := y.eDone || y.sDone || y.pDone || y.lDone
def tagOf (y : LInV) : LTag := if y.eDone then .e else if y.sDone then .g else if y.pDone then .k else .n

/-- Launches (each port's adapter `start`). -/
def eL (s : LSt) : Bool := wer_launchR s.E
def gL (s : LSt) : Bool := wsr_launchR s.G && wsl_isHash s.G
def kL (s : LSt) : Bool := wpr_launchR s.K && wpl_isHash s.K
def nL (s : LSt) : Bool := lr_launchR s

def cDs (c : HList CS) : BitVec 8 := c.2.1
def cLen (c : HList CS) : BitVec 16 := c.2.2.1

/-- An idle command (as the layer reads it). -/
def lIsCmd (s : LSt) (y : LInV) : Bool := (lxn s y).start || (lxn s y).loadEn || (lxn s y).mLoadEn

def ltags (x : Nat → LInV) (T : Nat) : List LTag := acc (fun t => lDn (x t)) (fun t => tagOf (x t)) 0 T
def lcmds (x : Nat → LInV) (T : Nat) : List LInV := acc (fun t => lIsCmd (R x t) (x t)) (fun t => lxn (R x t) (x t)) 0 T
def reqsE (x : Nat → LInV) (T : Nat) : List (BitVec 8 × BitVec 16) :=
  acc (fun t => eL (R x t)) (fun t => (cDs (R x (t + 1)).E.C, cLen (R x (t + 1)).E.C)) 0 T
def reqsG (x : Nat → LInV) (T : Nat) : List (BitVec 8 × BitVec 16) :=
  acc (fun t => gL (R x t)) (fun t => (cDs (R x (t + 1)).G.C, cLen (R x (t + 1)).G.C)) 0 T
def reqsK (x : Nat → LInV) (T : Nat) : List (BitVec 8 × BitVec 16) :=
  acc (fun t => kL (R x t)) (fun t => (cDs (R x (t + 1)).K.C, cLen (R x (t + 1)).K.C)) 0 T
def reqsN (x : Nat → LInV) (T : Nat) : List (BitVec 8 × BitVec 16) :=
  acc (fun t => nL (R x t)) (fun t => (cDs (R x (t + 1)).C, cLen (R x (t + 1)).C)) 0 T

/-- What a run shows on its ports and command inputs up to a cycle. -/
structure LObs where
  ie : List (BitVec 8 × Bool)
  oe : List (BitVec 8)
  re : List (BitVec 8 × BitVec 16)
  ig : List (BitVec 8 × Bool)
  og : List (BitVec 8)
  rg : List (BitVec 8 × BitVec 16)
  ik : List (BitVec 8 × Bool)
  ok : List (BitVec 8)
  rk : List (BitVec 8 × BitVec 16)
  i6 : List (BitVec 8 × Bool)
  o6 : List (BitVec 8)
  r6 : List (BitVec 8 × BitVec 16)
  tg : List LTag
  cm : List LInV

def lobs (x : Nat → LInV) (T : Nat) : LObs :=
  ⟨(ePort (R x) x).ins 0 T, (ePort (R x) x).outs 0 T, reqsE x T, (gPort (R x) x).ins 0 T, (gPort (R x) x).outs 0 T,
   reqsG x T, (kPort (R x) x).ins 0 T, (kPort (R x) x).outs 0 T, reqsK x T, (nPort (R x) x).ins 0 T,
   (nPort (R x) x).outs 0 T, reqsN x T, ltags x T, lcmds x T⟩

/-- Each port gives an output byte or `done` only while its adapter requests. -/
def LQuietOV (s : LSt) (y : LInV) : Prop :=
  (eReq s.E = false → y.eOutValid = false ∧ y.eDone = false) ∧
  (gReq s.G = false → y.sOutValid = false ∧ y.sDone = false) ∧
  (kReq s.K = false → y.pOutValid = false ∧ y.pDone = false) ∧
  (lReq s = false → y.lOutValid = false ∧ y.lDone = false)

theorem quiet_of (s : LSt) (y : LInV) (h : LQuietOV s y) : LQuiet s y :=
  ⟨fun r => (h.1 r).2, fun r => (h.2.1 r).2, fun r => (h.2.2.1 r).2, fun r => (h.2.2.2 r).2⟩

/-- The run contract of the layer's four ports (the common contract of both environments, per run). -/
structure LRunOK (x : Nat → LInV) (F : BitVec 8 → BitVec 16 → List (BitVec 8 × Bool) → List (BitVec 8)) : Prop where
  quiet : ∀ t, LQuietOV (R x t) (x t)
  winE : ∀ L d, eL (R x L) = true → L + 1 ≤ d → (x d).eDone = true →
    (∀ u, L + 1 ≤ u → u < d → (x u).eDone = false) →
    ClientOK (ePort (R x) x) F (cDs (R x (L + 1)).E.C) (cLen (R x (L + 1)).E.C) (L + 1) d
  winG : ∀ L d, gL (R x L) = true → L + 1 ≤ d → (x d).sDone = true →
    (∀ u, L + 1 ≤ u → u < d → (x u).sDone = false) →
    ClientOK (gPort (R x) x) F (cDs (R x (L + 1)).G.C) (cLen (R x (L + 1)).G.C) (L + 1) d
  winK : ∀ L d, kL (R x L) = true → L + 1 ≤ d → (x d).pDone = true →
    (∀ u, L + 1 ≤ u → u < d → (x u).pDone = false) →
    ClientOK (kPort (R x) x) F (cDs (R x (L + 1)).K.C) (cLen (R x (L + 1)).K.C) (L + 1) d
  winN : ∀ L d, nL (R x L) = true → L + 1 ≤ d → (x d).lDone = true →
    (∀ u, L + 1 ≤ u → u < d → (x u).lDone = false) →
    ClientOK (nPort (R x) x) F (cDs (R x (L + 1)).C) (cLen (R x (L + 1)).C) (L + 1) d

-- A capture cycle (`lCap`, LayerKRead): the layer latches `kRdData` (`T_RD` / `R_RD` with `kphR = 3`).

/-- The keygen read address registers. -/
def lKAddr (s : LSt) : BitVec 5 × BitVec 10 × BitVec 5 := (lr_kLvR s, lr_kIxR s, lr_kBR s)

/-- The number of captures before cycle `T`. -/
def lncap (x : Nat → LInV) : Nat → Nat
  | 0 => 0
  | t + 1 => lncap x t + (if lCap (R x t) then 1 else 0)

theorem lncap_succ (x : Nat → LInV) (t : Nat) : lncap x (t + 1) = lncap x t + (if lCap (R x t) then 1 else 0) := rfl

/-- THE KEYGEN READ OBLIGATION, PER CAPTURE, up to the cycles `D1` / `D2` (exclusive): at the `k`-th capture of each
    run before `D1` / `D2`, if the two runs present the same read address, they capture the same word. Nothing is
    required of captures at or after `D1` / `D2`, and no fixed address -> word function is assumed (with re-keygen the
    word at an address changes between keys; each pair of corresponding captures may read its own key generation). -/
def LKAgree (x1 x2 : Nat → LInV) (D1 D2 : Nat) : Prop :=
  ∀ t1 t2, t1 < D1 → t2 < D2 → lCap (R x1 t1) = true → lCap (R x2 t2) = true → lncap x1 t1 = lncap x2 t2 →
    lKAddr (R x1 t1) = lKAddr (R x2 t2) → (x1 t1).kRdData = (x2 t2).kRdData

theorem lkagree_mono {x1 x2 : Nat → LInV} {D1 D2 D1' D2' : Nat} (h : LKAgree x1 x2 D1 D2) (h1 : D1' ≤ D1)
    (h2 : D2' ≤ D2) : LKAgree x1 x2 D1' D2' :=
  fun t1 t2 a b => h t1 t2 (by omega) (by omega)

/-- The single-key special case: a fixed word source `kw` (address -> word) at every capture of a run. -/
def LKRd (x : Nat → LInV) (kw : BitVec 5 → BitVec 10 → BitVec 5 → BitVec 8) : Prop :=
  ∀ t, lCap (R x t) = true → (x t).kRdData = kw (lr_kLvR (R x t)) (lr_kIxR (R x t)) (lr_kBR (R x t))

/-- Within one key generation (the same `kw` in both runs) the per-capture obligation holds for any bounds. -/
theorem lkagree_of_kw (x1 x2 : Nat → LInV) (kw : BitVec 5 → BitVec 10 → BitVec 5 → BitVec 8) (h1 : LKRd x1 kw)
    (h2 : LKRd x2 kw) (D1 D2 : Nat) : LKAgree x1 x2 D1 D2 := by
  intro t1 t2 _ _ c1 c2 _ ha
  simp only [lKAddr, Prod.mk.injEq] at ha
  rw [h1 t1 c1, h2 t2 c2, ha.1, ha.2.1, ha.2.2]

/-- No port requests. -/
def LNoReq (s : LSt) : Prop := eReq s.E = false ∧ gReq s.G = false ∧ kReq s.K = false ∧ lReq s = false

/-! ## Captures and phases -/

theorem lcap_wait (s : LSt) (h : lWait s) : lCap s = false := by
  rcases h with h | h | h | h <;> simp [lCap, ll_isT_RD, ll_isR_RD, h]

theorem lcap_idle (s : LSt) (h : lr_stR s = 0#5) : lCap s = false := by
  simp [lCap, ll_isT_RD, ll_isR_RD, h]

theorem lcap_sim {s s' : LSt} (h : LSim s s') : lCap s = lCap s' := by
  by_cases h0 : lr_stR s = 0#5
  · rw [lcap_idle s h0, lcap_idle s' (by rw [← lsim_st h]; exact h0)]
  · simp only [lCap, ll_isT_RD, ll_isR_RD, ll_kCap, lr_stR, lr_kphR, lsim_L h h0]

theorem lkaddr_sim {s s' : LSt} (h : LSim s s') (h0 : lr_stR s ≠ 0#5) : lKAddr s = lKAddr s' := by
  simp only [lKAddr, lr_kLvR, lr_kIxR, lr_kBR, lsim_L h h0]

/-- No capture in a window of wait states. -/
theorem lncap_win (x : Nat → LInV) (w d : Nat) (hle : w ≤ d) (h : ∀ u, w ≤ u → u ≤ d → lWait (R x u)) :
    lncap x (d + 1) = lncap x w :=
  along (lncap x) w d hle (fun t a b => by rw [lncap_succ, lcap_wait _ (h t a b)]; rfl)

/-- The step out of a wait state never enters `IDLE` (E_W -> E_W / D_LD / FAIL, S_W -> S_W / CP_C, L_W -> L_W / EV,
    ND_W -> ND_W / EV; read in the transcription of `stR`). -/
theorem l_wait_next (s : LSt) (x : LInV) (h : lWait s) : lr_stR (lP s x) ≠ 0#5 := by
  show ln_stR s x ≠ 0#5
  rcases h with h | h | h | h <;>
  simp [ln_stR, ll_isIDLE, ll_isE_LD, ll_isE_ST, ll_isE_W, ll_isD_LD, ll_isS_ST, ll_isS_W, ll_isCP_C, ll_isCP_M,
    ll_isL_ST, ll_isL_W, ll_isEV, ll_isPW, ll_isEV2, ll_isND_L, ll_isND_W, ll_isT_NX, ll_isT_RD, ll_isR_NX, ll_isR_RD,
    ll_isFE, ll_isFAIL, ll_isPUSH, ll_isPOP, h, vmux, band_def] <;>
  (repeat' split) <;> decide

theorem req_of_dn {r d : Bool} (q : r = false → d = false) (h : d = true) : r = true := by
  cases r
  · rw [q rfl] at h; exact absurd h (by decide)
  · rfl

/-- At a completion the layer is in a wait state (the completing port requests, `LQuietOV`, and a request pins the
    layer to that port's wait state, `LInv`). -/
theorem done_wait (s : LSt) (y : LInV) (hI : LInv s) (hq : LQuietOV s y) (hd : lDn y = true) : lWait s := by
  obtain ⟨q1, q2, q3, q4⟩ := hq
  simp only [lDn, Bool.or_eq_true] at hd
  rcases hd with ((h | h) | h) | h
  · exact Or.inl (e_busy s hI (req_of_dn (fun r => (q1 r).2) h))
  · exact Or.inr (Or.inl (g_busy s hI (req_of_dn (fun r => (q2 r).2) h)))
  · exact Or.inr (Or.inr (Or.inl (k_busy s hI (req_of_dn (fun r => (q3 r).2) h))))
  · exact Or.inr (Or.inr (Or.inr (l_busy s hI (req_of_dn (fun r => (q4 r).2) h))))

/-! ## Generic list facts -/

theorem acc_quiet {α : Type} (p : Nat → Bool) (v : Nat → α) (t : Nat) (h : p t = false) :
    acc p v 0 (t + 1) = acc p v 0 t := by
  rw [acc_step, h]; simp

theorem acc_win {α : Type} (p : Nat → Bool) (v : Nat → α) (w d : Nat) (hle : w ≤ d + 1) :
    acc p v 0 (d + 1) = acc p v 0 w ++ acc p v w (d + 1 - w) := by
  have := acc_append p v 0 w (d + 1 - w)
  rw [Nat.zero_add, Nat.add_sub_cancel' hle] at this; exact this

theorem acc_win_nil {α : Type} (p : Nat → Bool) (v : Nat → α) (w d : Nat) (hle : w ≤ d + 1)
    (h : ∀ u, w ≤ u → u ≤ d → p u = false) : acc p v 0 (d + 1) = acc p v 0 w := by
  rw [acc_win p v w d hle, acc_nil p v w _ (fun k hk => h (w + k) (by omega) (by omega))]; simp

theorem acc_win_last {α : Type} (p : Nat → Bool) (v : Nat → α) (w d : Nat) (hle : w ≤ d)
    (h : ∀ u, w ≤ u → u < d → p u = false) (hd : p d = true) : acc p v 0 (d + 1) = acc p v 0 w ++ [v d] := by
  rw [acc_step]
  simp only [hd, ite_true]
  congr 1
  rcases Nat.eq_or_lt_of_le hle with h' | h'
  · subst h'; rfl
  · have := acc_win_nil p v w (d - 1) (by omega) (fun u a b => h u a (by omega))
    rwa [show d - 1 + 1 = d by omega] at this


/-! ## `LSim` is an equivalence on reachable states; what it fixes -/

theorem lz_vR (L : HList Sparkle.IP.PQC.Proof.LayerStep.lS) : lg_vR (lZ L) = lg_vR L := by
  by_cases h : lg_stR L = 0#5 <;> simp only [lZ, h, ↓reduceIte] <;> rfl
theorem lz_launchR (L : HList Sparkle.IP.PQC.Proof.LayerStep.lS) : lg_launchR (lZ L) = lg_launchR L := by
  by_cases h : lg_stR L = 0#5 <;> simp only [lZ, h, ↓reduceIte] <;> rfl
theorem lz_opRunR (L : HList Sparkle.IP.PQC.Proof.LayerStep.lS) : lg_opRunR (lZ L) = lg_opRunR L := by
  by_cases h : lg_stR L = 0#5 <;> simp only [lZ, h, ↓reduceIte] <;> rfl

theorem lsim_vR {s s' : LSt} (h : LSim s s') : lr_vR s = lr_vR s' :=
  (lz_vR s.L).symm.trans ((congrArg lg_vR h.L).trans (lz_vR s'.L))
theorem lsim_launchR {s s' : LSt} (h : LSim s s') : lr_launchR s = lr_launchR s' :=
  (lz_launchR s.L).symm.trans ((congrArg lg_launchR h.L).trans (lz_launchR s'.L))

theorem lsim_symm {s s' : LSt} (h : LSim s s') : LSim s' s := by
  have hst := lsim_st h
  refine ⟨h.L.symm, h.C.symm, h.M.symm, fun hp => (h.D (hst ▸ hp)).symm, h.E.symm, h.G.symm, fun hc => ?_,
    h.K.symm, fun hc => (h.KD (by rw [pi_copy h.K]; exact hc)).symm⟩
  exact (h.GD (by rw [gi_copy h.G, lsim_vR h]; exact hc)).symm

theorem lsim_trans {a b c : LSt} (h1 : LSim a b) (h2 : LSim b c) : LSim a c := by
  have hst := lsim_st h1
  refine ⟨h1.L.trans h2.L, h1.C.trans h2.C, h1.M.trans h2.M, fun hp => (h1.D hp).trans (h2.D (hst ▸ hp)),
    h1.E.trans h2.E, h1.G.trans h2.G, fun hc => (h1.GD hc).trans (h2.GD ?_), h1.K.trans h2.K,
    fun hc => (h1.KD hc).trans (h2.KD (by rw [← pi_copy h1.K]; exact hc))⟩
  rw [← gi_copy h1.G, ← lsim_vR h1]; exact hc

theorem gi_C {a b : WSSt} (h : gI a = gI b) : a.C = b.C := gi_reg WSSt.C (fun u => gfr_eq WSSt.C (fun _ => rfl) u) h
theorem pi_C {a b : WPSt} (h : pI a = pI b) : a.C = b.C := pi_reg WPSt.C (fun u => pfr_eq WPSt.C (fun _ => rfl) u) h
theorem gi_la {a b : WSSt} (h : gI a = gI b) :
    (wsr_launchR a && wsl_isHash a) = (wsr_launchR b && wsl_isHash b) :=
  gi_reg (fun u => wsr_launchR u && wsl_isHash u) (fun u => gfr_eq (fun u => wsr_launchR u && wsl_isHash u)
    (fun _ => rfl) u) h
theorem pi_la {a b : WPSt} (h : pI a = pI b) :
    (wpr_launchR a && wpl_isHash a) = (wpr_launchR b && wpl_isHash b) :=
  pi_reg (fun u => wpr_launchR u && wpl_isHash u) (fun u => pfr_eq (fun u => wpr_launchR u && wpl_isHash u)
    (fun _ => rfl) u) h

theorem lsim_noreq {s s' : LSt} (h : LSim s s') (hn : LNoReq s) : LNoReq s' := by
  obtain ⟨h1, h2, h3, h4⟩ := hn
  refine ⟨?_, ?_, ?_, ?_⟩
  · show s'.E.C.1 = false; rw [← h.E]; exact h1
  · show s'.G.C.1 = false; rw [← gi_C h.G]; exact h2
  · show s'.K.C.1 = false; rw [← pi_C h.K]; exact h3
  · show s'.C.1 = false; rw [← h.C]; exact h4

theorem lsim_launch {s s' : LSt} (h : LSim s s') : eL s = eL s' ∧ gL s = gL s' ∧ kL s = kL s' ∧ nL s = nL s' :=
  ⟨by simp only [eL, h.E], gi_la h.G, pi_la h.K, lsim_launchR h⟩

/-- Without a request no port offers a byte. -/
theorem noreq_inV (s : LSt) (hI : LInv s) (hn : LNoReq s) :
    wel_inValidS s.E = false ∧ wsl_inValidS s.G = false ∧ wpl_inValidS s.K = false ∧ ll_inValidS s = false := by
  obtain ⟨h1, h2, h3, h4⟩ := hn
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hI.E.req] at h1; simp [wel_inValidS, h1]
  · rw [hI.G.req] at h2; simp only [wsl_inValidS, band_def]; rw [h2]; rfl
  · rw [hI.K.req] at h3; simp only [wpl_inValidS, band_def]; rw [h3]; rfl
  · rw [hI.req] at h4; simp [ll_inValidS, h4]

/-- The inputs as the layer reads them while no port requests and every port is quiet. -/
def lxnQ (s : LSt) (y : LInV) : LInV :=
  ⟨ll_isIDLE s && y.start, ll_isIDLE s && y.loadEn, vmux (ll_isIDLE s) y.loadData 0#8,
   ll_isIDLE s && y.mLoadEn, vmux (ll_isIDLE s) y.layerIn 0#8, vmux (ll_isIDLE s) y.treeIn 0#64,
   vmux (ll_isIDLE s) y.leafIn 0#32, vmux (ll_isIDLE s) y.hIn 0#5, vmux (ll_isIDLE s) y.attemptCap 0#33, 0#11,
   vmux ((ll_isT_RD s || ll_isR_RD s) && ll_kCap s) y.kRdData 0#8,
   false, false, 0#8, false, false, false, 0#8, false, false, false, 0#8, false, false, false, 0#8, false⟩

theorem lxn_quiet (s : LSt) (y : LInV) (hI : LInv s) (hn : LNoReq s) (hq : LQuietOV s y) : lxn s y = lxnQ s y := by
  obtain ⟨i1, i2, i3, i4⟩ := noreq_inV s hI hn
  obtain ⟨q1, q2, q3, q4⟩ := hq
  obtain ⟨o1, d1⟩ := q1 hn.1
  obtain ⟨o2, d2⟩ := q2 hn.2.1
  obtain ⟨o3, d3⟩ := q3 hn.2.2.1
  obtain ⟨o4, d4⟩ := q4 hn.2.2.2
  simp only [lxn, lxnQ, ll_capO, i1, i2, i3, i4, o1, o2, o3, o4, d1, d2, d3, d4, Bool.false_and, band_def, vmux,
    Bool.false_eq_true, ite_false]

/-- A launch-free step without a request keeps every port without a request. -/
theorem noreq_step (s : LSt) (y : LInV) (hn : LNoReq s) (hq : LQuietOV s y) (he : eL s = false) (hg : gL s = false)
    (hk : kL s = false) (hl : nL s = false) : LNoReq (lP s y) := by
  obtain ⟨d1, d2, d3, d4⟩ := quiet_of s y hq
  obtain ⟨h1, h2, h3, h4⟩ := hn
  refine ⟨?_, ?_, ?_, ?_⟩
  · show (clNext s.E.C (wer_launchR s.E) 1#8 20#16 (lEncU s y).dn).1 = false
    have : wer_launchR s.E = false := he
    simp only [clNext, this]; simp only [eReq] at h1; simp [h1]
  · show (clNext s.G.C (wsr_launchR s.G && wsq_isHash s.G (lSgnU s y)) _ _ (lSgnU s y).dn).1 = false
    have : (wsr_launchR s.G && wsq_isHash s.G (lSgnU s y)) = false := hg
    simp only [clNext, this]; simp only [gReq] at h2; simp [h2]
  · show (clNext s.K.C (wpr_launchR s.K && wpq_isHash s.K (lPkU s y)) _ _ (lPkU s y).dn).1 = false
    have : (wpr_launchR s.K && wpq_isHash s.K (lPkU s y)) = false := hk
    simp only [clNext, this]; simp only [kReq] at h3; simp [h3]
  · show (clNext s.C (lr_launchR s) 1#8 20#16 y.lDone).1 = false
    have : lr_launchR s = false := hl
    simp only [clNext, this]; simp only [lReq] at h4; simp [h4]


/-! ## Ports and lists, cycle by cycle -/

theorem run_inv (x : Nat → LInV) (F : BitVec 8 → BitVec 16 → List (BitVec 8 × Bool) → List (BitVec 8))
    (ok : LRunOK x F) : ∀ t, LInv (R x t) ∧ LInv2 (R x t) :=
  l_inv2_run x (fun t => quiet_of _ _ (ok.quiet t))

theorem pins_q (P : Port) (t : Nat) (h : P.inV t = false) : P.ins 0 (t + 1) = P.ins 0 t := by
  unfold Port.ins; exact acc_quiet _ _ t (by simp [h])
theorem pouts_q (P : Port) (t : Nat) (h : P.ov t = false) : P.outs 0 (t + 1) = P.outs 0 t := by
  unfold Port.outs; exact acc_quiet _ _ t h
theorem pins_w (P : Port) (w d : Nat) (hle : w ≤ d + 1) (h : ∀ u, w ≤ u → u ≤ d → P.inV u = false) :
    P.ins 0 (d + 1) = P.ins 0 w := by
  unfold Port.ins; exact acc_win_nil _ _ w d hle (fun u a b => by simp [h u a b])
theorem pouts_w (P : Port) (w d : Nat) (hle : w ≤ d + 1) (h : ∀ u, w ≤ u → u ≤ d → P.ov u = false) :
    P.outs 0 (d + 1) = P.outs 0 w := by
  unfold Port.outs; exact acc_win_nil _ _ w d hle h
theorem pins_split (P : Port) (w d : Nat) (hle : w ≤ d + 1) : P.ins 0 (d + 1) = P.ins 0 w ++ P.ins w (d + 1 - w) := by
  unfold Port.ins; exact acc_win _ _ w d hle
theorem pouts_split (P : Port) (w d : Nat) (hle : w ≤ d + 1) :
    P.outs 0 (d + 1) = P.outs 0 w ++ P.outs w (d + 1 - w) := by
  unfold Port.outs; exact acc_win _ _ w d hle

/-- In a wait state: the ports other than the waited-for one do not request or offer, nothing is launched there and
    the layer is not idle. -/
theorem wf (s : LSt) (y : LInV) (hI : LInv s) (hW : lWait s) :
    (lr_stR s ≠ 3#5 → eReq s.E = false ∧ wel_inValidS s.E = false ∧ eL s = false) ∧
    (lr_stR s ≠ 6#5 → gReq s.G = false ∧ wsl_inValidS s.G = false ∧ gL s = false) ∧
    (lr_stR s ≠ 10#5 → kReq s.K = false ∧ wpl_inValidS s.K = false ∧ kL s = false) ∧
    (lr_stR s ≠ 15#5 → lReq s = false ∧ ll_inValidS s = false ∧ nL s = false) ∧ ll_isIDLE s = false := by
  obtain ⟨-, -, -, -, -, -, -, i1, i2, i3, i4⟩ := l_wait_cmds s y hI hW
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, ?_⟩
  · have h0 := i1 h
    have hop : wer_opRunR s.E = false := by
      cases hx : wer_opRunR s.E
      · rfl
      · have := (hI.E.op hx).1; rw [h0] at this; exact absurd this (by decide)
    have hla : wer_launchR s.E = false := by
      cases hx : wer_launchR s.E
      · rfl
      · have := (hI.E.la hx).1; rw [h0] at this; exact absurd this (by decide)
    refine ⟨by rw [hI.E.req, hop], by simp [wel_inValidS, hop], hla⟩
  · have h0 := i2 h
    have hop := g_idle_op _ hI.G (by simp [wsl_isIDLE, h0])
    have hla : wsr_launchR s.G = false := by
      cases hx : wsr_launchR s.G
      · rfl
      · exact absurd h0 (g_w_noidle (hI.G.la hx).1)
    refine ⟨by rw [hI.G.req, hop]; rfl, by simp [wsl_inValidS, hop], by simp [gL, hla]⟩
  · have h0 := i3 h
    have hop := k_idle_op _ hI.K (by simp [wpl_isIDLE, h0])
    have hla : wpr_launchR s.K = false := by
      cases hx : wpr_launchR s.K
      · rfl
      · exact absurd h0 (k_w_noidle (hI.K.la hx).1)
    refine ⟨by rw [hI.K.req, hop]; rfl, by simp [wpl_inValidS, hop], by simp [kL, hla]⟩
  · obtain ⟨hla, hop⟩ := i4 h
    exact ⟨by rw [hI.req, hop], by simp [ll_inValidS, hop], hla⟩
  · rcases hW with h | h | h | h <;> simp [ll_isIDLE, h]

theorem lcmd_nidle (s : LSt) (y : LInV) (h : ll_isIDLE s = false) : lIsCmd s y = false := by
  simp [lIsCmd, lxn, h]

theorem tag_e (y : LInV) (h : y.eDone = true) : tagOf y = .e := by simp [tagOf, h]
theorem tag_g (y : LInV) (h0 : y.eDone = false) (h : y.sDone = true) : tagOf y = .g := by simp [tagOf, h0, h]
theorem tag_k (y : LInV) (h0 : y.eDone = false) (h1 : y.sDone = false) (h : y.pDone = true) : tagOf y = .k := by
  simp [tagOf, h0, h1, h]
theorem tag_n (y : LInV) (h0 : y.eDone = false) (h1 : y.sDone = false) (h2 : y.pDone = false) : tagOf y = .n := by
  simp [tagOf, h0, h1, h2]


set_option maxHeartbeats 4000000 in
/-- The lists over one request window of port E: only that port's pairs and bytes and its tag are added. -/
theorem lobs_winE (x : Nat → LInV) (F : BitVec 8 → BitVec 16 → List (BitVec 8 × Bool) → List (BitVec 8))
    (ok : LRunOK x F) (w d : Nat) (hle : w ≤ d) (hW : ∀ u, w ≤ u → u ≤ d → eWait (R x u).E)
    (hdn : ∀ u, w ≤ u → u < d → (x u).eDone = false) (hd : (x d).eDone = true) :
    lobs x (d + 1) = LObs.mk ((lobs x w).ie ++ (ePort (R x) x).ins w (d + 1 - w)) ((lobs x w).oe ++ (ePort (R x) x).outs w (d + 1 - w)) ((lobs x w).re) ((lobs x w).ig) ((lobs x w).og) ((lobs x w).rg) ((lobs x w).ik) ((lobs x w).ok) ((lobs x w).rk) ((lobs x w).i6) ((lobs x w).o6) ((lobs x w).r6) ((lobs x w).tg ++ [LTag.e]) ((lobs x w).cm) := by
  have fs : ∀ u, w ≤ u → u ≤ d → lr_stR (R x u) = 3#5 ∧ LInv (R x u) := fun u a b => by
    have hI := (run_inv x F ok u).1
    exact ⟨hI.eB (by rw [(hW u a b).1]; decide), hI⟩
  have fw : ∀ u, w ≤ u → u ≤ d → lWait (R x u) := fun u a b => by simp [lWait, (fs u a b).1]
  have F := fun u a b => wf (R x u) (x u) (fs u a b).2 (fw u a b)
  simp only [lobs, LObs.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact pins_split _ w d (by omega)
  · exact pouts_split _ w d (by omega)
  · exact acc_win_nil _ _ w d (by omega) (fun u a b => by simp [eL, (hW u a b).2.2.1])
  · exact pins_w _ w d (by omega) (fun u a b => ((F u a b).2.1 (by rw [(fs u a b).1]; decide)).2.1)
  · exact pouts_w _ w d (by omega) (fun u a b => ((ok.quiet u).2.1 ((F u a b).2.1 (by rw [(fs u a b).1]; decide)).1).1)
  · exact acc_win_nil _ _ w d (by omega) (fun u a b => ((F u a b).2.1 (by rw [(fs u a b).1]; decide)).2.2)
  · exact pins_w _ w d (by omega) (fun u a b => ((F u a b).2.2.1 (by rw [(fs u a b).1]; decide)).2.1)
  · exact pouts_w _ w d (by omega) (fun u a b => ((ok.quiet u).2.2.1 ((F u a b).2.2.1 (by rw [(fs u a b).1]; decide)).1).1)
  · exact acc_win_nil _ _ w d (by omega) (fun u a b => ((F u a b).2.2.1 (by rw [(fs u a b).1]; decide)).2.2)
  · exact pins_w _ w d (by omega) (fun u a b => ((F u a b).2.2.2.1 (by rw [(fs u a b).1]; decide)).2.1)
  · exact pouts_w _ w d (by omega) (fun u a b => ((ok.quiet u).2.2.2 ((F u a b).2.2.2.1 (by rw [(fs u a b).1]; decide)).1).1)
  · exact acc_win_nil _ _ w d (by omega) (fun u a b => ((F u a b).2.2.2.1 (by rw [(fs u a b).1]; decide)).2.2)
  · show acc _ _ 0 (d + 1) = acc _ _ 0 w ++ [LTag.e]
    have hq : ∀ u, w ≤ u → u ≤ d → (x u).sDone = false ∧ (x u).pDone = false ∧ (x u).lDone = false := fun u a b => by
      have qG : (x u).sDone = false := ((ok.quiet u).2.1 ((F u a b).2.1 (by rw [(fs u a b).1]; decide)).1).2
      have qK : (x u).pDone = false := ((ok.quiet u).2.2.1 ((F u a b).2.2.1 (by rw [(fs u a b).1]; decide)).1).2
      have qN : (x u).lDone = false := ((ok.quiet u).2.2.2 ((F u a b).2.2.2.1 (by rw [(fs u a b).1]; decide)).1).2
      exact ⟨qG, qK, qN⟩
    have htag : tagOf (x d) = LTag.e := by
      obtain ⟨qG, qK, qN⟩ := hq d hle (Nat.le_refl d)
      simp [tagOf, hd, qG, qK, qN]
    rw [acc_win_last _ _ w d hle (fun u a b => by
        obtain ⟨qG, qK, qN⟩ := hq u a (by omega)
        simp [lDn, hdn u a b, qG, qK, qN]) (by simp [lDn, hd]), htag]
  · exact acc_win_nil _ _ w d (by omega) (fun u a b => lcmd_nidle _ _ (F u a b).2.2.2.2)

set_option maxHeartbeats 4000000 in
/-- The lists over one request window of port G: only that port's pairs and bytes and its tag are added. -/
theorem lobs_winG (x : Nat → LInV) (F : BitVec 8 → BitVec 16 → List (BitVec 8 × Bool) → List (BitVec 8))
    (ok : LRunOK x F) (w d : Nat) (hle : w ≤ d) (hW : ∀ u, w ≤ u → u ≤ d → gWait (R x u).G)
    (hdn : ∀ u, w ≤ u → u < d → (x u).sDone = false) (hd : (x d).sDone = true) :
    lobs x (d + 1) = LObs.mk ((lobs x w).ie) ((lobs x w).oe) ((lobs x w).re) ((lobs x w).ig ++ (gPort (R x) x).ins w (d + 1 - w)) ((lobs x w).og ++ (gPort (R x) x).outs w (d + 1 - w)) ((lobs x w).rg) ((lobs x w).ik) ((lobs x w).ok) ((lobs x w).rk) ((lobs x w).i6) ((lobs x w).o6) ((lobs x w).r6) ((lobs x w).tg ++ [LTag.g]) ((lobs x w).cm) := by
  have fs : ∀ u, w ≤ u → u ≤ d → lr_stR (R x u) = 6#5 ∧ LInv (R x u) := fun u a b => by
    have hI := (run_inv x F ok u).1
    exact ⟨hI.gB (g_w_noidle (hW u a b).1), hI⟩
  have fw : ∀ u, w ≤ u → u ≤ d → lWait (R x u) := fun u a b => by simp [lWait, (fs u a b).1]
  have F := fun u a b => wf (R x u) (x u) (fs u a b).2 (fw u a b)
  simp only [lobs, LObs.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact pins_w _ w d (by omega) (fun u a b => ((F u a b).1 (by rw [(fs u a b).1]; decide)).2.1)
  · exact pouts_w _ w d (by omega) (fun u a b => ((ok.quiet u).1 ((F u a b).1 (by rw [(fs u a b).1]; decide)).1).1)
  · exact acc_win_nil _ _ w d (by omega) (fun u a b => ((F u a b).1 (by rw [(fs u a b).1]; decide)).2.2)
  · exact pins_split _ w d (by omega)
  · exact pouts_split _ w d (by omega)
  · exact acc_win_nil _ _ w d (by omega) (fun u a b => by simp [gL, (hW u a b).2.2.1])
  · exact pins_w _ w d (by omega) (fun u a b => ((F u a b).2.2.1 (by rw [(fs u a b).1]; decide)).2.1)
  · exact pouts_w _ w d (by omega) (fun u a b => ((ok.quiet u).2.2.1 ((F u a b).2.2.1 (by rw [(fs u a b).1]; decide)).1).1)
  · exact acc_win_nil _ _ w d (by omega) (fun u a b => ((F u a b).2.2.1 (by rw [(fs u a b).1]; decide)).2.2)
  · exact pins_w _ w d (by omega) (fun u a b => ((F u a b).2.2.2.1 (by rw [(fs u a b).1]; decide)).2.1)
  · exact pouts_w _ w d (by omega) (fun u a b => ((ok.quiet u).2.2.2 ((F u a b).2.2.2.1 (by rw [(fs u a b).1]; decide)).1).1)
  · exact acc_win_nil _ _ w d (by omega) (fun u a b => ((F u a b).2.2.2.1 (by rw [(fs u a b).1]; decide)).2.2)
  · show acc _ _ 0 (d + 1) = acc _ _ 0 w ++ [LTag.g]
    have hq : ∀ u, w ≤ u → u ≤ d → (x u).eDone = false ∧ (x u).pDone = false ∧ (x u).lDone = false := fun u a b => by
      have qE : (x u).eDone = false := ((ok.quiet u).1 ((F u a b).1 (by rw [(fs u a b).1]; decide)).1).2
      have qK : (x u).pDone = false := ((ok.quiet u).2.2.1 ((F u a b).2.2.1 (by rw [(fs u a b).1]; decide)).1).2
      have qN : (x u).lDone = false := ((ok.quiet u).2.2.2 ((F u a b).2.2.2.1 (by rw [(fs u a b).1]; decide)).1).2
      exact ⟨qE, qK, qN⟩
    have htag : tagOf (x d) = LTag.g := by
      obtain ⟨qE, qK, qN⟩ := hq d hle (Nat.le_refl d)
      simp [tagOf, hd, qE, qK, qN]
    rw [acc_win_last _ _ w d hle (fun u a b => by
        obtain ⟨qE, qK, qN⟩ := hq u a (by omega)
        simp [lDn, hdn u a b, qE, qK, qN]) (by simp [lDn, hd]), htag]
  · exact acc_win_nil _ _ w d (by omega) (fun u a b => lcmd_nidle _ _ (F u a b).2.2.2.2)

set_option maxHeartbeats 4000000 in
/-- The lists over one request window of port K: only that port's pairs and bytes and its tag are added. -/
theorem lobs_winK (x : Nat → LInV) (F : BitVec 8 → BitVec 16 → List (BitVec 8 × Bool) → List (BitVec 8))
    (ok : LRunOK x F) (w d : Nat) (hle : w ≤ d) (hW : ∀ u, w ≤ u → u ≤ d → pWait (R x u).K)
    (hdn : ∀ u, w ≤ u → u < d → (x u).pDone = false) (hd : (x d).pDone = true) :
    lobs x (d + 1) = LObs.mk ((lobs x w).ie) ((lobs x w).oe) ((lobs x w).re) ((lobs x w).ig) ((lobs x w).og) ((lobs x w).rg) ((lobs x w).ik ++ (kPort (R x) x).ins w (d + 1 - w)) ((lobs x w).ok ++ (kPort (R x) x).outs w (d + 1 - w)) ((lobs x w).rk) ((lobs x w).i6) ((lobs x w).o6) ((lobs x w).r6) ((lobs x w).tg ++ [LTag.k]) ((lobs x w).cm) := by
  have fs : ∀ u, w ≤ u → u ≤ d → lr_stR (R x u) = 10#5 ∧ LInv (R x u) := fun u a b => by
    have hI := (run_inv x F ok u).1
    exact ⟨hI.kB (k_w_noidle (hW u a b).1), hI⟩
  have fw : ∀ u, w ≤ u → u ≤ d → lWait (R x u) := fun u a b => by simp [lWait, (fs u a b).1]
  have F := fun u a b => wf (R x u) (x u) (fs u a b).2 (fw u a b)
  simp only [lobs, LObs.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact pins_w _ w d (by omega) (fun u a b => ((F u a b).1 (by rw [(fs u a b).1]; decide)).2.1)
  · exact pouts_w _ w d (by omega) (fun u a b => ((ok.quiet u).1 ((F u a b).1 (by rw [(fs u a b).1]; decide)).1).1)
  · exact acc_win_nil _ _ w d (by omega) (fun u a b => ((F u a b).1 (by rw [(fs u a b).1]; decide)).2.2)
  · exact pins_w _ w d (by omega) (fun u a b => ((F u a b).2.1 (by rw [(fs u a b).1]; decide)).2.1)
  · exact pouts_w _ w d (by omega) (fun u a b => ((ok.quiet u).2.1 ((F u a b).2.1 (by rw [(fs u a b).1]; decide)).1).1)
  · exact acc_win_nil _ _ w d (by omega) (fun u a b => ((F u a b).2.1 (by rw [(fs u a b).1]; decide)).2.2)
  · exact pins_split _ w d (by omega)
  · exact pouts_split _ w d (by omega)
  · exact acc_win_nil _ _ w d (by omega) (fun u a b => by simp [kL, (hW u a b).2.2.1])
  · exact pins_w _ w d (by omega) (fun u a b => ((F u a b).2.2.2.1 (by rw [(fs u a b).1]; decide)).2.1)
  · exact pouts_w _ w d (by omega) (fun u a b => ((ok.quiet u).2.2.2 ((F u a b).2.2.2.1 (by rw [(fs u a b).1]; decide)).1).1)
  · exact acc_win_nil _ _ w d (by omega) (fun u a b => ((F u a b).2.2.2.1 (by rw [(fs u a b).1]; decide)).2.2)
  · show acc _ _ 0 (d + 1) = acc _ _ 0 w ++ [LTag.k]
    have hq : ∀ u, w ≤ u → u ≤ d → (x u).eDone = false ∧ (x u).sDone = false ∧ (x u).lDone = false := fun u a b => by
      have qE : (x u).eDone = false := ((ok.quiet u).1 ((F u a b).1 (by rw [(fs u a b).1]; decide)).1).2
      have qG : (x u).sDone = false := ((ok.quiet u).2.1 ((F u a b).2.1 (by rw [(fs u a b).1]; decide)).1).2
      have qN : (x u).lDone = false := ((ok.quiet u).2.2.2 ((F u a b).2.2.2.1 (by rw [(fs u a b).1]; decide)).1).2
      exact ⟨qE, qG, qN⟩
    have htag : tagOf (x d) = LTag.k := by
      obtain ⟨qE, qG, qN⟩ := hq d hle (Nat.le_refl d)
      simp [tagOf, hd, qE, qG, qN]
    rw [acc_win_last _ _ w d hle (fun u a b => by
        obtain ⟨qE, qG, qN⟩ := hq u a (by omega)
        simp [lDn, hdn u a b, qE, qG, qN]) (by simp [lDn, hd]), htag]
  · exact acc_win_nil _ _ w d (by omega) (fun u a b => lcmd_nidle _ _ (F u a b).2.2.2.2)

set_option maxHeartbeats 4000000 in
/-- The lists over one request window of port N: only that port's pairs and bytes and its tag are added. -/
theorem lobs_winN (x : Nat → LInV) (F : BitVec 8 → BitVec 16 → List (BitVec 8 × Bool) → List (BitVec 8))
    (ok : LRunOK x F) (w d : Nat) (hle : w ≤ d) (hW : ∀ u, w ≤ u → u ≤ d → ndWait (R x u))
    (hdn : ∀ u, w ≤ u → u < d → (x u).lDone = false) (hd : (x d).lDone = true) :
    lobs x (d + 1) = LObs.mk ((lobs x w).ie) ((lobs x w).oe) ((lobs x w).re) ((lobs x w).ig) ((lobs x w).og) ((lobs x w).rg) ((lobs x w).ik) ((lobs x w).ok) ((lobs x w).rk) ((lobs x w).i6 ++ (nPort (R x) x).ins w (d + 1 - w)) ((lobs x w).o6 ++ (nPort (R x) x).outs w (d + 1 - w)) ((lobs x w).r6) ((lobs x w).tg ++ [LTag.n]) ((lobs x w).cm) := by
  have fs : ∀ u, w ≤ u → u ≤ d → lr_stR (R x u) = 15#5 ∧ LInv (R x u) := fun u a b => by
    have hI := (run_inv x F ok u).1
    exact ⟨(hW u a b).1, hI⟩
  have fw : ∀ u, w ≤ u → u ≤ d → lWait (R x u) := fun u a b => by simp [lWait, (fs u a b).1]
  have F := fun u a b => wf (R x u) (x u) (fs u a b).2 (fw u a b)
  simp only [lobs, LObs.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact pins_w _ w d (by omega) (fun u a b => ((F u a b).1 (by rw [(fs u a b).1]; decide)).2.1)
  · exact pouts_w _ w d (by omega) (fun u a b => ((ok.quiet u).1 ((F u a b).1 (by rw [(fs u a b).1]; decide)).1).1)
  · exact acc_win_nil _ _ w d (by omega) (fun u a b => ((F u a b).1 (by rw [(fs u a b).1]; decide)).2.2)
  · exact pins_w _ w d (by omega) (fun u a b => ((F u a b).2.1 (by rw [(fs u a b).1]; decide)).2.1)
  · exact pouts_w _ w d (by omega) (fun u a b => ((ok.quiet u).2.1 ((F u a b).2.1 (by rw [(fs u a b).1]; decide)).1).1)
  · exact acc_win_nil _ _ w d (by omega) (fun u a b => ((F u a b).2.1 (by rw [(fs u a b).1]; decide)).2.2)
  · exact pins_w _ w d (by omega) (fun u a b => ((F u a b).2.2.1 (by rw [(fs u a b).1]; decide)).2.1)
  · exact pouts_w _ w d (by omega) (fun u a b => ((ok.quiet u).2.2.1 ((F u a b).2.2.1 (by rw [(fs u a b).1]; decide)).1).1)
  · exact acc_win_nil _ _ w d (by omega) (fun u a b => ((F u a b).2.2.1 (by rw [(fs u a b).1]; decide)).2.2)
  · exact pins_split _ w d (by omega)
  · exact pouts_split _ w d (by omega)
  · exact acc_win_nil _ _ w d (by omega) (fun u a b => by simp [nL, (hW u a b).2.2.1])
  · show acc _ _ 0 (d + 1) = acc _ _ 0 w ++ [LTag.n]
    have hq : ∀ u, w ≤ u → u ≤ d → (x u).eDone = false ∧ (x u).sDone = false ∧ (x u).pDone = false := fun u a b => by
      have qE : (x u).eDone = false := ((ok.quiet u).1 ((F u a b).1 (by rw [(fs u a b).1]; decide)).1).2
      have qG : (x u).sDone = false := ((ok.quiet u).2.1 ((F u a b).2.1 (by rw [(fs u a b).1]; decide)).1).2
      have qK : (x u).pDone = false := ((ok.quiet u).2.2.1 ((F u a b).2.2.1 (by rw [(fs u a b).1]; decide)).1).2
      exact ⟨qE, qG, qK⟩
    have htag : tagOf (x d) = LTag.n := by
      obtain ⟨qE, qG, qK⟩ := hq d hle (Nat.le_refl d)
      simp [tagOf, hd, qE, qG, qK]
    rw [acc_win_last _ _ w d hle (fun u a b => by
        obtain ⟨qE, qG, qK⟩ := hq u a (by omega)
        simp [lDn, hdn u a b, qE, qG, qK]) (by simp [lDn, hd]), htag]
  · exact acc_win_nil _ _ w d (by omega) (fun u a b => lcmd_nidle _ _ (F u a b).2.2.2.2)


theorem ldn_q (s : LSt) (y : LInV) (hn : LNoReq s) (hq : LQuietOV s y) : lDn y = false := by
  obtain ⟨d1, d2, d3, d4⟩ := quiet_of s y hq
  simp [lDn, d1 hn.1, d2 hn.2.1, d3 hn.2.2.1, d4 hn.2.2.2]

theorem reqs_step {α : Type} (p : Nat → Bool) (v : Nat → α) (t : Nat) :
    acc p v 0 (t + 1) = acc p v 0 t ++ (if p t then [v t] else []) := acc_step p v t

set_option maxHeartbeats 4000000 in
/-- A lockstep cycle (no port requesting at its start, every port quiet, the same `lxn`): the lists stay equal. -/
theorem lobs_lock (x1 x2 : Nat → LInV) (t1 t2 : Nat) (hI1 : LInv (R x1 t1)) (hI2 : LInv (R x2 t2))
    (hn1 : LNoReq (R x1 t1)) (hn2 : LNoReq (R x2 t2)) (hq1 : LQuietOV (R x1 t1) (x1 t1))
    (hq2 : LQuietOV (R x2 t2) (x2 t2)) (hR : LSim (R x1 t1) (R x2 t2)) (hR' : LSim (R x1 (t1 + 1)) (R x2 (t2 + 1)))
    (hx : lxn (R x1 t1) (x1 t1) = lxn (R x2 t2) (x2 t2)) (hob : lobs x1 t1 = lobs x2 t2) :
    lobs x1 (t1 + 1) = lobs x2 (t2 + 1) := by
  obtain ⟨a1, a2, a3, a4⟩ := noreq_inV _ hI1 hn1
  obtain ⟨b1, b2, b3, b4⟩ := noreq_inV _ hI2 hn2
  obtain ⟨q11, q12, q13, q14⟩ := hq1
  obtain ⟨q21, q22, q23, q24⟩ := hq2
  obtain ⟨l1, l2, l3, l4⟩ := lsim_launch hR
  simp only [lobs, LObs.mk.injEq] at hob ⊢
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14⟩ := hob
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [pins_q _ t1 a1, pins_q _ t2 b1]; exact e1
  · rw [pouts_q _ t1 (q11 hn1.1).1, pouts_q _ t2 (q21 hn2.1).1]; exact e2
  · unfold reqsE at e3 ⊢; rw [reqs_step, reqs_step, e3, l1, hR'.E]
  · rw [pins_q _ t1 a2, pins_q _ t2 b2]; exact e4
  · rw [pouts_q _ t1 (q12 hn1.2.1).1, pouts_q _ t2 (q22 hn2.2.1).1]; exact e5
  · unfold reqsG at e6 ⊢; rw [reqs_step, reqs_step, e6, l2, gi_C hR'.G]
  · rw [pins_q _ t1 a3, pins_q _ t2 b3]; exact e7
  · rw [pouts_q _ t1 (q13 hn1.2.2.1).1, pouts_q _ t2 (q23 hn2.2.2.1).1]; exact e8
  · unfold reqsK at e9 ⊢; rw [reqs_step, reqs_step, e9, l3, pi_C hR'.K]
  · rw [pins_q _ t1 a4, pins_q _ t2 b4]; exact e10
  · rw [pouts_q _ t1 (q14 hn1.2.2.2).1, pouts_q _ t2 (q24 hn2.2.2.2).1]; exact e11
  · unfold reqsN at e12 ⊢; rw [reqs_step, reqs_step, e12, l4, hR'.C]
  · unfold ltags at e13 ⊢
    rw [acc_quiet _ _ t1 (ldn_q _ _ hn1 ⟨q11, q12, q13, q14⟩), acc_quiet _ _ t2 (ldn_q _ _ hn2 ⟨q21, q22, q23, q24⟩)]
    exact e13
  · unfold lcmds at e14 ⊢
    rw [reqs_step, reqs_step, e14]
    show _ ++ (if lIsCmd (R x1 t1) (x1 t1) = true then [lxn (R x1 t1) (x1 t1)] else []) =
      _ ++ (if lIsCmd (R x2 t2) (x2 t2) = true then [lxn (R x2 t2) (x2 t2)] else [])
    have hc : lIsCmd (R x1 t1) (x1 t1) = lIsCmd (R x2 t2) (x2 t2) := by simp only [lIsCmd, hx]
    rw [hc, hx]

/-- The layer idle without command and no port requesting: no list grows. -/
theorem lobs_hold (x : Nat → LInV) (t : Nat) (hI : LInv (R x t)) (hn : LNoReq (R x t))
    (hq : LQuietOV (R x t) (x t)) (h0 : lr_stR (R x t) = 0#5) (hc : lIsCmd (R x t) (x t) = false) :
    lobs x (t + 1) = lobs x t := by
  obtain ⟨a1, a2, a3, a4⟩ := noreq_inV _ hI hn
  obtain ⟨q1, q2, q3, q4⟩ := hq
  have hW3 : lr_stR (R x t) ≠ 3#5 := by rw [h0]; decide
  have hW6 : lr_stR (R x t) ≠ 6#5 := by rw [h0]; decide
  have hW10 : lr_stR (R x t) ≠ 10#5 := by rw [h0]; decide
  have hE0 : wer_stR (R x t).E = 0#3 := Decidable.byContradiction fun h => hW3 (hI.eB h)
  have hG0 : wsr_stR (R x t).G = 0#5 := Decidable.byContradiction fun h => hW6 (hI.gB h)
  have hK0 : wpr_stR (R x t).K = 0#5 := Decidable.byContradiction fun h => hW10 (hI.kB h)
  have le : eL (R x t) = false := by
    cases hx : wer_launchR (R x t).E
    · exact hx
    · have := (hI.E.la hx).1; rw [hE0] at this; exact absurd this (by decide)
  have lg : gL (R x t) = false := by
    have : wsr_launchR (R x t).G = false := by
      cases hx : wsr_launchR (R x t).G
      · rfl
      · exact absurd hG0 (g_w_noidle (hI.G.la hx).1)
    simp [gL, this]
  have lk : kL (R x t) = false := by
    have : wpr_launchR (R x t).K = false := by
      cases hx : wpr_launchR (R x t).K
      · rfl
      · exact absurd hK0 (k_w_noidle (hI.K.la hx).1)
    simp [kL, this]
  have ln : nL (R x t) = false := by
    cases hx : lr_launchR (R x t)
    · exact hx
    · have := (hI.la hx).1; rw [h0] at this; exact absurd this (by decide)
  simp only [lobs, LObs.mk.injEq]
  refine ⟨pins_q _ t a1, pouts_q _ t (q1 hn.1).1, acc_quiet _ _ t le, pins_q _ t a2, pouts_q _ t (q2 hn.2.1).1,
    acc_quiet _ _ t lg, pins_q _ t a3, pouts_q _ t (q3 hn.2.2.1).1, acc_quiet _ _ t lk, pins_q _ t a4,
    pouts_q _ t (q4 hn.2.2.2).1, acc_quiet _ _ t ln, acc_quiet _ _ t (ldn_q _ _ hn ⟨q1, q2, q3, q4⟩),
    acc_quiet _ _ t hc⟩


/-- The relation kept between the two runs at the boundaries (no port requesting). -/
structure LRel (x1 x2 : Nat → LInV) (t1 t2 : Nat) : Prop where
  sim : LSim (R x1 t1) (R x2 t2)
  nreq : LNoReq (R x1 t1)
  obs : lobs x1 t1 = lobs x2 t2
  cap : lncap x1 t1 = lncap x2 t2

theorem lrel_init (x1 x2 : Nat → LInV) : LRel x1 x2 0 0 := by
  refine ⟨lsim_refl _, ⟨rfl, rfl, rfl, rfl⟩, ?_, rfl⟩
  simp [lobs, Port.ins, Port.outs, reqsE, reqsG, reqsK, reqsN, ltags, lcmds, acc]

/-- After a step whose launches are all low, every port whose `done` came or that did not request requests no more. -/
theorem noreq_next (s : LSt) (y : LInV) (he : eL s = false) (hg : gL s = false) (hk : kL s = false)
    (hl : nL s = false) (q1 : eReq s.E = false ∨ y.eDone = true) (q2 : gReq s.G = false ∨ y.sDone = true)
    (q3 : kReq s.K = false ∨ y.pDone = true) (q4 : lReq s = false ∨ y.lDone = true) : LNoReq (lP s y) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · show (clNext s.E.C (wer_launchR s.E) 1#8 20#16 y.eDone).1 = false
    have : wer_launchR s.E = false := he
    simp only [clNext, this]; simp only [eReq] at q1
    rcases q1 with h | h <;> simp [h]
  · show (clNext s.G.C (wsr_launchR s.G && wsq_isHash s.G (lSgnU s y)) _ _ y.sDone).1 = false
    have : (wsr_launchR s.G && wsq_isHash s.G (lSgnU s y)) = false := hg
    simp only [clNext, this]; simp only [gReq] at q2
    rcases q2 with h | h <;> simp [h]
  · show (clNext s.K.C (wpr_launchR s.K && wpq_isHash s.K (lPkU s y)) _ _ y.pDone).1 = false
    have : (wpr_launchR s.K && wpq_isHash s.K (lPkU s y)) = false := hk
    simp only [clNext, this]; simp only [kReq] at q3
    rcases q3 with h | h <;> simp [h]
  · show (clNext s.C (lr_launchR s) 1#8 20#16 y.lDone).1 = false
    have : lr_launchR s = false := hl
    simp only [clNext, this]; simp only [lReq] at q4
    rcases q4 with h | h <;> simp [h]

/-- A lockstep step outside `IDLE`: the same `lxn` (the keygen word at a capture comes from `LKAgree`: both runs are
    at their capture of the same rank, before the bounds, with the same address by `LSim`). -/
theorem lxn_nidle (x1 x2 : Nat → LInV) (D1 D2 : Nat) (hk : LKAgree x1 x2 D1 D2) (t1 t2 : Nat) (hb1 : t1 < D1)
    (hb2 : t2 < D2) (hnc : lncap x1 t1 = lncap x2 t2) (hI1 : LInv (R x1 t1)) (hI2 : LInv (R x2 t2))
    (hR : LSim (R x1 t1) (R x2 t2)) (hn1 : LNoReq (R x1 t1)) (hn2 : LNoReq (R x2 t2))
    (hq1 : LQuietOV (R x1 t1) (x1 t1)) (hq2 : LQuietOV (R x2 t2) (x2 t2)) (h0 : lr_stR (R x1 t1) ≠ 0#5) :
    lxn (R x1 t1) (x1 t1) = lxn (R x2 t2) (x2 t2) := by
  rw [lxn_quiet _ _ hI1 hn1 hq1, lxn_quiet _ _ hI2 hn2 hq2]
  have hL := lsim_L hR h0
  have hi1 : ll_isIDLE (R x1 t1) = false := by simpa [ll_isIDLE] using h0
  have hi2 : ll_isIDLE (R x2 t2) = false := by
    have : lr_stR (R x2 t2) = lr_stR (R x1 t1) := by show lg_stR _ = lg_stR _; rw [hL]
    simp only [ll_isIDLE, this]; exact hi1
  have hc : ((ll_isT_RD (R x2 t2) || ll_isR_RD (R x2 t2)) && ll_kCap (R x2 t2)) =
      ((ll_isT_RD (R x1 t1) || ll_isR_RD (R x1 t1)) && ll_kCap (R x1 t1)) := by
    simp only [ll_isT_RD, ll_isR_RD, ll_kCap, lr_stR, lr_kphR, hL]
  simp only [lxnQ, hi1, hi2, hc, Bool.false_and, vmux, Bool.false_eq_true, ite_false, LInV.mk.injEq, true_and,
    and_true]
  by_cases hcap : ((ll_isT_RD (R x1 t1) || ll_isR_RD (R x1 t1)) && ll_kCap (R x1 t1)) = true
  · simp only [hcap, ite_true]
    exact hk t1 t2 hb1 hb2 hcap (show lCap (R x2 t2) = true by unfold lCap; rw [hc]; exact hcap) hnc (lkaddr_sim hR h0)
  · simp only [hcap, Bool.false_eq_true, ite_false]


/-- Inside a window of port E started by a launch at `t`: the waiting state from `t + 1` to the first completion `d`,
    which is port E's `done`. -/
theorem winE_facts (x : Nat → LInV) (F : BitVec 8 → BitVec 16 → List (BitVec 8 × Bool) → List (BitVec 8))
    (ok : LRunOK x F) (t d : Nat) (hn : LNoReq (R x t)) (hl : eL (R x t) = true) (htd : t < d)
    (hd : lDn (x d) = true) (hf : ∀ u, t ≤ u → u < d → lDn (x u) = false) :
    (∀ u, t + 1 ≤ u → u ≤ d → eWait (R x u).E) ∧ (∀ u, t + 1 ≤ u → u < d → (x u).eDone = false) ∧
    (x d).eDone = true := by
  have hd0 : (x t).eDone = false := ((ok.quiet t).1 hn.1).2
  have hdn : ∀ u, t + 1 ≤ u → u < d → (x u).eDone = false := fun u a b => by
    have := hf u (by omega) b; simp only [lDn, Bool.or_eq_false_iff] at this
    first | exact this.1.1.1 | exact this.1.1.2 | exact this.1.2 | exact this.2
  have hW : ∀ u, t + 1 ≤ u → u ≤ d → eWait (R x u).E :=
    keep (P := fun u => eWait (R x u).E) (t + 1) d (we_launch _ (lEncU (R x t) (x t)) (run_inv x F ok t).1.E hl hd0)
      (fun u a b hw => Sparkle.IP.PQC.Proof.WencWin.we_wait_step _ _ hw (hdn u a b))
  refine ⟨hW, hdn, ?_⟩
  have hWd := hW d (by omega) (Nat.le_refl d)
  have hst : lr_stR (R x d) = 3#5 := (run_inv x F ok d).1.eB (by rw [(hW d (by omega) (Nat.le_refl d)).1]; decide)
  have hWd : lWait (R x d) := by simp [lWait, hst]
  have qG : (x d).sDone = false := ((ok.quiet d).2.1 ((wf (R x d) (x d) (run_inv x F ok d).1 hWd).2.1 (by rw [hst]; decide)).1).2
  have qK : (x d).pDone = false := ((ok.quiet d).2.2.1 ((wf (R x d) (x d) (run_inv x F ok d).1 hWd).2.2.1 (by rw [hst]; decide)).1).2
  have qN : (x d).lDone = false := ((ok.quiet d).2.2.2 ((wf (R x d) (x d) (run_inv x F ok d).1 hWd).2.2.2.1 (by rw [hst]; decide)).1).2
  simp [lDn, qG, qK, qN] at hd
  first | exact hd | simp_all

/-- Inside a window of port G started by a launch at `t`: the waiting state from `t + 1` to the first completion `d`,
    which is port G's `done`. -/
theorem winG_facts (x : Nat → LInV) (F : BitVec 8 → BitVec 16 → List (BitVec 8 × Bool) → List (BitVec 8))
    (ok : LRunOK x F) (t d : Nat) (hn : LNoReq (R x t)) (hl : gL (R x t) = true) (htd : t < d)
    (hd : lDn (x d) = true) (hf : ∀ u, t ≤ u → u < d → lDn (x u) = false) :
    (∀ u, t + 1 ≤ u → u ≤ d → gWait (R x u).G) ∧ (∀ u, t + 1 ≤ u → u < d → (x u).sDone = false) ∧
    (x d).sDone = true := by
  have hd0 : (x t).sDone = false := ((ok.quiet t).2.1 hn.2.1).2
  have hdn : ∀ u, t + 1 ≤ u → u < d → (x u).sDone = false := fun u a b => by
    have := hf u (by omega) b; simp only [lDn, Bool.or_eq_false_iff] at this
    first | exact this.1.1.1 | exact this.1.1.2 | exact this.1.2 | exact this.2
  have hW : ∀ u, t + 1 ≤ u → u ≤ d → gWait (R x u).G :=
    keep (P := fun u => gWait (R x u).G) (t + 1) d (ws_launch _ (lSgnU (R x t) (x t)) (run_inv x F ok t).1.G (Bool.and_eq_true _ _ |>.mp hl).1 (Bool.and_eq_true _ _ |>.mp hl).2 hd0).1
      (fun u a b hw => Sparkle.IP.PQC.Proof.WsgnWin.g_wait_step _ _ hw (hdn u a b))
  refine ⟨hW, hdn, ?_⟩
  have hWd := hW d (by omega) (Nat.le_refl d)
  have hst : lr_stR (R x d) = 6#5 := (run_inv x F ok d).1.gB (g_w_noidle (hW d (by omega) (Nat.le_refl d)).1)
  have hWd : lWait (R x d) := by simp [lWait, hst]
  have qE : (x d).eDone = false := ((ok.quiet d).1 ((wf (R x d) (x d) (run_inv x F ok d).1 hWd).1 (by rw [hst]; decide)).1).2
  have qK : (x d).pDone = false := ((ok.quiet d).2.2.1 ((wf (R x d) (x d) (run_inv x F ok d).1 hWd).2.2.1 (by rw [hst]; decide)).1).2
  have qN : (x d).lDone = false := ((ok.quiet d).2.2.2 ((wf (R x d) (x d) (run_inv x F ok d).1 hWd).2.2.2.1 (by rw [hst]; decide)).1).2
  simp [lDn, qE, qK, qN] at hd
  first | exact hd | simp_all

/-- Inside a window of port K started by a launch at `t`: the waiting state from `t + 1` to the first completion `d`,
    which is port K's `done`. -/
theorem winK_facts (x : Nat → LInV) (F : BitVec 8 → BitVec 16 → List (BitVec 8 × Bool) → List (BitVec 8))
    (ok : LRunOK x F) (t d : Nat) (hn : LNoReq (R x t)) (hl : kL (R x t) = true) (htd : t < d)
    (hd : lDn (x d) = true) (hf : ∀ u, t ≤ u → u < d → lDn (x u) = false) :
    (∀ u, t + 1 ≤ u → u ≤ d → pWait (R x u).K) ∧ (∀ u, t + 1 ≤ u → u < d → (x u).pDone = false) ∧
    (x d).pDone = true := by
  have hd0 : (x t).pDone = false := ((ok.quiet t).2.2.1 hn.2.2.1).2
  have hdn : ∀ u, t + 1 ≤ u → u < d → (x u).pDone = false := fun u a b => by
    have := hf u (by omega) b; simp only [lDn, Bool.or_eq_false_iff] at this
    first | exact this.1.1.1 | exact this.1.1.2 | exact this.1.2 | exact this.2
  have hW : ∀ u, t + 1 ≤ u → u ≤ d → pWait (R x u).K :=
    keep (P := fun u => pWait (R x u).K) (t + 1) d (wp_launch _ (lPkU (R x t) (x t)) (run_inv x F ok t).1.K (Bool.and_eq_true _ _ |>.mp hl).1 (Bool.and_eq_true _ _ |>.mp hl).2 hd0).1
      (fun u a b hw => Sparkle.IP.PQC.Proof.WpkWin.p_wait_step _ _ hw (hdn u a b))
  refine ⟨hW, hdn, ?_⟩
  have hWd := hW d (by omega) (Nat.le_refl d)
  have hst : lr_stR (R x d) = 10#5 := (run_inv x F ok d).1.kB (k_w_noidle (hW d (by omega) (Nat.le_refl d)).1)
  have hWd : lWait (R x d) := by simp [lWait, hst]
  have qE : (x d).eDone = false := ((ok.quiet d).1 ((wf (R x d) (x d) (run_inv x F ok d).1 hWd).1 (by rw [hst]; decide)).1).2
  have qG : (x d).sDone = false := ((ok.quiet d).2.1 ((wf (R x d) (x d) (run_inv x F ok d).1 hWd).2.1 (by rw [hst]; decide)).1).2
  have qN : (x d).lDone = false := ((ok.quiet d).2.2.2 ((wf (R x d) (x d) (run_inv x F ok d).1 hWd).2.2.2.1 (by rw [hst]; decide)).1).2
  simp [lDn, qE, qG, qN] at hd
  first | exact hd | simp_all

/-- Inside a window of port N started by a launch at `t`: the waiting state from `t + 1` to the first completion `d`,
    which is port N's `done`. -/
theorem winN_facts (x : Nat → LInV) (F : BitVec 8 → BitVec 16 → List (BitVec 8 × Bool) → List (BitVec 8))
    (ok : LRunOK x F) (t d : Nat) (hn : LNoReq (R x t)) (hl : nL (R x t) = true) (htd : t < d)
    (hd : lDn (x d) = true) (hf : ∀ u, t ≤ u → u < d → lDn (x u) = false) :
    (∀ u, t + 1 ≤ u → u ≤ d → ndWait (R x u)) ∧ (∀ u, t + 1 ≤ u → u < d → (x u).lDone = false) ∧
    (x d).lDone = true := by
  have hd0 : (x t).lDone = false := ((ok.quiet t).2.2.2 hn.2.2.2).2
  have hdn : ∀ u, t + 1 ≤ u → u < d → (x u).lDone = false := fun u a b => by
    have := hf u (by omega) b; simp only [lDn, Bool.or_eq_false_iff] at this
    first | exact this.1.1.1 | exact this.1.1.2 | exact this.1.2 | exact this.2
  have hW : ∀ u, t + 1 ≤ u → u ≤ d → ndWait (R x u) :=
    keep (P := fun u => ndWait (R x u)) (t + 1) d (nd_launch _ (x t) (run_inv x F ok t).1 hl hd0)
      (fun u a b hw => Sparkle.IP.PQC.Proof.LayerNodeWin.nd_wait_step _ _ hw (hdn u a b))
  refine ⟨hW, hdn, ?_⟩
  have hWd := hW d (by omega) (Nat.le_refl d)
  have hst : lr_stR (R x d) = 15#5 := (hW d (by omega) (Nat.le_refl d)).1
  have hWd : lWait (R x d) := by simp [lWait, hst]
  have qE : (x d).eDone = false := ((ok.quiet d).1 ((wf (R x d) (x d) (run_inv x F ok d).1 hWd).1 (by rw [hst]; decide)).1).2
  have qG : (x d).sDone = false := ((ok.quiet d).2.1 ((wf (R x d) (x d) (run_inv x F ok d).1 hWd).2.1 (by rw [hst]; decide)).1).2
  have qK : (x d).pDone = false := ((ok.quiet d).2.2.1 ((wf (R x d) (x d) (run_inv x F ok d).1 hWd).2.2.1 (by rw [hst]; decide)).1).2
  simp [lDn, qE, qG, qK] at hd
  first | exact hd | simp_all


set_option maxHeartbeats 4000000 in
/-- A window of port E in both runs (launched at `t1` / `t2`, the launch step already related). -/
theorem caseE (x1 x2 : Nat → LInV) (F : BitVec 8 → BitVec 16 → List (BitVec 8 × Bool) → List (BitVec 8))
    (ok1 : LRunOK x1 F) (ok2 : LRunOK x2 F) (t1 t2 d1 d2 : Nat) (hn1 : LNoReq (R x1 t1)) (hn2 : LNoReq (R x2 t2))
    (hl1 : eL (R x1 t1) = true) (hl2 : eL (R x2 t2) = true)
    (hS : LSim (R x1 (t1 + 1)) (R x2 (t2 + 1))) (hO : lobs x1 (t1 + 1) = lobs x2 (t2 + 1))
    (hC : lncap x1 (t1 + 1) = lncap x2 (t2 + 1))
    (h1 : t1 < d1) (hd1 : lDn (x1 d1) = true) (hf1 : ∀ u, t1 ≤ u → u < d1 → lDn (x1 u) = false)
    (h2 : t2 < d2) (hd2 : lDn (x2 d2) = true) (hf2 : ∀ u, t2 ≤ u → u < d2 → lDn (x2 u) = false) :
    LRel x1 x2 (d1 + 1) (d2 + 1) := by
  obtain ⟨W1, dn1, dp1⟩ := winE_facts x1 F ok1 t1 d1 hn1 hl1 h1 hd1 hf1
  obtain ⟨W2, dn2, dp2⟩ := winE_facts x2 F ok2 t2 d2 hn2 hl2 h2 hd2 hf2
  have ok1w := ok1.winE t1 d1 hl1 (by omega) dp1 dn1
  have ok2w := ok2.winE t2 d2 hl2 (by omega) dp2 dn2
  have eC : (R x2 (t2 + 1)).E.C = (R x1 (t1 + 1)).E.C := (congrArg WESt.C hS.E).symm
  rw [eC] at ok2w
  have c1 : LWinCtx (R x1) x1 (t1 + 1) d1 :=
    ⟨fun t => rfl, fun t _ _ => run_inv x1 F ok1 t, fun t _ _ => quiet_of _ _ (ok1.quiet t)⟩
  have c2 : LWinCtx (R x2) x2 (t2 + 1) d2 :=
    ⟨fun t => rfl, fun t _ _ => run_inv x2 F ok2 t, fun t _ _ => quiet_of _ _ (ok2.quiet t)⟩
  obtain ⟨i, o, -, sim⟩ := lwin_E (R x1) (R x2) x1 x2 (t1 + 1) d1 (t2 + 1) d2 F _ _ c1 c2 ok1w ok2w
    (W1 (t1 + 1) (by omega) (by omega)) hS
  refine ⟨sim, ?_, ?_, ?_⟩
  · have hst : lr_stR (R x1 d1) = 3#5 := (run_inv x1 F ok1 d1).1.eB (by rw [(W1 d1 (by omega) (Nat.le_refl _)).1]; decide)
    have hW : lWait (R x1 d1) := by simp [lWait, hst]
    have F1 := wf (R x1 d1) (x1 d1) (run_inv x1 F ok1 d1).1 hW
    exact noreq_next _ _ (by simp [eL, (W1 d1 (by omega) (Nat.le_refl _)).2.2.1]) ((F1).2.1 (by rw [hst]; decide)).2.2 ((F1).2.2.1 (by rw [hst]; decide)).2.2 ((F1).2.2.2.1 (by rw [hst]; decide)).2.2
      (Or.inr dp1) (Or.inl ((F1).2.1 (by rw [hst]; decide)).1) (Or.inl ((F1).2.2.1 (by rw [hst]; decide)).1) (Or.inl ((F1).2.2.2.1 (by rw [hst]; decide)).1)
  · rw [lobs_winE x1 F ok1 (t1 + 1) d1 (by omega) W1 dn1 dp1, lobs_winE x2 F ok2 (t2 + 1) d2 (by omega) W2 dn2 dp2,
      hO, i, o]
  · rw [lncap_win x1 (t1 + 1) d1 (by omega) (fun u a b => Or.inl ((run_inv x1 F ok1 u).1.eB (by rw [(W1 u a b).1]; decide))),
      lncap_win x2 (t2 + 1) d2 (by omega) (fun u a b => Or.inl ((run_inv x2 F ok2 u).1.eB (by rw [(W2 u a b).1]; decide)))]
    exact hC

set_option maxHeartbeats 4000000 in
/-- A window of port G in both runs (launched at `t1` / `t2`, the launch step already related). -/
theorem caseG (x1 x2 : Nat → LInV) (F : BitVec 8 → BitVec 16 → List (BitVec 8 × Bool) → List (BitVec 8))
    (ok1 : LRunOK x1 F) (ok2 : LRunOK x2 F) (t1 t2 d1 d2 : Nat) (hn1 : LNoReq (R x1 t1)) (hn2 : LNoReq (R x2 t2))
    (hl1 : gL (R x1 t1) = true) (hl2 : gL (R x2 t2) = true)
    (hS : LSim (R x1 (t1 + 1)) (R x2 (t2 + 1))) (hO : lobs x1 (t1 + 1) = lobs x2 (t2 + 1))
    (hC : lncap x1 (t1 + 1) = lncap x2 (t2 + 1))
    (h1 : t1 < d1) (hd1 : lDn (x1 d1) = true) (hf1 : ∀ u, t1 ≤ u → u < d1 → lDn (x1 u) = false)
    (h2 : t2 < d2) (hd2 : lDn (x2 d2) = true) (hf2 : ∀ u, t2 ≤ u → u < d2 → lDn (x2 u) = false) :
    LRel x1 x2 (d1 + 1) (d2 + 1) := by
  obtain ⟨W1, dn1, dp1⟩ := winG_facts x1 F ok1 t1 d1 hn1 hl1 h1 hd1 hf1
  obtain ⟨W2, dn2, dp2⟩ := winG_facts x2 F ok2 t2 d2 hn2 hl2 h2 hd2 hf2
  have ok1w := ok1.winG t1 d1 hl1 (by omega) dp1 dn1
  have ok2w := ok2.winG t2 d2 hl2 (by omega) dp2 dn2
  have eC : (R x2 (t2 + 1)).G.C = (R x1 (t1 + 1)).G.C := (gi_C hS.G).symm
  rw [eC] at ok2w
  have c1 : LWinCtx (R x1) x1 (t1 + 1) d1 :=
    ⟨fun t => rfl, fun t _ _ => run_inv x1 F ok1 t, fun t _ _ => quiet_of _ _ (ok1.quiet t)⟩
  have c2 : LWinCtx (R x2) x2 (t2 + 1) d2 :=
    ⟨fun t => rfl, fun t _ _ => run_inv x2 F ok2 t, fun t _ _ => quiet_of _ _ (ok2.quiet t)⟩
  obtain ⟨i, o, -, sim⟩ := lwin_G (R x1) (R x2) x1 x2 (t1 + 1) d1 (t2 + 1) d2 F _ _ c1 c2 ok1w ok2w
    (W1 (t1 + 1) (by omega) (by omega)) (W2 (t2 + 1) (by omega) (by omega)) (ws_launch _ (lSgnU (R x1 t1) (x1 t1)) (run_inv x1 F ok1 t1).1.G (Bool.and_eq_true _ _ |>.mp hl1).1 (Bool.and_eq_true _ _ |>.mp hl1).2 ((ok1.quiet t1).2.1 hn1.2.1).2).2
    (ws_launch _ (lSgnU (R x2 t2) (x2 t2)) (run_inv x2 F ok2 t2).1.G (Bool.and_eq_true _ _ |>.mp hl2).1 (Bool.and_eq_true _ _ |>.mp hl2).2 ((ok2.quiet t2).2.1 hn2.2.1).2).2 hS
  refine ⟨sim, ?_, ?_, ?_⟩
  · have hst : lr_stR (R x1 d1) = 6#5 := (run_inv x1 F ok1 d1).1.gB (g_w_noidle (W1 d1 (by omega) (Nat.le_refl _)).1)
    have hW : lWait (R x1 d1) := by simp [lWait, hst]
    have F1 := wf (R x1 d1) (x1 d1) (run_inv x1 F ok1 d1).1 hW
    exact noreq_next _ _ ((F1).1 (by rw [hst]; decide)).2.2 (by simp [gL, (W1 d1 (by omega) (Nat.le_refl _)).2.2.1]) ((F1).2.2.1 (by rw [hst]; decide)).2.2 ((F1).2.2.2.1 (by rw [hst]; decide)).2.2
      (Or.inl ((F1).1 (by rw [hst]; decide)).1) (Or.inr dp1) (Or.inl ((F1).2.2.1 (by rw [hst]; decide)).1) (Or.inl ((F1).2.2.2.1 (by rw [hst]; decide)).1)
  · rw [lobs_winG x1 F ok1 (t1 + 1) d1 (by omega) W1 dn1 dp1, lobs_winG x2 F ok2 (t2 + 1) d2 (by omega) W2 dn2 dp2,
      hO, i, o]
  · rw [lncap_win x1 (t1 + 1) d1 (by omega) (fun u a b => Or.inr (Or.inl ((run_inv x1 F ok1 u).1.gB (g_w_noidle (W1 u a b).1)))),
      lncap_win x2 (t2 + 1) d2 (by omega) (fun u a b => Or.inr (Or.inl ((run_inv x2 F ok2 u).1.gB (g_w_noidle (W2 u a b).1))))]
    exact hC

set_option maxHeartbeats 4000000 in
/-- A window of port K in both runs (launched at `t1` / `t2`, the launch step already related). -/
theorem caseK (x1 x2 : Nat → LInV) (F : BitVec 8 → BitVec 16 → List (BitVec 8 × Bool) → List (BitVec 8))
    (ok1 : LRunOK x1 F) (ok2 : LRunOK x2 F) (t1 t2 d1 d2 : Nat) (hn1 : LNoReq (R x1 t1)) (hn2 : LNoReq (R x2 t2))
    (hl1 : kL (R x1 t1) = true) (hl2 : kL (R x2 t2) = true)
    (hS : LSim (R x1 (t1 + 1)) (R x2 (t2 + 1))) (hO : lobs x1 (t1 + 1) = lobs x2 (t2 + 1))
    (hC : lncap x1 (t1 + 1) = lncap x2 (t2 + 1))
    (h1 : t1 < d1) (hd1 : lDn (x1 d1) = true) (hf1 : ∀ u, t1 ≤ u → u < d1 → lDn (x1 u) = false)
    (h2 : t2 < d2) (hd2 : lDn (x2 d2) = true) (hf2 : ∀ u, t2 ≤ u → u < d2 → lDn (x2 u) = false) :
    LRel x1 x2 (d1 + 1) (d2 + 1) := by
  obtain ⟨W1, dn1, dp1⟩ := winK_facts x1 F ok1 t1 d1 hn1 hl1 h1 hd1 hf1
  obtain ⟨W2, dn2, dp2⟩ := winK_facts x2 F ok2 t2 d2 hn2 hl2 h2 hd2 hf2
  have ok1w := ok1.winK t1 d1 hl1 (by omega) dp1 dn1
  have ok2w := ok2.winK t2 d2 hl2 (by omega) dp2 dn2
  have eC : (R x2 (t2 + 1)).K.C = (R x1 (t1 + 1)).K.C := (pi_C hS.K).symm
  rw [eC] at ok2w
  have c1 : LWinCtx (R x1) x1 (t1 + 1) d1 :=
    ⟨fun t => rfl, fun t _ _ => run_inv x1 F ok1 t, fun t _ _ => quiet_of _ _ (ok1.quiet t)⟩
  have c2 : LWinCtx (R x2) x2 (t2 + 1) d2 :=
    ⟨fun t => rfl, fun t _ _ => run_inv x2 F ok2 t, fun t _ _ => quiet_of _ _ (ok2.quiet t)⟩
  obtain ⟨i, o, -, sim⟩ := lwin_K (R x1) (R x2) x1 x2 (t1 + 1) d1 (t2 + 1) d2 F _ _ c1 c2 ok1w ok2w
    (W1 (t1 + 1) (by omega) (by omega)) (W2 (t2 + 1) (by omega) (by omega)) (wp_launch _ (lPkU (R x1 t1) (x1 t1)) (run_inv x1 F ok1 t1).1.K (Bool.and_eq_true _ _ |>.mp hl1).1 (Bool.and_eq_true _ _ |>.mp hl1).2 ((ok1.quiet t1).2.2.1 hn1.2.2.1).2).2
    (wp_launch _ (lPkU (R x2 t2) (x2 t2)) (run_inv x2 F ok2 t2).1.K (Bool.and_eq_true _ _ |>.mp hl2).1 (Bool.and_eq_true _ _ |>.mp hl2).2 ((ok2.quiet t2).2.2.1 hn2.2.2.1).2).2 hS
  refine ⟨sim, ?_, ?_, ?_⟩
  · have hst : lr_stR (R x1 d1) = 10#5 := (run_inv x1 F ok1 d1).1.kB (k_w_noidle (W1 d1 (by omega) (Nat.le_refl _)).1)
    have hW : lWait (R x1 d1) := by simp [lWait, hst]
    have F1 := wf (R x1 d1) (x1 d1) (run_inv x1 F ok1 d1).1 hW
    exact noreq_next _ _ ((F1).1 (by rw [hst]; decide)).2.2 ((F1).2.1 (by rw [hst]; decide)).2.2 (by simp [kL, (W1 d1 (by omega) (Nat.le_refl _)).2.2.1]) ((F1).2.2.2.1 (by rw [hst]; decide)).2.2
      (Or.inl ((F1).1 (by rw [hst]; decide)).1) (Or.inl ((F1).2.1 (by rw [hst]; decide)).1) (Or.inr dp1) (Or.inl ((F1).2.2.2.1 (by rw [hst]; decide)).1)
  · rw [lobs_winK x1 F ok1 (t1 + 1) d1 (by omega) W1 dn1 dp1, lobs_winK x2 F ok2 (t2 + 1) d2 (by omega) W2 dn2 dp2,
      hO, i, o]
  · rw [lncap_win x1 (t1 + 1) d1 (by omega) (fun u a b => Or.inr (Or.inr (Or.inl ((run_inv x1 F ok1 u).1.kB (k_w_noidle (W1 u a b).1))))),
      lncap_win x2 (t2 + 1) d2 (by omega) (fun u a b => Or.inr (Or.inr (Or.inl ((run_inv x2 F ok2 u).1.kB (k_w_noidle (W2 u a b).1)))))]
    exact hC

set_option maxHeartbeats 4000000 in
/-- A window of port N in both runs (launched at `t1` / `t2`, the launch step already related). -/
theorem caseN (x1 x2 : Nat → LInV) (F : BitVec 8 → BitVec 16 → List (BitVec 8 × Bool) → List (BitVec 8))
    (ok1 : LRunOK x1 F) (ok2 : LRunOK x2 F) (t1 t2 d1 d2 : Nat) (hn1 : LNoReq (R x1 t1)) (hn2 : LNoReq (R x2 t2))
    (hl1 : nL (R x1 t1) = true) (hl2 : nL (R x2 t2) = true)
    (hS : LSim (R x1 (t1 + 1)) (R x2 (t2 + 1))) (hO : lobs x1 (t1 + 1) = lobs x2 (t2 + 1))
    (hC : lncap x1 (t1 + 1) = lncap x2 (t2 + 1))
    (h1 : t1 < d1) (hd1 : lDn (x1 d1) = true) (hf1 : ∀ u, t1 ≤ u → u < d1 → lDn (x1 u) = false)
    (h2 : t2 < d2) (hd2 : lDn (x2 d2) = true) (hf2 : ∀ u, t2 ≤ u → u < d2 → lDn (x2 u) = false) :
    LRel x1 x2 (d1 + 1) (d2 + 1) := by
  obtain ⟨W1, dn1, dp1⟩ := winN_facts x1 F ok1 t1 d1 hn1 hl1 h1 hd1 hf1
  obtain ⟨W2, dn2, dp2⟩ := winN_facts x2 F ok2 t2 d2 hn2 hl2 h2 hd2 hf2
  have ok1w := ok1.winN t1 d1 hl1 (by omega) dp1 dn1
  have ok2w := ok2.winN t2 d2 hl2 (by omega) dp2 dn2
  have eC : (R x2 (t2 + 1)).C = (R x1 (t1 + 1)).C := (hS.C).symm
  rw [eC] at ok2w
  have c1 : LWinCtx (R x1) x1 (t1 + 1) d1 :=
    ⟨fun t => rfl, fun t _ _ => run_inv x1 F ok1 t, fun t _ _ => quiet_of _ _ (ok1.quiet t)⟩
  have c2 : LWinCtx (R x2) x2 (t2 + 1) d2 :=
    ⟨fun t => rfl, fun t _ _ => run_inv x2 F ok2 t, fun t _ _ => quiet_of _ _ (ok2.quiet t)⟩
  obtain ⟨i, o, -, sim⟩ := lwin_N (R x1) (R x2) x1 x2 (t1 + 1) d1 (t2 + 1) d2 F _ _ c1 c2 ok1w ok2w
    (W1 (t1 + 1) (by omega) (by omega)) hS
  refine ⟨sim, ?_, ?_, ?_⟩
  · have hst : lr_stR (R x1 d1) = 15#5 := (W1 d1 (by omega) (Nat.le_refl _)).1
    have hW : lWait (R x1 d1) := by simp [lWait, hst]
    have F1 := wf (R x1 d1) (x1 d1) (run_inv x1 F ok1 d1).1 hW
    exact noreq_next _ _ ((F1).1 (by rw [hst]; decide)).2.2 ((F1).2.1 (by rw [hst]; decide)).2.2 ((F1).2.2.1 (by rw [hst]; decide)).2.2 (by simp [nL, (W1 d1 (by omega) (Nat.le_refl _)).2.2.1])
      (Or.inl ((F1).1 (by rw [hst]; decide)).1) (Or.inl ((F1).2.1 (by rw [hst]; decide)).1) (Or.inl ((F1).2.2.1 (by rw [hst]; decide)).1) (Or.inr dp1)
  · rw [lobs_winN x1 F ok1 (t1 + 1) d1 (by omega) W1 dn1 dp1, lobs_winN x2 F ok2 (t2 + 1) d2 (by omega) W2 dn2 dp2,
      hO, i, o]
  · rw [lncap_win x1 (t1 + 1) d1 (by omega) (fun u a b => Or.inr (Or.inr (Or.inr (W1 u a b).1))),
      lncap_win x2 (t2 + 1) d2 (by omega) (fun u a b => Or.inr (Or.inr (Or.inr (W2 u a b).1)))]
    exact hC


theorem lcmd_parts (s : LSt) (y : LInV) (hi : ll_isIDLE s = true) (h : lIsCmd s y = false) :
    y.start = false ∧ y.loadEn = false ∧ y.mLoadEn = false := by
  simp only [lIsCmd, lxn, hi, Bool.true_and, Bool.or_eq_false_iff] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

/-- The idle-command sequences of the two runs are prefix-compatible UP TO the bounds `B1` / `B2` (only the commands
    presented before them are compared). -/
def LCmdPre (x1 x2 : Nat → LInV) (B1 B2 : Nat) : Prop :=
  ∀ T1 T2, T1 ≤ B1 → T2 ≤ B2 → lcmds x1 T1 <+: lcmds x2 T2 ∨ lcmds x2 T2 <+: lcmds x1 T1

set_option maxHeartbeats 8000000 in
/-- ONE MORE COMPLETION: from related boundaries up to the next completion (on any port) of each run. -/
theorem lnext (x1 x2 : Nat → LInV) (F : BitVec 8 → BitVec 16 → List (BitVec 8 × Bool) → List (BitVec 8))
    (ok1 : LRunOK x1 F) (ok2 : LRunOK x2 F) (B1 B2 : Nat) (hext : LCmdPre x1 x2 B1 B2) :
    ∀ m t1 t2 d1 d2, d1 < B1 → d2 < B2 → (d1 - t1) + (d2 - t2) = m → LRel x1 x2 t1 t2 → t1 ≤ d1 → t2 ≤ d2 →
      lDn (x1 d1) = true → (∀ u, t1 ≤ u → u < d1 → lDn (x1 u) = false) →
      lDn (x2 d2) = true → (∀ u, t2 ≤ u → u < d2 → lDn (x2 u) = false) → LKAgree x1 x2 d1 d2 →
      LRel x1 x2 (d1 + 1) (d2 + 1) := by
  intro m
  induction m using Nat.strongRecOn with
  | _ m ih =>
  intro t1 t2 d1 d2 hB1 hB2 hm hR h1 h2 hd1 hf1 hd2 hf2 hk
  have hI1 := run_inv x1 F ok1 t1
  have hI2 := run_inv x2 F ok2 t2
  have hn1 := hR.nreq
  have hn2 := lsim_noreq hR.sim hn1
  have hq1 := ok1.quiet t1
  have hq2 := ok2.quiet t2
  have hz1 : lDn (x1 t1) = false := ldn_q _ _ hn1 hq1
  have hz2 : lDn (x2 t2) = false := ldn_q _ _ hn2 hq2
  have hlt1 : t1 < d1 := by
    rcases Nat.lt_or_ge t1 d1 with h | h
    · exact h
    · have : t1 = d1 := by omega
      subst this; rw [hd1] at hz1; exact absurd hz1 (by decide)
  have hlt2 : t2 < d2 := by
    rcases Nat.lt_or_ge t2 d2 with h | h
    · exact h
    · have : t2 = d2 := by omega
      subst this; rw [hd2] at hz2; exact absurd hz2 (by decide)
  obtain ⟨l1, l2, l3, l4⟩ := lsim_launch hR.sim
  have lock : lxn (R x1 t1) (x1 t1) = lxn (R x2 t2) (x2 t2) →
      LSim (R x1 (t1 + 1)) (R x2 (t2 + 1)) ∧ lobs x1 (t1 + 1) = lobs x2 (t2 + 1) ∧
      lncap x1 (t1 + 1) = lncap x2 (t2 + 1) := fun hx => by
    have hS := lsim_step _ _ _ _ hI1.1 hI2.1 hR.sim hx
    refine ⟨hS, lobs_lock x1 x2 t1 t2 hI1.1 hI2.1 hn1 hn2 hq1 hq2 hR.sim hS hx hR.obs, ?_⟩
    rw [lncap_succ, lncap_succ, hR.cap, lcap_sim hR.sim]
  have nid : lr_stR (R x1 t1) ≠ 0#5 → lxn (R x1 t1) (x1 t1) = lxn (R x2 t2) (x2 t2) := fun h0 =>
    lxn_nidle x1 x2 d1 d2 hk t1 t2 hlt1 hlt2 hR.cap hI1.1 hI2.1 hR.sim hn1 hn2 hq1 hq2 h0
  by_cases hE : eL (R x1 t1) = true
  · have h0 : lr_stR (R x1 t1) ≠ 0#5 := by
      have := hI1.1.eB (by rw [(hI1.1.E.la hE).1]; decide); rw [this]; decide
    obtain ⟨hS, hO, hC⟩ := lock (nid h0)
    exact caseE x1 x2 F ok1 ok2 t1 t2 d1 d2 hn1 hn2 hE (l1 ▸ hE) hS hO hC hlt1 hd1 hf1 hlt2 hd2 hf2
  by_cases hG : gL (R x1 t1) = true
  · have h0 : lr_stR (R x1 t1) ≠ 0#5 := by
      have := hI1.1.gB (g_w_noidle (hI1.1.G.la (Bool.and_eq_true _ _ |>.mp hG).1).1); rw [this]; decide
    obtain ⟨hS, hO, hC⟩ := lock (nid h0)
    exact caseG x1 x2 F ok1 ok2 t1 t2 d1 d2 hn1 hn2 hG (l2 ▸ hG) hS hO hC hlt1 hd1 hf1 hlt2 hd2 hf2
  by_cases hK : kL (R x1 t1) = true
  · have h0 : lr_stR (R x1 t1) ≠ 0#5 := by
      have := hI1.1.kB (k_w_noidle (hI1.1.K.la (Bool.and_eq_true _ _ |>.mp hK).1).1); rw [this]; decide
    obtain ⟨hS, hO, hC⟩ := lock (nid h0)
    exact caseK x1 x2 F ok1 ok2 t1 t2 d1 d2 hn1 hn2 hK (l3 ▸ hK) hS hO hC hlt1 hd1 hf1 hlt2 hd2 hf2
  by_cases hN : nL (R x1 t1) = true
  · have h0 : lr_stR (R x1 t1) ≠ 0#5 := by
      have := (hI1.1.la hN).1; rw [this]; decide
    obtain ⟨hS, hO, hC⟩ := lock (nid h0)
    exact caseN x1 x2 F ok1 ok2 t1 t2 d1 d2 hn1 hn2 hN (l4 ▸ hN) hS hO hC hlt1 hd1 hf1 hlt2 hd2 hf2
  have le1 : eL (R x1 t1) = false := by simpa using hE
  have lg1 : gL (R x1 t1) = false := by simpa using hG
  have lk1 : kL (R x1 t1) = false := by simpa using hK
  have ln1 : nL (R x1 t1) = false := by simpa using hN
  have le2 : eL (R x2 t2) = false := l1 ▸ le1
  have lg2 : gL (R x2 t2) = false := l2 ▸ lg1
  have lk2 : kL (R x2 t2) = false := l3 ▸ lk1
  have ln2 : nL (R x2 t2) = false := l4 ▸ ln1
  have nr1 := noreq_step _ _ hn1 hq1 le1 lg1 lk1 ln1
  have nr2 := noreq_step _ _ hn2 hq2 le2 lg2 lk2 ln2
  by_cases h0 : lr_stR (R x1 t1) = 0#5
  · have h0' : lr_stR (R x2 t2) = 0#5 := by rw [← lsim_st hR.sim]; exact h0
    have hi1 : ll_isIDLE (R x1 t1) = true := by simp [ll_isIDLE, h0]
    have hi2 : ll_isIDLE (R x2 t2) = true := by simp [ll_isIDLE, h0']
    by_cases c1 : lIsCmd (R x1 t1) (x1 t1) = true
    · by_cases c2 : lIsCmd (R x2 t2) (x2 t2) = true
      · have hc : lxn (R x1 t1) (x1 t1) = lxn (R x2 t2) (x2 t2) := by
          have e1 : lcmds x1 (t1 + 1) = lcmds x1 t1 ++ [lxn (R x1 t1) (x1 t1)] := by
            unfold lcmds; rw [acc_step]; simp only [c1, ite_true]
          have e2 : lcmds x2 (t2 + 1) = lcmds x2 t2 ++ [lxn (R x2 t2) (x2 t2)] := by
            unfold lcmds; rw [acc_step]; simp only [c2, ite_true]
          have e0 : lcmds x1 t1 = lcmds x2 t2 := congrArg LObs.cm hR.obs
          have := hext (t1 + 1) (t2 + 1) (by omega) (by omega)
          rw [e1, e2, e0] at this
          exact prefix_last _ _ _ this
        obtain ⟨hS, hO, hC⟩ := lock hc
        exact ih _ (by omega) (t1 + 1) (t2 + 1) d1 d2 hB1 hB2 rfl ⟨hS, nr1, hO, hC⟩ (by omega) (by omega) hd1
          (fun u a b => hf1 u (by omega) b) hd2 (fun u a b => hf2 u (by omega) b) hk
      · have c2' : lIsCmd (R x2 t2) (x2 t2) = false := by simpa using c2
        obtain ⟨s2, l2', m2⟩ := lcmd_parts _ _ hi2 c2'
        have hold := l_idle_hold _ _ hI2.1 hI2.2 h0' s2 l2' m2 (quiet_of _ _ hq2)
        have hR' : LRel x1 x2 t1 (t2 + 1) :=
          ⟨lsim_trans hR.sim (lsim_symm hold), hn1, hR.obs.trans (lobs_hold x2 t2 hI2.1 hn2 hq2 h0' c2').symm,
           by rw [lncap_succ x2 t2, lcap_idle _ h0', hR.cap]; rfl⟩
        exact ih _ (by omega) t1 (t2 + 1) d1 d2 hB1 hB2 rfl hR' h1 (by omega) hd1 hf1 hd2
          (fun u a b => hf2 u (by omega) b) hk
    · have c1' : lIsCmd (R x1 t1) (x1 t1) = false := by simpa using c1
      obtain ⟨s1, l1', m1⟩ := lcmd_parts _ _ hi1 c1'
      have hold := l_idle_hold _ _ hI1.1 hI1.2 h0 s1 l1' m1 (quiet_of _ _ hq1)
      have hR' : LRel x1 x2 (t1 + 1) t2 :=
        ⟨lsim_trans hold hR.sim, nr1, (lobs_hold x1 t1 hI1.1 hn1 hq1 h0 c1').trans hR.obs,
         by rw [lncap_succ x1 t1, lcap_idle _ h0, ← hR.cap]; rfl⟩
      exact ih _ (by omega) (t1 + 1) t2 d1 d2 hB1 hB2 rfl hR' (by omega) h2 hd1
        (fun u a b => hf1 u (by omega) b) hd2 hf2 hk
  · obtain ⟨hS, hO, hC⟩ := lock (nid h0)
    exact ih _ (by omega) (t1 + 1) (t2 + 1) d1 d2 hB1 hB2 rfl ⟨hS, nr1, hO, hC⟩ (by omega) (by omega) hd1
      (fun u a b => hf1 u (by omega) b) hd2 (fun u a b => hf2 u (by omega) b) hk

/-- The number of completions (over the four ports) before cycle `T`. -/
def lnd (x : Nat → LInV) (T : Nat) : Nat := (ltags x T).length

theorem lnd_zero (x : Nat → LInV) : ∀ d, lnd x d = 0 → ∀ u, u < d → lDn (x u) = false := by
  intro d
  induction d with
  | zero => intro _ u h; omega
  | succ d ih =>
    intro h u hu
    unfold lnd ltags at h
    rw [acc_step] at h
    simp only [List.length_append] at h
    have h1 : lnd x d = 0 := by unfold lnd ltags; omega
    by_cases hud : u < d
    · exact ih h1 u hud
    · have : u = d := by omega
      subst this
      cases hx : lDn (x u)
      · rfl
      · rw [hx] at h; simp at h

theorem lnd_last (x : Nat → LInV) : ∀ d j, lnd x d = j + 1 →
    ∃ p, p < d ∧ lDn (x p) = true ∧ lnd x p = j ∧ ∀ u, p < u → u < d → lDn (x u) = false := by
  intro d
  induction d with
  | zero => intro j h; simp [lnd, ltags, acc] at h
  | succ d ih =>
    intro j h
    unfold lnd ltags at h
    rw [acc_step] at h
    simp only [List.length_append] at h
    by_cases hx : lDn (x d) = true
    · rw [if_pos hx] at h
      refine ⟨d, by omega, hx, by unfold lnd ltags; simp at h; omega, fun u a b => by omega⟩
    · rw [if_neg hx] at h
      simp only [List.length_nil, Nat.add_zero] at h
      obtain ⟨p, hp, hpd, hpn, hpf⟩ := ih j h
      refine ⟨p, by omega, hpd, hpn, fun u a b => ?_⟩
      by_cases hud : u < d
      · exact hpf u a hud
      · have : u = d := by omega
        subst this; simpa using hx

/-- THE HT LAYER, COMPLETION AFTER COMPLETION (see the header): for every `n`, if the two runs agree at every capture
    BEFORE their `n`-th completions (`LKAgree x1 x2 d1 d2`), then after the `n`-th completion (over the union of the
    four ports) of each run, the two states are `LSim`, no port requests, the completion was on the SAME port
    (derived, not assumed), up to there the two runs made the same requests (`ds` / `len`) on every port, had the
    same pairs accepted and received the same bytes on every port, presented the same idle commands, and made the
    same number of captures. The idle command sequences need to be prefix-compatible only up to bounds `B1 > d1`,
    `B2 > d2` (`LCmdPre`; `B = d + 1` suffices): no later command is compared, so commands that depend on this
    result are not constrained. -/
theorem l_chain_loc (x1 x2 : Nat → LInV) (F : BitVec 8 → BitVec 16 → List (BitVec 8 × Bool) → List (BitVec 8))
    (ok1 : LRunOK x1 F) (ok2 : LRunOK x2 F)
    (B1 B2 : Nat) (hext : LCmdPre x1 x2 B1 B2) :
    ∀ d1 d2, d1 < B1 → d2 < B2 → lDn (x1 d1) = true → lDn (x2 d2) = true → lnd x1 d1 = lnd x2 d2 → LKAgree x1 x2 d1 d2 →
      LSim (R x1 (d1 + 1)) (R x2 (d2 + 1)) ∧ LNoReq (R x1 (d1 + 1)) ∧ tagOf (x1 d1) = tagOf (x2 d2) ∧
      lobs x1 (d1 + 1) = lobs x2 (d2 + 1) ∧ lncap x1 (d1 + 1) = lncap x2 (d2 + 1) := by
  have key : ∀ d1 d2, d1 < B1 → d2 < B2 → lDn (x1 d1) = true → lDn (x2 d2) = true → lnd x1 d1 = lnd x2 d2 → LKAgree x1 x2 d1 d2 →
      LRel x1 x2 (d1 + 1) (d2 + 1) := by
    intro d1
    induction d1 using Nat.strongRecOn with
    | _ d1 ih =>
    intro d2 hb1 hb2 hd1 hd2 hn hka
    cases hk : lnd x1 d1 with
    | zero =>
      have z1 := lnd_zero x1 d1 hk
      have z2 := lnd_zero x2 d2 (hn ▸ hk)
      exact lnext x1 x2 F ok1 ok2 B1 B2 hext _ 0 0 d1 d2 hb1 hb2 rfl (lrel_init x1 x2) (Nat.zero_le _)
        (Nat.zero_le _) hd1 (fun u _ b => z1 u b) hd2 (fun u _ b => z2 u b) hka
    | succ j =>
      obtain ⟨p1, hp1, hpd1, hpn1, hpf1⟩ := lnd_last x1 d1 j hk
      obtain ⟨p2, hp2, hpd2, hpn2, hpf2⟩ := lnd_last x2 d2 j (hn ▸ hk)
      have hR := ih p1 hp1 p2 (by omega) (by omega) hpd1 hpd2 (by rw [hpn1, hpn2]) (lkagree_mono hka (by omega) (by omega))
      exact lnext x1 x2 F ok1 ok2 B1 B2 hext _ (p1 + 1) (p2 + 1) d1 d2 hb1 hb2 rfl hR (by omega) (by omega)
        hd1 (fun u a b => hpf1 u (by omega) b) hd2 (fun u a b => hpf2 u (by omega) b) hka
  intro d1 d2 hb1 hb2 hd1 hd2 hn hka
  have hR := key d1 d2 hb1 hb2 hd1 hd2 hn hka
  refine ⟨hR.sim, hR.nreq, ?_, hR.obs, hR.cap⟩
  have ht := congrArg LObs.tg hR.obs
  simp only [lobs] at ht
  unfold ltags at ht
  rw [acc_step, acc_step] at ht
  simp only [hd1, hd2, ite_true] at ht
  have hlen : (ltags x1 d1).length = (ltags x2 d2).length := hn
  unfold ltags at hlen
  obtain ⟨-, hb⟩ := List.append_inj ht hlen
  simpa using hb

/-- `l_chain_loc` with the command sequences compared at every length (round 3 / 4 form). -/
theorem l_chain (x1 x2 : Nat → LInV) (F : BitVec 8 → BitVec 16 → List (BitVec 8 × Bool) → List (BitVec 8))
    (ok1 : LRunOK x1 F) (ok2 : LRunOK x2 F)
    (hext : ∀ T1 T2, lcmds x1 T1 <+: lcmds x2 T2 ∨ lcmds x2 T2 <+: lcmds x1 T1) :
    ∀ d1 d2, lDn (x1 d1) = true → lDn (x2 d2) = true → lnd x1 d1 = lnd x2 d2 → LKAgree x1 x2 d1 d2 →
      LSim (R x1 (d1 + 1)) (R x2 (d2 + 1)) ∧ LNoReq (R x1 (d1 + 1)) ∧ tagOf (x1 d1) = tagOf (x2 d2) ∧
      lobs x1 (d1 + 1) = lobs x2 (d2 + 1) ∧ lncap x1 (d1 + 1) = lncap x2 (d2 + 1) :=
  fun d1 d2 => l_chain_loc x1 x2 F ok1 ok2 (d1 + 1) (d2 + 1) (fun T1 T2 _ _ => hext T1 T2) d1 d2 (by omega) (by omega)

end Sparkle.IP.PQC.Proof.LayerChain

#print axioms Sparkle.IP.PQC.Proof.LayerChain.lkagree_of_kw
#print axioms Sparkle.IP.PQC.Proof.LayerChain.lcap_sim
#print axioms Sparkle.IP.PQC.Proof.LayerChain.lncap_win
#print axioms Sparkle.IP.PQC.Proof.LayerChain.l_wait_next
#print axioms Sparkle.IP.PQC.Proof.LayerChain.done_wait
#print axioms Sparkle.IP.PQC.Proof.LayerChain.lobs_lock
#print axioms Sparkle.IP.PQC.Proof.LayerChain.lobs_hold
#print axioms Sparkle.IP.PQC.Proof.LayerChain.lxn_nidle
#print axioms Sparkle.IP.PQC.Proof.LayerChain.caseE
#print axioms Sparkle.IP.PQC.Proof.LayerChain.caseG
#print axioms Sparkle.IP.PQC.Proof.LayerChain.caseK
#print axioms Sparkle.IP.PQC.Proof.LayerChain.caseN
#print axioms Sparkle.IP.PQC.Proof.LayerChain.lnext
#print axioms Sparkle.IP.PQC.Proof.LayerChain.l_chain_loc
#print axioms Sparkle.IP.PQC.Proof.LayerChain.l_chain
