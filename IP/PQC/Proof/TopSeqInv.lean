/-
  IP.PQC.Proof.TopSeqInv — INVARIANTS OF THE TOP'S SEQUENCER and the TOP SIDE of the per-capture keygen reads of the
  HT layer (notes/pqc/shared-sponge.md, section 15.11; the obligations of 15.10.3 item 2, in the generated top's names).

  Read through the second view `TSeq` (TopSeqView.lean): `stR`, the command lets, `stNew = stNext ..`, `kdR`, and the
  explicit input records `kI0` (keygen: `start = isKG_S`, `loadEn = idle && loadEn`, read inputs `mux isRD .. lay.kRd*`)
  and `lI0` (layer: `start = isL_S`, `kRdData = kdR`).

  PROVED (kernel-checked, no `sorry`, no new axiom):
  * `seq_inv`: keygen is busy (not `IDLE`) only while the top is in `KG_W` (3), the layer only while the top is in
    `L_W` (16) (state-machine induction over the top's run; keygen's `done` only at its `IDLE`, `InvK.dn`; the layer's
    `done` / `fail` only at its `IDLE`, `LInv2.lD`, `l_fail_run`; `KG_W` / `L_W` are left only on that `done` / `fail`).
  * `cap_phase` (15.10.3 (a), (b)): at a capture cycle `t` of the top's layer, over `t - 3 .. t` the top is in `L_W`,
    `isRD` is low (keygen's read inputs are the layer's), keygen is idle without launch or running operation and
    gets no command, the layer's read address is constant. `top_kdR` ((c)): `kRdData (t + 1) = kdR (t + 1) =
    kg.rdData t`. `cap_read`: the captured word is keygen's kept memory at `t - 2` at the address formed at `t - 3`.
  * `sign_back`, `kv_inv`, `kv_hist`, `top_cap_key` ((d), top side): every capture belongs to the sign started by the
    last `cmdSignOk` at `s0` before it, and reads the kept word of keygen's state at `d`, the cycle at which the top
    saw the LAST keygen `done` before `s0` (`TopKey`); keygen gets no command from `d` to the read.
  * `top_lkagree`: `LKAgree x1 (lInAt (lI0 x)) D1 D2` from a hypothesis on the OTHER run only (`OtherKeys`: its
    paired captures return the kept word of the top's key `kWord (kState (kI0 x) d)`).
  * `sign_key`, `top_rd_read` (15.9's keygen read obligation, top side): at every sign-state cycle keygen has had no
    command since `d` and holds its state at `d` up to `nrm`; a read in the top's `RD` phase returns the kept word of
    that key at the `RD` address (`rdAddrRD`: level 12 / 14 / 13 by `segR`, index 0, byte `cR[4:0]`).
  * `fors_cmd`, `fors_copy`, `fors_copy_nocmd` (15.8's copy obligation, top side): FORS's commands are the states
    `F_S` / `LD_F` / `LD_I`, its `rdAddr` is `aR`; after the top sees FORS's `done` in `F_W` it stays in `CP_R` / `CP_F`
    until `LD_L`, so FORS gets no command from its done through every copy read.
  * `top_layer_chain_seq`, `top_layer_result_seq`: `top_layer_chain_of` / `top_layer_result_of` for the top's layer
    with `LKAgree` discharged by `top_lkagree`; left: `OtherKeys` and the command prefix up to the completion.
  NOT PROVED HERE: anything about the other (dedicated) configuration's captures; that corresponding keygen
  completions are paired with corresponding signs on the two sides (15.11).
-/
import IP.PQC.Proof.TopSeqView
import IP.PQC.Proof.KeygenIdleRd
import IP.PQC.Proof.LayerKCap
import IP.PQC.Proof.LayerResult

set_option linter.unusedVariables false

namespace Sparkle.IP.PQC.Proof.TopSeqInv

open Sparkle.Core Sparkle.Core.Domain Sparkle.Core.Signal

section K
open Sparkle.IP.PQC.Proof.KeygenStep Sparkle.IP.PQC.Proof.KeygenModel Sparkle.IP.PQC.Proof.KeygenSplit
open Sparkle.IP.PQC.Proof.DigestStep (vmux band_def bor_def bnot_def)
open scoped Sparkle.IP.PQC.Proof.DigestStep

theorem k_idle_stay (s : KSt) (x : KInV) (h0 : kr_stR s = 0#6) (hs : x.start = false) : kr_stR (kP s x) = 0#6 := by
  show kn_stR s x = 0#6
  simp [kn_stR, kl_isIDLE, kl_isKY_L, kl_isKY_W, kl_isKY_D, kl_isSEC_L, kl_isSEC_W, kl_isSEC_D, kl_isCC_L, kl_isCC_W,
    kl_isCC_D, kl_isCH_C, kl_isCH_W, kl_isCH_D, kl_isCW_L, kl_isCW_W, kl_isCW_D, kl_isPK_L, kl_isPK_W, kl_isPK_D, kl_isLF,
    kl_isND_I, kl_isND_L, kl_isND_W, kl_isND_D, kl_isSU_L, kl_isSU_W, kl_isSU_D, kl_isFO_L, kl_isFO_W, kl_isFO_D, kl_isFE,
    vmux, h0, hs]
end K

section L
open Sparkle.IP.PQC.Proof.LayerLink Sparkle.IP.PQC.Proof.LayerSplit Sparkle.IP.PQC.Proof.LayerPhi
open Sparkle.IP.PQC.Proof.DigestStep (vmux band_def bor_def bnot_def)
open scoped Sparkle.IP.PQC.Proof.DigestStep

theorem l_idle_stay (s : LSt) (x : LInV) (h0 : lr_stR s = 0#5) (hs : x.start = false) : lr_stR (lP s x) = 0#5 := by
  show ln_stR s x = 0#5
  simp [ln_stR, ll_isIDLE, ll_isE_LD, ll_isE_ST, ll_isE_W, ll_isD_LD, ll_isS_ST, ll_isS_W, ll_isCP_C, ll_isCP_M,
    ll_isL_ST, ll_isL_W, ll_isEV, ll_isPW, ll_isEV2, ll_isND_L, ll_isND_W, ll_isT_NX, ll_isT_RD, ll_isR_NX, ll_isR_RD,
    ll_isFE, ll_isFAIL, ll_isPUSH, ll_isPOP, h0, hs, vmux, band_def]

theorem l_fail_next (s : LSt) (x : LInV) (h0 : lr_stR s = 21#5) : lr_stR (lP s x) = 0#5 := by
  show ln_stR s x = 0#5
  simp [ln_stR, ll_isIDLE, ll_isE_LD, ll_isE_ST, ll_isE_W, ll_isD_LD, ll_isS_ST, ll_isS_W, ll_isCP_C, ll_isCP_M,
    ll_isL_ST, ll_isL_W, ll_isEV, ll_isPW, ll_isEV2, ll_isND_L, ll_isND_W, ll_isT_NX, ll_isT_RD, ll_isR_NX, ll_isR_RD,
    ll_isFE, ll_isFAIL, ll_isPUSH, ll_isPOP, h0, vmux, band_def]

theorem l_fail_step (s : LSt) (x : LInV) (hf : lr_failR s = true → lr_stR s = 0#5)
    (h : lr_failR (lP s x) = true) : lr_stR (lP s x) = 0#5 := by
  change ln_failR s x = true at h
  by_cases h21 : lr_stR s = 21#5
  · exact l_fail_next s x h21
  · have h21' : (lr_stR s == 21#5) = false := by simpa using h21
    simp only [ln_failR, vmux, ll_isFAIL, h21'] at h
    by_cases hi : (ll_isIDLE s &&& x.start) = true
    · rw [if_pos hi] at h; exact absurd h (by decide)
    rw [if_neg hi, if_neg (by decide)] at h
    have h0 := hf h
    have hs : x.start = false := by simpa [ll_isIDLE, h0] using hi
    exact l_idle_stay s x h0 hs

theorem l_fail_run (xs : Nat → LInV) : ∀ t, lr_failR (Sparkle.IP.PQC.Proof.LayerChain.R xs t) = true →
    lr_stR (Sparkle.IP.PQC.Proof.LayerChain.R xs t) = 0#5
  | 0 => by intro h; simp [Sparkle.IP.PQC.Proof.LayerChain.R, Sparkle.IP.PQC.Proof.Stutter.run, lS0, lL0] at h ⊢
  | t + 1 => fun h => l_fail_step _ _ (l_fail_run xs t) h
end L

section V
/-- A sign state: `RD` (4) .. `CP_L` (17). -/
def inSign (s : BitVec 5) : Prop := 4 ≤ s.toNat ∧ s.toNat ≤ 17

theorem ite_cases2 {α : Type} {c : Prop} [Decidable c] {a b v : α} (h : (if c then a else b) = v) :
    (c ∧ a = v) ∨ (¬ c ∧ b = v) := by
  by_cases hc : c
  · left; rw [if_pos hc] at h; exact ⟨hc, h⟩
  · right; rw [if_neg hc] at h; exact ⟨hc, h⟩

set_option hygiene false in
/-- Case analysis along the 27 conditions of `Sparkle.IP.PQC.Proof.TopSeqView.stNext` (hypothesis `e : <if-chain> = r`): in each branch `hc` is the
    branch condition, the `hn`s the failed ones, and `e` is substituted; `c` closes every branch. -/
macro "stn_cases " c:tactic : tactic => do
  let mut s ← `(tactic| (subst e; $c))
  for _ in [0:27] do
    s ← `(tactic| (have hh := ite_cases2 e; clear e; rcases hh with ⟨hc, e⟩ | ⟨hn, e⟩; (next => (subst e; $c)); $s))
  return s

set_option maxHeartbeats 4000000 in
/-- A sign state is entered only from a sign state or by `cmdSignOk`. -/
theorem sn_back (st : BitVec 5) (sw cClr cKg cSOk cSNo cKNo kd se df dfl fd cp ld lf l2 dl : Bool) (r : BitVec 5)
    (e : Sparkle.IP.PQC.Proof.TopSeqView.stNext st sw cClr cKg cSOk cSNo cKNo kd se df dfl fd cp ld lf l2 dl = r) (h : inSign r) :
    inSign st ∨ cSOk = true := by
  unfold Sparkle.IP.PQC.Proof.TopSeqView.stNext at e
  stn_cases first
      | exact absurd h (by unfold inSign; decide)
      | exact Or.inl h
      | exact Or.inr hc
      | (left; simp only [Bool.and_eq_true, beq_iff_eq] at hc; rw [hc.1]; unfold inSign; decide)
      | (left; simp only [beq_iff_eq] at hc; rw [hc]; unfold inSign; decide)

set_option maxHeartbeats 4000000 in
/-- `KG_S` (2) is entered only by `cmdKg`. -/
theorem sn_2 (st : BitVec 5) (sw cClr cKg cSOk cSNo cKNo kd se df dfl fd cp ld lf l2 dl : Bool) (r : BitVec 5)
    (e : Sparkle.IP.PQC.Proof.TopSeqView.stNext st sw cClr cKg cSOk cSNo cKNo kd se df dfl fd cp ld lf l2 dl = r) (h : r = 2#5) : cKg = true := by
  unfold Sparkle.IP.PQC.Proof.TopSeqView.stNext at e
  stn_cases first
      | exact absurd h (by decide)
      | exact hc
      | (exfalso; subst h; simp_all)

set_option maxHeartbeats 4000000 in
/-- `KG_W` (3) is entered only from `KG_S`, or kept in `KG_W` without keygen's `done`. -/
theorem sn_3 (st : BitVec 5) (sw cClr cKg cSOk cSNo cKNo kd se df dfl fd cp ld lf l2 dl : Bool) (r : BitVec 5)
    (e : Sparkle.IP.PQC.Proof.TopSeqView.stNext st sw cClr cKg cSOk cSNo cKNo kd se df dfl fd cp ld lf l2 dl = r) (h : r = 3#5) :
    st = 2#5 ∨ (st = 3#5 ∧ kd = false) := by
  unfold Sparkle.IP.PQC.Proof.TopSeqView.stNext at e
  stn_cases first
      | exact absurd h (by decide)
      | (left; simpa using hc)
      | (right; subst h; refine ⟨rfl, ?_⟩; cases kd; rfl; simp_all)
end V

section T
open Sparkle.IP.PQC.Proof.TopSeqView Sparkle.IP.PQC.Proof.SpArbiterTop Sparkle.IP.PQC.Proof.SpArbiterTopArb
open Sparkle.IP.PQC.Proof.SpArbiterBridge (nextOf viewOf)
open Sparkle.IP.PQC.Proof.KeygenStep Sparkle.IP.PQC.Proof.KeygenModel Sparkle.IP.PQC.Proof.KeygenSplit
open Sparkle.IP.PQC.Proof.KeygenLink (KIn kU kState kInAt)
open Sparkle.IP.PQC.Proof.LayerLink (LIn lU lState lInAt LSt LInV lS0)
open Sparkle.IP.PQC.Proof.LayerSplit Sparkle.IP.PQC.Proof.LayerPhi
open Sparkle.IP.PQC.Proof.KeygenSplit (R)

variable {dom : DomainConfig}

noncomputable section

/-- The top's sequencer state. -/
abbrev st (x : TIn dom) (t : Nat) : BitVec 5 := (tSeq x).stR.val t


/-- Outside `IDLE` no command let is high. -/
theorem cmds_off (x : TIn dom) (t : Nat) (h : st x t ≠ 1#5) :
    (tSeq x).idle.val t = false ∧ (tSeq x).cmdClr.val t = false ∧ (tSeq x).cmdKg.val t = false ∧
    (tSeq x).cmdSignOk.val t = false ∧ (tSeq x).cmdSignNo.val t = false ∧ (tSeq x).cmdKgNo.val t = false := by
  obtain ⟨c0, -, -, -, -, c1, c2, c3, c4, c5, c6, c7, -, -⟩ := sq_comb x (Signal.loop (nextOf (tI x) (tB x))) t
  have hi : (tSeq x).idle.val t = false := by rw [c0]; simpa using h
  have a1 : (tSeq x).cmdClr.val t = false := by rw [c1, hi]; rfl
  have a2 : (tSeq x).cmdKgAny.val t = false := by rw [c2, hi]; rfl
  have a3 : (tSeq x).cmdKg.val t = false := by rw [c3, a2]; rfl
  have a4 : (tSeq x).cmdSign.val t = false := by rw [c5, hi]; rfl
  have a5 : (tSeq x).cmdSignOk.val t = false := by rw [c6, a4]; rfl
  have a6 : (tSeq x).cmdSignNo.val t = false := by rw [c7, a4]; rfl
  have a7 : (tSeq x).cmdKgNo.val t = false := by rw [c4, a2]; rfl
  exact ⟨hi, a1, a3, a5, a6, a7⟩

/-- `doneLast` only in `OUT`. -/
theorem doneLast_off (x : TIn dom) (t : Nat) (h : st x t ≠ 18#5) : (tSeq x).doneLast.val t = false := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, c, -⟩ := sq_comb x (Signal.loop (nextOf (tI x) (tB x))) t
  have : (st x t == 18#5) = false := by simpa using h
  rw [c, this]; rfl

/-- The sequencer's next state outside `IDLE` and `OUT`, by the generated `stNew`. -/
theorem st_step (x : TIn dom) (t : Nat) (h1 : st x t ≠ 1#5) (h18 : st x t ≠ 18#5) :
    st x (t + 1) = stNext (st x t) ((tSeq x).sweepEnd.val t) false false false false false ((tSeq x).kg.done.val t)
      ((tSeq x).stEnd.val t) ((tSeq x).dig.found.val t) ((tSeq x).dig.fail.val t) ((tSeq x).fors.done.val t)
      ((tSeq x).cpEnd.val t) ((tSeq x).lay.done.val t) ((tSeq x).lay.fail.val t) ((tSeq x).lyR.val t == 2#2) false := by
  obtain ⟨-, a1, a2, a3, a4, a5⟩ := cmds_off x t h1
  have hd := doneLast_off x t h18
  have e := (sq_comb x (Signal.loop (nextOf (tI x) (tB x))) t).2.2.2.2.2.2.2.2.2.2.2.2.2
  show (tSeq x).stR.val (t + 1) = _
  rw [(seq_run x t).2.2.1, e, a1, a2, a3, a4, a5, hd]

theorem nx2 (sw kd se df dfl fd cp ld lf l2 : Bool) :
    stNext 2#5 sw false false false false false kd se df dfl fd cp ld lf l2 false = 3#5 := by simp [stNext]
theorem nx3 (sw se df dfl fd cp ld lf l2 : Bool) :
    stNext 3#5 sw false false false false false false se df dfl fd cp ld lf l2 false = 3#5 := by simp [stNext]
theorem nx15 (sw kd se df dfl fd cp ld lf l2 : Bool) :
    stNext 15#5 sw false false false false false kd se df dfl fd cp ld lf l2 false = 16#5 := by simp [stNext]
theorem nx16 (sw kd se df dfl fd cp l2 : Bool) :
    stNext 16#5 sw false false false false false kd se df dfl fd cp false false l2 false = 16#5 := by simp [stNext]

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
/-- The layer's `done`, `fail` and keygen read-address outputs are its registers (kernel `rfl`). -/
theorem l_outs_seq (i : LIn dom) (t : Nat) :
    (lU i).done.val t = lr_doneR (lState i t) ∧ (lU i).fail.val t = lr_failR (lState i t) ∧
    (lU i).kRdLevel.val t = lr_kLvR (lState i t) ∧ (lU i).kRdIdx.val t = lr_kIxR (lState i t) ∧
    (lU i).kRdByte.val t = lr_kBR (lState i t) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> kernel_rfl'

/-- The top's keygen and layer instances in the sequencer view. -/
theorem seq_kg (x : TIn dom) : (tSeq x).kg = kU (kI0 x) :=
  (sq_units x (Signal.loop (nextOf (tI x) (tB x)))).2.2.1.trans (seq_units x).1
theorem seq_lay (x : TIn dom) : (tSeq x).lay = lU (lI0 x) :=
  (sq_units x (Signal.loop (nextOf (tI x) (tB x)))).2.2.2.trans (seq_units x).2.1

theorem kg_done (x : TIn dom) (t : Nat) : (tSeq x).kg.done.val t = kr_doneR (kState (kI0 x) t) := by
  rw [seq_kg]; exact congrArg (fun p => p.2.1) (Sparkle.IP.PQC.Proof.KeygenResult.k_outs (kI0 x) t).1
theorem kg_rd (x : TIn dom) (t : Nat) : (tSeq x).kg.rdData.val t = kl_memByte2 (kState (kI0 x) t) := by
  rw [seq_kg]; exact (Sparkle.IP.PQC.Proof.KeygenResult.k_outs (kI0 x) t).2
theorem lay_df (x : TIn dom) (t : Nat) :
    (tSeq x).lay.done.val t = lr_doneR (lState (lI0 x) t) ∧ (tSeq x).lay.fail.val t = lr_failR (lState (lI0 x) t) := by
  rw [seq_lay]; exact ⟨(l_outs_seq _ t).1, (l_outs_seq _ t).2.1⟩

theorem k_state_step (i : KIn dom) (t : Nat) : kState i (t + 1) = kP (kState i t) (kInAt i t) := by
  rw [← Sparkle.IP.PQC.Proof.TopKeygenChain.k_R, ← Sparkle.IP.PQC.Proof.TopKeygenChain.k_R]; rfl
theorem k_state_zero (i : KIn dom) : kr_stR (kState i 0) = 0#6 := by
  rw [← Sparkle.IP.PQC.Proof.TopKeygenChain.k_R]; rfl
theorem l_state_zero (i : LIn dom) : lr_stR (lState i 0) = 0#5 := by
  rw [← Sparkle.IP.PQC.Proof.TopLayerInv.l_R]; rfl

theorem kg_start (x : TIn dom) (t : Nat) : (kInAt (kI0 x) t).start = (st x t == 2#5) :=
  (sq_comb x (Signal.loop (nextOf (tI x) (tB x))) t).2.1
theorem lay_start (x : TIn dom) (t : Nat) : (lInAt (lI0 x) t).start = (st x t == 15#5) :=
  (sq_comb x (Signal.loop (nextOf (tI x) (tB x))) t).2.2.2.2.1

/-- Keygen stays idle while the top is not in `KG_S`. -/
theorem kidle_next (x : TIn dom) (t : Nat) (h0 : kr_stR (kState (kI0 x) t) = 0#6) (h2 : st x t ≠ 2#5) :
    kr_stR (kState (kI0 x) (t + 1)) = 0#6 := by
  rw [k_state_step]; exact k_idle_stay _ _ h0 (by rw [kg_start]; simpa using h2)
/-- The layer stays idle while the top is not in `L_S`. -/
theorem lidle_next (x : TIn dom) (t : Nat) (h0 : lr_stR (lState (lI0 x) t) = 0#5) (h15 : st x t ≠ 15#5) :
    lr_stR (lState (lI0 x) (t + 1)) = 0#5 := by
  rw [Sparkle.IP.PQC.Proof.TopLayerInv.l_state_step]; exact l_idle_stay _ _ h0 (by rw [lay_start]; simpa using h15)

/-- The layer's control invariants in the top (no hypothesis): `LInv`, `LInv2` and `failR` only while idle. -/
theorem lay_invs (x : TIn dom) (t : Nat) :
    Sparkle.IP.PQC.Proof.LayerInv.LInv (lState (lI0 x) t) ∧ Sparkle.IP.PQC.Proof.LayerHold.LInv2 (lState (lI0 x) t) ∧
    (lr_failR (lState (lI0 x) t) = true → lr_stR (lState (lI0 x) t) = 0#5) := by
  obtain ⟨-, hlay, -, h3, h4, h5, h6⟩ := seq_units x
  have hq := Sparkle.IP.PQC.Proof.TopLayerInv.top_layer_quiet_of x (fun _ => false) (fun _ _ _ => []) (lI0 x) hlay
    h3 h4 h5 h6
  have e : ∀ t, Sparkle.IP.PQC.Proof.Stutter.run lP lS0 (lInAt (lI0 x)) t = lState (lI0 x) t :=
    fun t => Sparkle.IP.PQC.Proof.TopLayerInv.l_R _ t
  have h := Sparkle.IP.PQC.Proof.LayerHold.l_inv2_run (lInAt (lI0 x)) (fun t => by rw [e]; exact hq t) t
  rw [e] at h
  have hf := l_fail_run (lInAt (lI0 x)) t
  simp only [Sparkle.IP.PQC.Proof.LayerChain.R, e] at hf
  exact ⟨h.1, h.2, hf⟩

/-- THE SEQUENCER INVARIANT: keygen is busy only while the top is in `KG_W` (3), the layer only while the top is in
    `L_W` (16). Hypothesis: keygen's port gives `done` only while keygen requests (`KRunOK.quiet`; in the top it holds
    under the sponge contract, `top_keygen_runOK_of`), which gives keygen's `InvK` (its `done` pulse only at `IDLE`). -/
theorem seq_inv (x : TIn dom)
    (hq : ∀ t, kReq (Sparkle.IP.PQC.Proof.KeygenSplit.R (kInAt (kI0 x)) t) = false → (kInAt (kI0 x) t).dn = false) :
    ∀ t, (kr_stR (kState (kI0 x) t) ≠ 0#6 → st x t = 3#5) ∧ (lr_stR (lState (lI0 x) t) ≠ 0#5 → st x t = 16#5) := by
  have hK : ∀ t, InvK (kState (kI0 x) t) := fun t => by
    rw [← Sparkle.IP.PQC.Proof.TopKeygenChain.k_R]; exact Sparkle.IP.PQC.Proof.KeygenSplit.run_invK _ hq t
  intro t
  induction t with
  | zero => exact ⟨fun h => absurd (k_state_zero _) h, fun h => absurd (l_state_zero _) h⟩
  | succ t ih =>
    obtain ⟨hk, hl⟩ := ih
    have kI : st x t ≠ 3#5 → kr_stR (kState (kI0 x) t) = 0#6 := fun h =>
      Classical.byContradiction fun c => h (hk c)
    have lI : st x t ≠ 16#5 → lr_stR (lState (lI0 x) t) = 0#5 := fun h =>
      Classical.byContradiction fun c => h (hl c)
    by_cases h2 : st x t = 2#5
    · have e : st x (t + 1) = 3#5 := by
        rw [st_step x t (by rw [h2]; decide) (by rw [h2]; decide), h2]; exact nx2 _ _ _ _ _ _ _ _ _ _
      exact ⟨fun _ => e, fun h => absurd (lidle_next x t (lI (by rw [h2]; decide)) (by rw [h2]; decide)) h⟩
    by_cases h3 : st x t = 3#5
    · refine ⟨fun h => ?_, fun h => absurd (lidle_next x t (lI (by rw [h3]; decide)) (by rw [h3]; decide)) h⟩
      cases hd : (tSeq x).kg.done.val t
      · rw [st_step x t (by rw [h3]; decide) (by rw [h3]; decide), h3, hd]; exact nx3 _ _ _ _ _ _ _ _ _
      · rw [kg_done] at hd
        exact absurd (kidle_next x t ((hK t).dn hd) (by rw [h3]; decide)) h
    by_cases h15 : st x t = 15#5
    · have e : st x (t + 1) = 16#5 := by
        rw [st_step x t (by rw [h15]; decide) (by rw [h15]; decide), h15]; exact nx15 _ _ _ _ _ _ _ _ _ _
      exact ⟨fun h => absurd (kidle_next x t (kI h3) (by rw [h15]; decide)) h, fun _ => e⟩
    by_cases h16 : st x t = 16#5
    · refine ⟨fun h => absurd (kidle_next x t (kI h3) (by rw [h16]; decide)) h, fun h => ?_⟩
      obtain ⟨-, i2, iF⟩ := lay_invs x t
      cases hd : (tSeq x).lay.done.val t
      · cases hf : (tSeq x).lay.fail.val t
        · rw [st_step x t (by rw [h16]; decide) (by rw [h16]; decide), h16, hd, hf]; exact nx16 _ _ _ _ _ _ _ _
        · rw [(lay_df x t).2] at hf
          exact absurd (lidle_next x t (iF hf) (by rw [h16]; decide)) h
      · rw [(lay_df x t).1] at hd
        exact absurd (lidle_next x t (i2.lD hd) (by rw [h16]; decide)) h
    exact ⟨fun h => absurd (kidle_next x t (kI h3) h2) h, fun h => absurd (lidle_next x t (lI h16) h15) h⟩

/-- The sequencer's next state, with the command lets as they are (`stNew`, `sq_comb`). -/
theorem st_step_gen (x : TIn dom) (t : Nat) :
    st x (t + 1) = stNext (st x t) ((tSeq x).sweepEnd.val t) ((tSeq x).cmdClr.val t) ((tSeq x).cmdKg.val t)
      ((tSeq x).cmdSignOk.val t) ((tSeq x).cmdSignNo.val t) ((tSeq x).cmdKgNo.val t) ((tSeq x).kg.done.val t)
      ((tSeq x).stEnd.val t) ((tSeq x).dig.found.val t) ((tSeq x).dig.fail.val t) ((tSeq x).fors.done.val t)
      ((tSeq x).cpEnd.val t) ((tSeq x).lay.done.val t) ((tSeq x).lay.fail.val t) ((tSeq x).lyR.val t == 2#2)
      ((tSeq x).doneLast.val t) := by
  show (tSeq x).stR.val (t + 1) = _
  rw [(seq_run x t).2.2.1]; exact (sq_comb x (Signal.loop (nextOf (tI x) (tB x))) t).2.2.2.2.2.2.2.2.2.2.2.2.2

theorem st_zero (x : TIn dom) : st x 0 = 0#5 := (seq_run x 0).1

theorem idle_eq (x : TIn dom) (t : Nat) : (tSeq x).idle.val t = (st x t == 1#5) :=
  (sq_comb x (Signal.loop (nextOf (tI x) (tB x))) t).1

/-- `cmdSignOk` (a sign is started): the top is `IDLE`, the key is valid, no seed byte is loaded. -/
theorem signOk_facts (x : TIn dom) (t : Nat) (h : (tSeq x).cmdSignOk.val t = true) :
    st x t = 1#5 ∧ (tSeq x).keyValidR.val t = true ∧ x.loadEn.val t = false := by
  obtain ⟨c0, -, -, -, -, -, -, -, -, c5, c6, -, -, -⟩ := sq_comb x (Signal.loop (nextOf (tI x) (tB x))) t
  rw [c6] at h
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
  obtain ⟨⟨hs, hk⟩, hl⟩ := h
  rw [c5] at hs
  simp only [Bool.and_eq_true] at hs
  have hi := hs.1.1.1
  rw [c0] at hi
  exact ⟨by simpa using hi, hk, by simpa using hl⟩

theorem inSign_ne {s : BitVec 5} (h : inSign s) : s ≠ 1#5 ∧ s ≠ 2#5 ∧ s ≠ 3#5 := by
  obtain ⟨h1, -⟩ := h
  refine ⟨fun e => ?_, fun e => ?_, fun e => ?_⟩ <;> (subst e; simp at h1)

/-- THE SIGN START OF A SIGN STATE: a sign state (`RD` .. `CP_L`) at `t` is reached from a `cmdSignOk` at some `s0 < t`
    through sign states only. -/
theorem sign_back (x : TIn dom) : ∀ t, inSign (st x t) →
    ∃ s0, s0 < t ∧ (tSeq x).cmdSignOk.val s0 = true ∧ ∀ u, s0 < u → u ≤ t → inSign (st x u) := by
  intro t
  induction t with
  | zero => intro h; rw [st_zero] at h; exact absurd h (by unfold inSign; decide)
  | succ t ih =>
    intro h
    rcases sn_back _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (st_step_gen x t).symm h with hs | hs
    · obtain ⟨s0, a, b, c⟩ := ih hs
      exact ⟨s0, by omega, b, fun u h1 h2 => if e : u = t + 1 then e ▸ h else c u h1 (by omega)⟩
    · exact ⟨t, by omega, hs, fun u h1 h2 => by rw [show u = t + 1 by omega]; exact h⟩

/-- The key is invalid while keygen is started or running (`KG_S`, `KG_W`). -/
theorem kv_inv (x : TIn dom) : ∀ t, (st x t = 2#5 ∨ st x t = 3#5) → (tSeq x).keyValidR.val t = false := by
  intro t
  induction t with
  | zero => intro h; rw [st_zero] at h; rcases h with h | h <;> exact absurd h (by decide)
  | succ t ih =>
    intro h
    rw [(seq_run x t).2.2.2.2]
    cases c1 : (tSeq x).cmdClr.val t
    · cases c2 : ((tSeq x).idle.val t && x.loadEn.val t)
      · cases c3 : (tSeq x).cmdKg.val t
        · simp only [Bool.false_eq_true, ↓reduceIte]
          have e := (st_step_gen x t).symm
          rw [c1, c3] at e
          rcases h with h | h
          · exact absurd (sn_2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ e h) (by decide)
          · have hW : (tSeq x).isKG_W.val t = (st x t == 3#5) :=
              (sq_comb x (Signal.loop (nextOf (tI x) (tB x))) t).2.2.1
            rcases sn_3 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ e h with h2 | ⟨h3, hd⟩
            · rw [hW, h2]; simpa using ih (Or.inl h2)
            · rw [hW, h3, hd]; simpa using ih (Or.inr h3)
        · simp
      · simp
    · simp

/-- THE KEYGEN HISTORY OF A VALID KEY: if the key is valid at `s`, there is a cycle `d < s` at which the top was in
    `KG_W` and saw keygen's `done`, and over `d + 1 .. s - 1` the top was never in `KG_S` / `KG_W` and presented no
    seed byte to keygen (`idle && loadEn` low). -/
theorem kv_hist (x : TIn dom) : ∀ s, (tSeq x).keyValidR.val s = true →
    ∃ d, d < s ∧ st x d = 3#5 ∧ (tSeq x).kg.done.val d = true ∧
      ∀ u, d < u → u < s → st x u ≠ 2#5 ∧ st x u ≠ 3#5 ∧ ((tSeq x).idle.val u && x.loadEn.val u) = false := by
  intro s
  induction s with
  | zero => intro h; rw [(seq_run x 0).2.1] at h; exact absurd h (by decide)
  | succ s ih =>
    intro h
    rw [(seq_run x s).2.2.2.2] at h
    cases c1 : (tSeq x).cmdClr.val s
    · cases c2 : ((tSeq x).idle.val s && x.loadEn.val s)
      · cases c3 : (tSeq x).cmdKg.val s
        · simp only [c1, c2, c3, Bool.false_eq_true, ↓reduceIte] at h
          cases c4 : ((tSeq x).isKG_W.val s && (tSeq x).kg.done.val s)
          · simp only [c4, Bool.false_eq_true, ↓reduceIte] at h
            obtain ⟨d, a, b, c, e⟩ := ih h
            refine ⟨d, by omega, b, c, fun u h1 h2 => ?_⟩
            by_cases hu : u = s
            · subst hu
              have := kv_inv x u
              refine ⟨fun e2 => ?_, fun e3 => ?_, c2⟩
              · rw [this (Or.inl e2)] at h; exact absurd h (by decide)
              · rw [this (Or.inr e3)] at h; exact absurd h (by decide)
            · exact e u h1 (by omega)
          · simp only [Bool.and_eq_true] at c4
            have hW : (tSeq x).isKG_W.val s = (st x s == 3#5) :=
              (sq_comb x (Signal.loop (nextOf (tI x) (tB x))) s).2.2.1
            rw [hW] at c4
            exact ⟨s, by omega, by simpa using c4.1, c4.2, fun u h1 h2 => absurd h2 (by omega)⟩
        · simp [c1, c2, c3] at h
      · simp [c1, c2] at h
    · simp [c1] at h

/-- No keygen command at `u` (`start` = `isKG_S`, `loadEn` = `idle && loadEn`). -/
theorem k_nocmd (x : TIn dom) (u : Nat) (h2 : st x u ≠ 2#5)
    (hl : ((tSeq x).idle.val u && x.loadEn.val u) = false) :
    Sparkle.IP.PQC.Proof.KeygenResult.kNoCmd (kInAt (kI0 x) u) :=
  ⟨by rw [kg_start]; simpa using h2, hl⟩

/-- Keygen's `rdData` one cycle before is what the layer gets (15.10.3 (c)): `kdR <~ kg.rdData` and the layer's
    `kRdData` argument is `kdR`. -/
theorem top_kdR (x : TIn dom) (t : Nat) :
    (lInAt (lI0 x) (t + 1)).kRdData = (tSeq x).kdR.val (t + 1) ∧
    (tSeq x).kdR.val (t + 1) = (kU (kI0 x)).rdData.val t := by
  refine ⟨rfl, ?_⟩
  rw [(seq_run x t).2.2.2.1, seq_kg]

/-- Keygen's port gives `done` only while keygen requests: `KRunOK.quiet` of `top_keygen_runOK_of` (under the sponge
    contract `Svc.OK` + `SvcOrdered` of the top's shared sponge). -/
theorem top_kq (x : TIn dom) (busy : Nat → Bool)
    (F : BitVec 8 → BitVec 16 → List (BitVec 8 × Bool) → List (BitVec 8))
    (hS : (tArb (tInt x) busy F).S.OK) (hO : Sparkle.IP.PQC.Proof.ClientContract.SvcOrdered (tArb (tInt x) busy F).S) :
    ∀ t, kReq (R (kInAt (kI0 x)) t) = false → (kInAt (kI0 x) t).dn = false := by
  obtain ⟨hkg, -, hp, -⟩ := seq_units x
  have ok := Sparkle.IP.PQC.Proof.TopKeygenChain.top_keygen_runOK_of x busy F hS hO (kI0 x) hkg hp
  exact fun t h => (ok.quiet t h).2

/-- THE PHASE OF A CAPTURE (15.10.3 (a), (b)): at a capture cycle `t` of the top's layer (`t >= 3`), over
    `t - 3 .. t` the top is in `L_W` (16), so NOT in `RD` (`isRD` low: keygen's read inputs are the layer's
    `kRdLevel` / `kRdIdx` / `kRdByte`), keygen is idle with no launch and no running operation and gets no command
    (`kNoCmd`), and the layer's keygen read address is that of `t`. -/
theorem cap_phase (x : TIn dom) (hq : ∀ t, kReq (R (kInAt (kI0 x)) t) = false → (kInAt (kI0 x) t).dn = false)
    (t : Nat) (hc : Sparkle.IP.PQC.Proof.LayerKRead.lCap (lState (lI0 x) t) = true) :
    3 ≤ t ∧ ∀ j, j ≤ 3 → st x (t - j) = 16#5 ∧ (tSeq x).isRD.val (t - j) = false ∧
      kr_stR (kState (kI0 x) (t - j)) = 0#6 ∧ kr_launchR (kState (kI0 x) (t - j)) = false ∧
      kr_opRunR (kState (kI0 x) (t - j)) = false ∧
      Sparkle.IP.PQC.Proof.KeygenResult.kNoCmd (kInAt (kI0 x) (t - j)) ∧
      Sparkle.IP.PQC.Proof.LayerChain.lKAddr (lState (lI0 x) (t - j)) =
        Sparkle.IP.PQC.Proof.LayerChain.lKAddr (lState (lI0 x) t) := by
  obtain ⟨h3, -, hh⟩ := Sparkle.IP.PQC.Proof.LayerKCap.l_cap_circuit (lI0 x) t hc
  have hnz : lr_stR (lState (lI0 x) t) ≠ 0#5 := by
    simp only [Sparkle.IP.PQC.Proof.LayerKRead.lCap, ll_isT_RD, ll_isR_RD, Bool.and_eq_true, Bool.or_eq_true,
      beq_iff_eq] at hc
    rcases hc.1 with e | e <;> rw [e] <;> decide
  refine ⟨h3, fun j hj => ?_⟩
  obtain ⟨a1, a2, a3, a4⟩ := hh j hj
  have hs : st x (t - j) = 16#5 := (seq_inv x hq (t - j)).2 (by rw [a1]; exact hnz)
  have hk : kr_stR (kState (kI0 x) (t - j)) = 0#6 :=
    Classical.byContradiction fun c => by have := (seq_inv x hq (t - j)).1 c; rw [hs] at this; exact absurd this (by decide)
  have hk' : kr_stR (R (kInAt (kI0 x)) (t - j)) = 0#6 := by rw [Sparkle.IP.PQC.Proof.TopKeygenChain.k_R]; exact hk
  obtain ⟨hla, hop, -⟩ := Sparkle.IP.PQC.Proof.KeygenResult.idle_ctl _ hq _ hk'
  rw [Sparkle.IP.PQC.Proof.TopKeygenChain.k_R] at hla hop
  refine ⟨hs, ?_, hk, hla, hop, k_nocmd x _ (by rw [hs]; decide) (by rw [idle_eq, hs]; rfl), ?_⟩
  · rw [(sq_comb x (Signal.loop (nextOf (tI x) (tB x))) (t - j)).2.2.2.1]; show (st x (t - j) == 4#5) = false; rw [hs]; rfl
  · simp only [Sparkle.IP.PQC.Proof.LayerChain.lKAddr, a2, a3, a4]

/-- A keygen read input with the given read address (the other fields are not read by `kl_rdAddr`, `rdAddr_in`). -/
def kv (a : BitVec 5 × BitVec 10 × BitVec 5) : KInV :=
  ⟨false, 0#4, false, 0#8, a.1, a.2.1, a.2.2, false, false, 0#8, false⟩

/-- The kept word an idle keygen in state `s` returns for the layer read address `a` (`k_rd_port`). -/
def kWord (s : KSt) (a : BitVec 5 × BitVec 10 × BitVec 5) : BitVec 8 :=
  Sparkle.IP.PQC.Proof.KeygenSplit.keptRdAt s (kl_rdAddr s (kv a))

theorem kWord_nrm (s : KSt) (a : BitVec 5 × BitVec 10 × BitVec 5) : kWord (nrm s) a = kWord s a := rfl

/-- THE WORD A CAPTURE READS: at a capture cycle `t` of the top's layer, `kRdData` is keygen's kept memory at `t - 2`
    at the address formed at `t - 3` from the layer's read address (`kdR`, `k_rd_port`, `cap_phase`). -/
theorem cap_read (x : TIn dom) (hq : ∀ t, kReq (R (kInAt (kI0 x)) t) = false → (kInAt (kI0 x) t).dn = false)
    (t : Nat) (hc : Sparkle.IP.PQC.Proof.LayerKRead.lCap (lState (lI0 x) t) = true) :
    (lInAt (lI0 x) t).kRdData = Sparkle.IP.PQC.Proof.KeygenSplit.keptRdAt (kState (kI0 x) (t - 2))
      (kl_rdAddr (kState (kI0 x) (t - 3)) (kv (Sparkle.IP.PQC.Proof.LayerChain.lKAddr (lState (lI0 x) t)))) := by
  obtain ⟨h3, hp⟩ := cap_phase x hq t hc
  obtain ⟨hs, hrd, hk, hla, hop, -, ha⟩ := hp 3 (by omega)
  obtain ⟨c, rfl⟩ : ∃ c, t = c + 3 := ⟨t - 3, by omega⟩
  simp only [show c + 3 - 3 = c by omega, show c + 3 - 2 = c + 1 by omega] at *
  have e1 := top_kdR x (c + 2)
  rw [show c + 2 + 1 = c + 3 by omega] at e1
  rw [e1.1, e1.2, (Sparkle.IP.PQC.Proof.KeygenResult.k_outs (kI0 x) _).2]
  rw [← Sparkle.IP.PQC.Proof.TopKeygenChain.k_R] at hk hla hop ⊢
  rw [← Sparkle.IP.PQC.Proof.TopKeygenChain.k_R, ← Sparkle.IP.PQC.Proof.TopKeygenChain.k_R]
  rw [Sparkle.IP.PQC.Proof.KeygenSplit.k_rd_port _ c hk hla hop]
  simp only [Sparkle.IP.PQC.Proof.LayerChain.lKAddr, Prod.mk.injEq] at ha
  obtain ⟨ha1, ha2, ha3⟩ := ha
  congr 1
  apply Sparkle.IP.PQC.Proof.KeygenResult.rdAddr_in
  · show (if (tSeq x).isRD.val c = true then _ else (tSeq x).lay.kRdLevel.val c) = _
    rw [hrd, seq_lay, (l_outs_seq _ c).2.2.1]; exact ha1
  · show (if (tSeq x).isRD.val c = true then _ else (tSeq x).lay.kRdIdx.val c) = _
    rw [hrd, seq_lay, (l_outs_seq _ c).2.2.2.1]; exact ha2
  · show (if (tSeq x).isRD.val c = true then _ else (tSeq x).lay.kRdByte.val c) = _
    rw [hrd, seq_lay, (l_outs_seq _ c).2.2.2.2]; exact ha3

/-- The key history of a sign-state cycle `u` in the top: the sign that contains it was started by `cmdSignOk` at
    `s0 < u` (sign states only over `s0 + 1 .. u`), and its key comes from the keygen run whose `done` the top saw at
    `d < s0` in `KG_W` (keygen idle at `d`; the top never in `KG_S` / `KG_W` over `d + 1 .. s0 - 1`, so `d` is the
    LAST keygen completion before the sign start). -/
def SignKey (x : TIn dom) (u s0 d : Nat) : Prop :=
  d < s0 ∧ s0 < u ∧ st x s0 = 1#5 ∧ (tSeq x).cmdSignOk.val s0 = true ∧
  (∀ v, s0 < v → v ≤ u → inSign (st x v)) ∧ st x d = 3#5 ∧ (tSeq x).kg.done.val d = true ∧
  kr_stR (kState (kI0 x) d) = 0#6 ∧ (∀ v, d < v → v < s0 → st x v ≠ 2#5 ∧ st x v ≠ 3#5)

/-- The key history of a capture at `t`: `SignKey`, and the sign started more than three cycles before. -/
def TopKey (x : TIn dom) (t s0 d : Nat) : Prop := SignKey x t s0 d ∧ s0 + 3 < t

theorem keptRdAt_nrm (s : KSt) (a : BitVec 16) :
    Sparkle.IP.PQC.Proof.KeygenSplit.keptRdAt (nrm s) a = Sparkle.IP.PQC.Proof.KeygenSplit.keptRdAt s a := rfl

/-- KEYGEN DURING A SIGN (the sequencer side of 15.9's read obligation and of 15.10.3 (b), (d)): at every sign-state
    cycle `u`, with `s0` / `d` of `SignKey`, keygen gets NO command over `d .. u` and its state over `d .. u + 1` is its
    state at `d` (its first idle cycle after its last completion) up to `nrm` (kept banks, `bR`, idle). -/
theorem sign_key (x : TIn dom) (hq : ∀ t, kReq (R (kInAt (kI0 x)) t) = false → (kInAt (kI0 x) t).dn = false)
    (u : Nat) (hsig : inSign (st x u)) :
    ∃ s0 d, SignKey x u s0 d ∧ (∀ v, d ≤ v → v ≤ u → Sparkle.IP.PQC.Proof.KeygenResult.kNoCmd (kInAt (kI0 x) v)) ∧
      ∀ m, d + m ≤ u + 1 → nrm (kState (kI0 x) (d + m)) = nrm (kState (kI0 x) d) := by
  obtain ⟨s0, hs0t, hok, hrange⟩ := sign_back x u hsig
  obtain ⟨hs1, hkv, hl0⟩ := signOk_facts x s0 hok
  obtain ⟨d, hds, hd3, hdd, hdr⟩ := kv_hist x s0 hkv
  have hK : InvK (kState (kI0 x) d) := by
    rw [← Sparkle.IP.PQC.Proof.TopKeygenChain.k_R]; exact Sparkle.IP.PQC.Proof.KeygenSplit.run_invK _ hq d
  have hd0 : kr_stR (kState (kI0 x) d) = 0#6 := hK.dn (by rw [← kg_done]; exact hdd)
  have nocmd : ∀ v, d ≤ v → v ≤ u → Sparkle.IP.PQC.Proof.KeygenResult.kNoCmd (kInAt (kI0 x) v) := by
    intro v h1 h2
    by_cases a : v = d
    · subst a; exact k_nocmd x _ (by rw [hd3]; decide) (by rw [idle_eq, hd3]; rfl)
    by_cases b : v < s0
    · obtain ⟨n2, -, nl⟩ := hdr v (by omega) b
      exact k_nocmd x _ n2 nl
    by_cases c : v = s0
    · rw [c]; exact k_nocmd x _ (by rw [hs1]; decide) (by rw [hl0]; simp)
    · obtain ⟨n1, n2, -⟩ := inSign_ne (hrange v (by omega) (by omega))
      exact k_nocmd x _ n2 (by rw [idle_eq]; simp [n1])
  have hd0' : kr_stR (R (kInAt (kI0 x)) d) = 0#6 := by rw [Sparkle.IP.PQC.Proof.TopKeygenChain.k_R]; exact hd0
  refine ⟨s0, d, ⟨hds, hs0t, hs1, hok, hrange, hd3, hdd, hd0, fun v a b => ⟨(hdr v a b).1, (hdr v a b).2.1⟩⟩,
    nocmd, fun m hm => ?_⟩
  have r := Sparkle.IP.PQC.Proof.KeygenResult.k_idle_run _ hq d hd0' m (fun j hj => nocmd (d + j) (by omega) (by omega))
  rw [Sparkle.IP.PQC.Proof.TopKeygenChain.k_R, Sparkle.IP.PQC.Proof.TopKeygenChain.k_R] at r
  exact r

/-- THE TOP SIDE OF THE PER-CAPTURE KEYGEN READS (15.10.3 (a)-(d), top side): every capture of the top's layer at `t`
    reads, at its address, the kept word of keygen's state at `d`, where `s0` / `d` are the sign start and the last
    keygen completion before it (`TopKey`); keygen's state at the read is that state up to `nrm` (no command from
    `d` to the read). Hypothesis: keygen's port is quiet outside requests (`top_kq`). -/
theorem top_cap_key (x : TIn dom) (hq : ∀ t, kReq (R (kInAt (kI0 x)) t) = false → (kInAt (kI0 x) t).dn = false)
    (t : Nat) (hc : Sparkle.IP.PQC.Proof.LayerKRead.lCap (lState (lI0 x) t) = true) :
    ∃ s0 d, TopKey x t s0 d ∧
      (lInAt (lI0 x) t).kRdData = kWord (kState (kI0 x) d) (Sparkle.IP.PQC.Proof.LayerChain.lKAddr (lState (lI0 x) t)) ∧
      nrm (kState (kI0 x) (t - 2)) = nrm (kState (kI0 x) d) := by
  obtain ⟨h3, hp⟩ := cap_phase x hq t hc
  have hsig : inSign (st x t) := by
    have := (hp 0 (by omega)).1; rw [Nat.sub_zero] at this; rw [this]; unfold inSign; decide
  obtain ⟨s0, d, hk, -, hn⟩ := sign_key x hq t hsig
  have hs0t := hk.2.1
  have hds := hk.1
  have hs03 : s0 + 3 < t := by
    apply Classical.byContradiction
    intro hc'
    have e := (hp (t - s0) (by omega)).1
    rw [show t - (t - s0) = s0 by omega, hk.2.2.1] at e
    exact absurd e (by decide)
  have r2 := hn (t - 2 - d) (by omega)
  have r3 := hn (t - 3 - d) (by omega)
  rw [show d + (t - 2 - d) = t - 2 by omega] at r2
  rw [show d + (t - 3 - d) = t - 3 by omega] at r3
  refine ⟨s0, d, ⟨hk, hs03⟩, ?_, r2⟩
  rw [cap_read x hq t hc, ← keptRdAt_nrm, ← Sparkle.IP.PQC.Proof.KeygenResult.rdAddr_nrm, r2, r3, ← kWord_nrm]
  rfl

/-- The address the top's `RD` phase reads (`isRD`: `rdLevel` 12 / 14 / 13 by `segR`, `rdIdx` 0, `rdByte` = `cR[4:0]`). -/
def rdAddrRD (x : TIn dom) (u : Nat) : BitVec 5 × BitVec 10 × BitVec 5 :=
  (if (tSeq x).segR.val u == 0#3 then 12#5 else if (tSeq x).segR.val u == 1#3 then 14#5 else 13#5, 0#10,
   ((tSeq x).cR.val u).extractLsb' 0 5)

set_option maxHeartbeats 4000000 in
/-- KEYGEN READS OF THE TOP'S `RD` PHASE (15.9's read obligation, top side): a read presented in `RD` at `u` returns
    two cycles later the kept word of the key of the sign (keygen's state at `d`, `SignKey`) at the `RD` address. -/
theorem top_rd_read (x : TIn dom) (hq : ∀ t, kReq (R (kInAt (kI0 x)) t) = false → (kInAt (kI0 x) t).dn = false)
    (u : Nat) (h4 : st x u = 4#5) :
    ∃ s0 d, SignKey x u s0 d ∧ (kU (kI0 x)).rdData.val (u + 2) = kWord (kState (kI0 x) d) (rdAddrRD x u) := by
  have hsig : inSign (st x u) := by rw [h4]; unfold inSign; decide
  obtain ⟨s0, d, hk, -, hn⟩ := sign_key x hq u hsig
  have hdu : d ≤ u := by have := hk.1; have := hk.2.1; omega
  have r0 := hn (u - d) (by omega)
  have r1 := hn (u + 1 - d) (by omega)
  rw [show d + (u - d) = u by omega] at r0
  rw [show d + (u + 1 - d) = u + 1 by omega] at r1
  refine ⟨s0, d, hk, ?_⟩
  have hst : kr_stR (kState (kI0 x) u) = 0#6 := by
    have := congrArg kr_stR r0
    change kr_stR (kState (kI0 x) u) = kr_stR (kState (kI0 x) d) at this
    rw [this]; exact hk.2.2.2.2.2.2.2.1
  have hst' : kr_stR (R (kInAt (kI0 x)) u) = 0#6 := by rw [Sparkle.IP.PQC.Proof.TopKeygenChain.k_R]; exact hst
  obtain ⟨hla, hop, -⟩ := Sparkle.IP.PQC.Proof.KeygenResult.idle_ctl _ hq _ hst'
  rw [(Sparkle.IP.PQC.Proof.KeygenResult.k_outs (kI0 x) _).2, ← Sparkle.IP.PQC.Proof.TopKeygenChain.k_R,
    Sparkle.IP.PQC.Proof.KeygenSplit.k_rd_port _ u hst' hla hop, Sparkle.IP.PQC.Proof.TopKeygenChain.k_R,
    Sparkle.IP.PQC.Proof.TopKeygenChain.k_R, ← keptRdAt_nrm, ← Sparkle.IP.PQC.Proof.KeygenResult.rdAddr_nrm, r0, r1,
    keptRdAt_nrm, Sparkle.IP.PQC.Proof.KeygenResult.rdAddr_nrm]
  have hrd : (tSeq x).isRD.val u = true := by
    rw [(sq_comb x (Signal.loop (nextOf (tI x) (tB x))) u).2.2.2.1]; show (st x u == 4#5) = true; rw [h4]; rfl
  have e1 : (kInAt (kI0 x) u).rdLevel = (if (tSeq x).isRD.val u = true then
      (if ((tSeq x).segR.val u == 0#3) = true then 12#5 else if ((tSeq x).segR.val u == 1#3) = true then 14#5
       else 13#5) else (tSeq x).lay.kRdLevel.val u) := rfl
  have e2 : (kInAt (kI0 x) u).rdIdx = (if (tSeq x).isRD.val u = true then 0#10 else (tSeq x).lay.kRdIdx.val u) := rfl
  have e3 : (kInAt (kI0 x) u).rdByte = (if (tSeq x).isRD.val u = true then ((tSeq x).cR.val u).extractLsb' 0 5
      else (tSeq x).lay.kRdByte.val u) := rfl
  unfold kWord
  congr 1
  apply Sparkle.IP.PQC.Proof.KeygenResult.rdAddr_in
  · rw [e1, if_pos hrd]; rfl
  · rw [e2, if_pos hrd]; rfl
  · rw [e3, if_pos hrd]; rfl

/-- THE TOP SIDE OF `LKAgree`: `LKAgree x1 (lInAt (lI0 x)) D1 D2` (for any other layer run `x1`, e.g. the dedicated
    configuration's) holds as soon as every capture `t1 < D1` of `x1` that is paired with a capture `t2 < D2` of the
    top (same rank, same address) returns the kept word of the top's key for `t2` (`kWord` of keygen's state at the
    `d` of `TopKey x t2 s0 d`). This hypothesis is exactly what remains about the OTHER configuration: that its paired
    captures read a key generation whose kept memory and `bR` agree with the top's (e.g. by `top_keygen_result` /
    `top_keygen_idle` for corresponding keygen completions); nothing about the top remains in it. -/
theorem top_lkagree (x : TIn dom) (hq : ∀ t, kReq (R (kInAt (kI0 x)) t) = false → (kInAt (kI0 x) t).dn = false)
    (x1 : Nat → LInV) (D1 D2 : Nat)
    (H : ∀ t1 t2 s0 d, t1 < D1 → t2 < D2 →
      Sparkle.IP.PQC.Proof.LayerKRead.lCap (Sparkle.IP.PQC.Proof.LayerChain.R x1 t1) = true →
      Sparkle.IP.PQC.Proof.LayerKRead.lCap (lState (lI0 x) t2) = true →
      Sparkle.IP.PQC.Proof.LayerChain.lncap x1 t1 = Sparkle.IP.PQC.Proof.LayerChain.lncap (lInAt (lI0 x)) t2 →
      Sparkle.IP.PQC.Proof.LayerChain.lKAddr (Sparkle.IP.PQC.Proof.LayerChain.R x1 t1) =
        Sparkle.IP.PQC.Proof.LayerChain.lKAddr (lState (lI0 x) t2) →
      TopKey x t2 s0 d →
      (x1 t1).kRdData = kWord (kState (kI0 x) d) (Sparkle.IP.PQC.Proof.LayerChain.lKAddr (lState (lI0 x) t2))) :
    Sparkle.IP.PQC.Proof.LayerChain.LKAgree x1 (lInAt (lI0 x)) D1 D2 := by
  intro t1 t2 h1 h2 c1 c2 hn ha
  have e : Sparkle.IP.PQC.Proof.LayerChain.R (lInAt (lI0 x)) t2 = lState (lI0 x) t2 :=
    Sparkle.IP.PQC.Proof.TopLayerInv.l_R _ t2
  rw [e] at c2 ha
  obtain ⟨s0, d, hk, hw, -⟩ := top_cap_key x hq t2 c2
  rw [hw, H t1 t2 s0 d h1 h2 c1 c2 hn ha hk]

/-- `top_lkagree`'s hypothesis on the other run `x1` up to `D1` / `D2`: every capture of `x1` paired with a capture of
    the top (same rank, same address) returns the kept word of the top's key for it. -/
def OtherKeys (x : TIn dom) (x1 : Nat → LInV) (D1 D2 : Nat) : Prop :=
  ∀ t1 t2 s0 d, t1 < D1 → t2 < D2 →
    Sparkle.IP.PQC.Proof.LayerKRead.lCap (Sparkle.IP.PQC.Proof.LayerChain.R x1 t1) = true →
    Sparkle.IP.PQC.Proof.LayerKRead.lCap (lState (lI0 x) t2) = true →
    Sparkle.IP.PQC.Proof.LayerChain.lncap x1 t1 = Sparkle.IP.PQC.Proof.LayerChain.lncap (lInAt (lI0 x)) t2 →
    Sparkle.IP.PQC.Proof.LayerChain.lKAddr (Sparkle.IP.PQC.Proof.LayerChain.R x1 t1) =
      Sparkle.IP.PQC.Proof.LayerChain.lKAddr (lState (lI0 x) t2) →
    TopKey x t2 s0 d →
    (x1 t1).kRdData = kWord (kState (kI0 x) d) (Sparkle.IP.PQC.Proof.LayerChain.lKAddr (lState (lI0 x) t2))

open Sparkle.IP.PQC.Proof.LayerChain Sparkle.IP.PQC.Proof.LayerSim Sparkle.IP.PQC.Proof.TopLayerChain
  Sparkle.IP.PQC.Proof.ClientContract Sparkle.IP.PQC.Proof.SpArbiter in
/-- THE TOP'S HT LAYER vs A DEDICATED CONFIGURATION with the top's keygen reads DISCHARGED: `top_layer_chain_of` for
    the layer instance's explicit input record `lI0 x`, where `LKAgree` is derived (`top_lkagree`) and only
    `OtherKeys` (about the dedicated run) and the command prefix up to the completions (`LCmdPre`) remain. -/
theorem top_layer_chain_seq (x : TIn dom) (busy : Nat → Bool)
    (F : BitVec 8 → BitVec 16 → List (BitVec 8 × Bool) → List (BitVec 8))
    (hS : (tArb (tInt x) busy F).S.OK) (hO : SvcOrdered (tArb (tInt x) busy F).S) :
    ∀ (x1 : Nat → LInV) (SE SG SK SN : Svc dom), SE.OK → SG.OK → SK.OK → SN.OK →
      SvcOrdered SE → SvcOrdered SG → SvcOrdered SK → SvcOrdered SN → LDedWired x1 SE SG SK SN →
      SE.F = F → SG.F = F → SK.F = F → SN.F = F →
      ∀ d1 d2, LCmdPre x1 (lInAt (lI0 x)) (d1 + 1) (d2 + 1) →
      lDn (x1 d1) = true → lDn (lInAt (lI0 x) d2) = true → lnd x1 d1 = lnd (lInAt (lI0 x)) d2 →
      OtherKeys x x1 d1 d2 →
        LSim (R x1 (d1 + 1)) (lState (lI0 x) (d2 + 1)) ∧ tagOf (x1 d1) = tagOf (lInAt (lI0 x) d2) ∧
        lobs x1 (d1 + 1) = lobs (lInAt (lI0 x)) (d2 + 1) ∧ lncap x1 (d1 + 1) = lncap (lInAt (lI0 x)) (d2 + 1) := by
  obtain ⟨-, hlay, -, h3, h4, h5, h6⟩ := seq_units x
  have hok2 := top_layer_runOK_of x busy F hS hO (lI0 x) hlay h3 h4 h5 h6
  have hq := top_kq x busy F hS hO
  intro x1 SE SG SK SN hE hG hK hN oE oG oK oN hW fE fG fK fN d1 d2 hext hd1 hd2 hn hok
  exact top_layer_chain_of (lI0 x) F hok2 x1 SE SG SK SN hE hG hK hN oE oG oK oN hW fE fG fK fN d1 d2 hext hd1 hd2
    hn (top_lkagree x hq x1 d1 d2 hok)

open Sparkle.IP.PQC.Proof.LayerChain Sparkle.IP.PQC.Proof.LayerSim Sparkle.IP.PQC.Proof.TopLayerChain
  Sparkle.IP.PQC.Proof.LayerResult Sparkle.IP.PQC.Proof.ClientContract Sparkle.IP.PQC.Proof.SpArbiter in
/-- THE TOP'S HT LAYER RESULT vs A DEDICATED CONFIGURATION with the top's keygen reads discharged (as
    `top_layer_chain_seq`, for `top_layer_result_of`). -/
theorem top_layer_result_seq (x : TIn dom) (busy : Nat → Bool)
    (F : BitVec 8 → BitVec 16 → List (BitVec 8 × Bool) → List (BitVec 8))
    (hS : (tArb (tInt x) busy F).S.OK) (hO : SvcOrdered (tArb (tInt x) busy F).S) :
    ∀ (x1 : Nat → LInV) (SE SG SK SN : Svc dom), SE.OK → SG.OK → SK.OK → SN.OK →
      SvcOrdered SE → SvcOrdered SG → SvcOrdered SK → SvcOrdered SN → LDedWired x1 SE SG SK SN →
      SE.F = F → SG.F = F → SK.F = F → SN.F = F →
      ∀ d1 d2 e1, LCmdPre x1 (lInAt (lI0 x)) (d1 + 1) (d2 + 1) →
      lDn (x1 d1) = true → lDn (lInAt (lI0 x) d2) = true → lnd x1 d1 = lnd (lInAt (lI0 x)) d2 →
      d1 < e1 → lr_stR (R x1 e1) = 0#5 → (∀ u, d1 < u → u < e1 → lr_stR (R x1 u) ≠ 0#5) →
      (∀ u, d1 < u → u < e1 → lDn (x1 u) = false) → OtherKeys x x1 e1 (d2 + (e1 - d1)) →
        d1 + 1 < e1 ∧ LSim (R x1 e1) (lState (lI0 x) (d2 + (e1 - d1))) ∧
        lOutR (R x1 e1) = lOutR (lState (lI0 x) (d2 + (e1 - d1))) ∧
        lr_stR (lState (lI0 x) (d2 + (e1 - d1))) = 0#5 ∧
        (∀ u, d2 < u → u < d2 + (e1 - d1) → lr_stR (lState (lI0 x) u) ≠ 0#5 ∧ lDn (lInAt (lI0 x) u) = false) := by
  obtain ⟨-, hlay, -, h3, h4, h5, h6⟩ := seq_units x
  have hok2 := top_layer_runOK_of x busy F hS hO (lI0 x) hlay h3 h4 h5 h6
  have hq := top_kq x busy F hS hO
  intro x1 SE SG SK SN hE hG hK hN oE oG oK oN hW fE fG fK fN d1 d2 e1 hext hd1 hd2 hn hde hidle hfirst hlast hok
  exact top_layer_result_of (lI0 x) F hok2 x1 SE SG SK SN hE hG hK hN oE oG oK oN hW fE fG fK fN d1 d2 e1 hext hd1
    hd2 hn hde hidle hfirst hlast (top_lkagree x hq x1 e1 (d2 + (e1 - d1)) hok)

/-! ### FORS's commands and the copy (15.8's sequencer obligation, top side) -/

/-- FORS's input record in the top. -/
abbrev fI0 (x : TIn dom) : Sparkle.IP.PQC.Proof.ForsLink.FIn dom := fIn0 (tSeq x)

/-- FORS in the top: the instance with its explicit input record, the port facts (client 2). -/
theorem seq_fors (x : TIn dom) :
    (tInt x).fors = Sparkle.IP.PQC.Proof.ForsLink.fU (fI0 x) ∧
    PortOK (tInt x) 2#3 (fI0 x).rdy (fI0 x).ov (fI0 x).dn (fI0 x).ob := by
  obtain ⟨u1, u2, -, -, -, -, u3⟩ := sq_fors x (Signal.loop (nextOf (tI x) (tB x))) 0
  exact ⟨u2.symm.trans u1, u3⟩

/-- FORS's commands are the sequencer states `F_S` (10, `start`), `LD_F` (6, `loadEn`), `LD_I` (9, `loadIdxEn`); its
    `rdAddr` is the register `aR`. -/
theorem fors_cmd (x : TIn dom) (u : Nat) :
    (Sparkle.IP.PQC.Proof.ForsLink.fInAt (fI0 x) u).start = (st x u == 10#5) ∧
    (Sparkle.IP.PQC.Proof.ForsLink.fInAt (fI0 x) u).loadEn = (st x u == 6#5) ∧
    (Sparkle.IP.PQC.Proof.ForsLink.fInAt (fI0 x) u).loadIdxEn = (st x u == 9#5) ∧
    (Sparkle.IP.PQC.Proof.ForsLink.fInAt (fI0 x) u).rdAddr = ((tSeq x).aR.val u).extractLsb' 0 12 := by
  obtain ⟨-, -, a6, a9, a10, -, -⟩ := sq_fors x (Signal.loop (nextOf (tI x) (tB x))) u
  exact ⟨a10, a6, a9, rfl⟩

theorem nx11 (sw kd se df dfl cp ld lf l2 : Bool) :
    stNext 11#5 sw false false false false false kd se df dfl true cp ld lf l2 false = 12#5 := by simp [stNext]
theorem nx12 (sw kd se df dfl fd cp ld lf l2 : Bool) :
    stNext 12#5 sw false false false false false kd se df dfl fd cp ld lf l2 false = (if se then 13#5 else 12#5) := by
  cases se <;> simp [stNext]
theorem nx13 (sw kd se df dfl fd cp ld lf l2 : Bool) :
    stNext 13#5 sw false false false false false kd se df dfl fd cp ld lf l2 false = (if cp then 14#5 else 13#5) := by
  cases cp <;> simp [stNext]

/-- THE COPY STRETCH AFTER FORS'S DONE: if the top in `F_W` (11) sees FORS's `done` at `d`, then until it reaches
    `LD_L` (14) it is in `CP_R` (12) or `CP_F` (13), so FORS gets NO command (`start`, `loadEn`, `loadIdxEn` low) from
    `d` through every copy read before `LD_L`, and each copy read presents `rdAddr = aR`. -/
theorem fors_copy (x : TIn dom) (d : Nat) (h11 : st x d = 11#5) (hfd : (tSeq x).fors.done.val d = true) :
    ∀ k, (∀ j, j ≤ k → st x (d + 1 + j) ≠ 14#5) →
      ∀ j, j ≤ k → (st x (d + 1 + j) = 12#5 ∨ st x (d + 1 + j) = 13#5) := by
  have s1 : st x (d + 1) = 12#5 := by
    rw [st_step x d (by rw [h11]; decide) (by rw [h11]; decide), h11, hfd]; exact nx11 _ _ _ _ _ _ _ _ _
  intro k
  induction k with
  | zero => intro _ j hj; rw [show j = 0 by omega]; exact Or.inl s1
  | succ k ih =>
    intro h14 j hj
    by_cases hjk : j ≤ k
    · exact ih (fun j' hj' => h14 j' (by omega)) j hjk
    rw [show j = k + 1 by omega, show d + 1 + (k + 1) = (d + 1 + k) + 1 by omega]
    have hp := ih (fun j' hj' => h14 j' (by omega)) k (Nat.le_refl _)
    have hn14 := h14 (k + 1) (Nat.le_refl _)
    rw [show d + 1 + (k + 1) = (d + 1 + k) + 1 by omega] at hn14
    rcases hp with hp | hp
    · rw [st_step x _ (by rw [hp]; decide) (by rw [hp]; decide), hp, nx12]
      cases (tSeq x).stEnd.val (d + 1 + k) <;> simp
    · have e := st_step x _ (by rw [hp]; decide) (by rw [hp]; decide)
      rw [hp, nx13] at e
      rw [e]
      cases hc : (tSeq x).cpEnd.val (d + 1 + k)
      · simp
      · rw [e, hc] at hn14; exact absurd rfl hn14

/-- FORS gets no command over the copy stretch (`fors_copy`, `fors_cmd`). -/
theorem fors_copy_nocmd (x : TIn dom) (d : Nat) (h11 : st x d = 11#5) (hfd : (tSeq x).fors.done.val d = true)
    (k : Nat) (h14 : ∀ j, j ≤ k → st x (d + 1 + j) ≠ 14#5) (v : Nat) (h1 : d ≤ v) (h2 : v ≤ d + 1 + k) :
    (Sparkle.IP.PQC.Proof.ForsLink.fInAt (fI0 x) v).start = false ∧
    (Sparkle.IP.PQC.Proof.ForsLink.fInAt (fI0 x) v).loadEn = false ∧
    (Sparkle.IP.PQC.Proof.ForsLink.fInAt (fI0 x) v).loadIdxEn = false := by
  obtain ⟨c1, c2, c3, -⟩ := fors_cmd x v
  rw [c1, c2, c3]
  by_cases hv : v = d
  · subst hv; rw [h11]; decide
  · obtain ⟨j, rfl⟩ : ∃ j, v = d + 1 + j := ⟨v - d - 1, by omega⟩
    rcases fors_copy x d h11 hfd k h14 j (by omega) with h | h <;> rw [h] <;> decide

end

end T

end Sparkle.IP.PQC.Proof.TopSeqInv

#print axioms Sparkle.IP.PQC.Proof.TopSeqInv.k_idle_stay
#print axioms Sparkle.IP.PQC.Proof.TopSeqInv.l_idle_stay
#print axioms Sparkle.IP.PQC.Proof.TopSeqInv.l_fail_next
#print axioms Sparkle.IP.PQC.Proof.TopSeqInv.l_fail_step
#print axioms Sparkle.IP.PQC.Proof.TopSeqInv.l_fail_run
#print axioms Sparkle.IP.PQC.Proof.TopSeqInv.ite_cases2
#print axioms Sparkle.IP.PQC.Proof.TopSeqInv.sn_back
#print axioms Sparkle.IP.PQC.Proof.TopSeqInv.sn_2
#print axioms Sparkle.IP.PQC.Proof.TopSeqInv.sn_3
#print axioms Sparkle.IP.PQC.Proof.TopSeqInv.cmds_off
#print axioms Sparkle.IP.PQC.Proof.TopSeqInv.doneLast_off
#print axioms Sparkle.IP.PQC.Proof.TopSeqInv.st_step
#print axioms Sparkle.IP.PQC.Proof.TopSeqInv.nx2
#print axioms Sparkle.IP.PQC.Proof.TopSeqInv.nx3
#print axioms Sparkle.IP.PQC.Proof.TopSeqInv.nx15
#print axioms Sparkle.IP.PQC.Proof.TopSeqInv.nx16
#print axioms Sparkle.IP.PQC.Proof.TopSeqInv.l_outs_seq
#print axioms Sparkle.IP.PQC.Proof.TopSeqInv.seq_kg
#print axioms Sparkle.IP.PQC.Proof.TopSeqInv.seq_lay
#print axioms Sparkle.IP.PQC.Proof.TopSeqInv.kg_done
#print axioms Sparkle.IP.PQC.Proof.TopSeqInv.kg_rd
#print axioms Sparkle.IP.PQC.Proof.TopSeqInv.lay_df
#print axioms Sparkle.IP.PQC.Proof.TopSeqInv.k_state_step
#print axioms Sparkle.IP.PQC.Proof.TopSeqInv.kidle_next
#print axioms Sparkle.IP.PQC.Proof.TopSeqInv.lidle_next
#print axioms Sparkle.IP.PQC.Proof.TopSeqInv.lay_invs
#print axioms Sparkle.IP.PQC.Proof.TopSeqInv.seq_inv
#print axioms Sparkle.IP.PQC.Proof.TopSeqInv.st_step_gen
#print axioms Sparkle.IP.PQC.Proof.TopSeqInv.signOk_facts
#print axioms Sparkle.IP.PQC.Proof.TopSeqInv.sign_back
#print axioms Sparkle.IP.PQC.Proof.TopSeqInv.kv_inv
#print axioms Sparkle.IP.PQC.Proof.TopSeqInv.kv_hist
#print axioms Sparkle.IP.PQC.Proof.TopSeqInv.k_nocmd
#print axioms Sparkle.IP.PQC.Proof.TopSeqInv.top_kdR
#print axioms Sparkle.IP.PQC.Proof.TopSeqInv.top_kq
#print axioms Sparkle.IP.PQC.Proof.TopSeqInv.cap_phase
#print axioms Sparkle.IP.PQC.Proof.TopSeqInv.kWord_nrm
#print axioms Sparkle.IP.PQC.Proof.TopSeqInv.cap_read
#print axioms Sparkle.IP.PQC.Proof.TopSeqInv.keptRdAt_nrm
#print axioms Sparkle.IP.PQC.Proof.TopSeqInv.sign_key
#print axioms Sparkle.IP.PQC.Proof.TopSeqInv.top_cap_key
#print axioms Sparkle.IP.PQC.Proof.TopSeqInv.top_rd_read
#print axioms Sparkle.IP.PQC.Proof.TopSeqInv.top_lkagree
#print axioms Sparkle.IP.PQC.Proof.TopSeqInv.top_layer_chain_seq
#print axioms Sparkle.IP.PQC.Proof.TopSeqInv.top_layer_result_seq
#print axioms Sparkle.IP.PQC.Proof.TopSeqInv.seq_fors
#print axioms Sparkle.IP.PQC.Proof.TopSeqInv.fors_cmd
#print axioms Sparkle.IP.PQC.Proof.TopSeqInv.nx11
#print axioms Sparkle.IP.PQC.Proof.TopSeqInv.nx12
#print axioms Sparkle.IP.PQC.Proof.TopSeqInv.nx13
#print axioms Sparkle.IP.PQC.Proof.TopSeqInv.fors_copy
#print axioms Sparkle.IP.PQC.Proof.TopSeqInv.fors_copy_nocmd
