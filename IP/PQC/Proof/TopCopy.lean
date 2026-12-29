/-
  IP.PQC.Proof.TopCopy — the top's copy phases `CP_F` (13, FORS's signature) and `CP_L` (17, the layer's signature):
  READ REQUEST vs USE, the ADDRESS of each copied byte, and the layer's copy stretch (notes/pqc/shared-sponge.md,
  15.12; 15.8's copy obligation and 15.10.3 item 4, top side).

  A copy step takes four cycles (`kphR` = 0, 1, 2, 3; `aR` constant). The unit's read address is `aR` at EVERY cycle
  (FORS: `rdAddr = aR[11:0]`; the layer: `rdAddr = aR[10:0]`, used while it is idle), its `rdData` at a cycle is the
  memory word at the address presented ONE CYCLE BEFORE (the read latch), and the top writes `rdData` into the
  signature buffer only at `kphR = 3`. So the address and the data belong to different cycles:
  * `cp_use`: at a write cycle `u` (`CP_F` / `CP_L`, `kphR = 3`) the REQUEST cycle `u - 1` is in the same state, has
    `kphR = 2` and the same `aR` (no state change between request and use);
  * `cpf_use` / `cpl_use`: the byte written at `u` is FORS's (the layer's) signature memory AT `u - 1` at the address
    `aR(u)` presented at `u - 1` (gated by `okR` at `u`); for the layer, it is idle at `u - 1`, so its read port is the
    external `rdAddr`;
  * `cp_addr`: in a copy stretch entered at `e` (from another state), `m` cycles in: `kphR = m % 4`, `aR = m / 4`;
    so the copied bytes are at addresses 0, 1, 2, ... at FIXED offsets `4 j + 3` from the entry (timing-free);
  * `lay_copy`, `lay_copy_nocmd` (the `CP_L` analogue of `fors_copy`): after the top sees the layer's `done` in `L_W`
    at `d` it is in `CP_L` until it leaves to `LD_L` / `OUT`, and the layer gets no command (`start`, `loadEn`,
    `mLoadEn`) from `d` through every copy read; `lay_hold`: the layer stays idle and keeps its signature memory and
    `okR` there;
  * `cpl_byte`: the `j`-th byte the top copies from the layer (offset `4 j + 3` after `d + 1`) is the layer's signature
    memory at its completion `d` at address `j` (gated by `okR` at `d`): a function of the layer's result only.
  `cpf_byte`: the `j`-th byte copied from FORS is FORS's signature memory one cycle before the write at address `j`.
  NOT PROVED HERE: FORS's memory held over the copy (it needs FORS's run contract for the top's explicit FORS record
  `fI0`, which `top_fors_runOK` gives only existentially); the dedicated configuration's copy phase (abstract).
-/
import IP.PQC.Proof.TopCopyView
import IP.PQC.Proof.TopSeqInv
import IP.PQC.Proof.ForsResult

set_option linter.unusedVariables false

namespace Sparkle.IP.PQC.Proof.TopCopy

open Sparkle.Core Sparkle.Core.Domain Sparkle.Core.Signal
open Sparkle.IP.PQC.Proof.TopCopyView
open Sparkle.IP.PQC.Proof.TopSeqView (sV tSeq stNext seq_run sq_fors lI0 lIn0 fIn0)
open Sparkle.IP.PQC.Proof.TopSeqInv (st st_step seq_inv seq_lay lay_df lay_start lidle_next lay_invs fI0 fors_cmd)
open Sparkle.IP.PQC.Proof.SpArbiterTop Sparkle.IP.PQC.Proof.SpArbiterTopArb
open Sparkle.IP.PQC.Proof.SpArbiterBridge (nextOf viewOf)
open Sparkle.IP.PQC.Proof.LayerLink (LIn lU lState lInAt LSt LInV)
open Sparkle.IP.PQC.Proof.LayerSplit Sparkle.IP.PQC.Proof.LayerPhi
open Sparkle.IP.PQC.Proof.ForsLink (FIn fU fState fInAt)
open Sparkle.IP.PQC.Proof.ForsSplit (fr_okR)
open Sparkle.IP.PQC.Proof.DigestStep (vmux band_def bor_def bnot_def)
open scoped Sparkle.IP.PQC.Proof.DigestStep

variable {dom : DomainConfig}

noncomputable section

theorem cst (x : TIn dom) (t : Nat) : (tCp x).stR.val t = st x t := by
  rw [(cp_same x (Signal.loop (nextOf (tI x) (tB x)))).1]

theorem caR (x : TIn dom) (t : Nat) : (tCp x).aR.val t = (tSeq x).aR.val t := by
  rw [(cp_same x (Signal.loop (nextOf (tI x) (tB x)))).2.2.1]

/-- `changed` is low exactly when the state is kept. -/
theorem changed_eq (x : TIn dom) (t : Nat) : (tCp x).changed.val t = !(st x (t + 1) == st x t) := by
  rw [(cp_comb x (Signal.loop (nextOf (tI x) (tB x))) t).2.2.2.2.2.2.2.2.2.1, cst,
    (cp_same x (Signal.loop (nextOf (tI x) (tB x)))).2.1]
  show (!((tSeq x).stNew.val t == st x t)) = _
  rw [← (seq_run x t).2.2.1]

theorem kph_eq (x : TIn dom) (t : Nat) : (tCp x).kph3.val t = ((tCp x).kphR.val t == 3#2) :=
  (cp_comb x (Signal.loop (nextOf (tI x) (tB x))) t).2.2.2.2.2.2.2.2.1

theorem cpfl (x : TIn dom) (t : Nat) :
    (tCp x).isRD.val t = (st x t == 4#5) ∧ (tCp x).isCP_F.val t = (st x t == 13#5) ∧
    (tCp x).isCP_L.val t = (st x t == 17#5) ∧ (tCp x).isSWP.val t = (st x t == 0#5) ∧
    (tCp x).isCP_R.val t = (st x t == 12#5) ∧ (tCp x).isLD_L.val t = (st x t == 14#5) := by
  obtain ⟨a0, a4, a12, a13, a14, -, a17, -⟩ := cp_comb x (Signal.loop (nextOf (tI x) (tB x))) t
  rw [cst] at a0 a4 a12 a13 a14 a17
  exact ⟨a4, a13, a17, a0, a12, a14⟩

/-- In a copy state kept from `t` to `t + 1`: `kphR` counts up, `aR` counts up exactly after `kphR = 3`. -/
theorem cp_step (x : TIn dom) (t : Nat) (hc : st x t = 13#5 ∨ st x t = 17#5) (hk : st x (t + 1) = st x t) :
    (tCp x).kphR.val (t + 1) = (tCp x).kphR.val t + 1#2 ∧
    (tCp x).aR.val (t + 1) = (if (tCp x).kphR.val t = 3#2 then (tCp x).aR.val t + 1#12 else (tCp x).aR.val t) := by
  obtain ⟨-, -, e1, e2⟩ := cp_run x t
  have hch : (tCp x).changed.val t = false := by rw [changed_eq, hk]; simp
  obtain ⟨r4, r13, r17, -⟩ := cpfl x t
  have hcp : (((tCp x).isRD.val t || (tCp x).isCP_F.val t) || (tCp x).isCP_L.val t) = true := by
    rw [r4, r13, r17]; rcases hc with h | h <;> rw [h] <;> rfl
  have hcp' : ((tCp x).isCP_F.val t || (tCp x).isCP_L.val t) = true := by
    rw [r13, r17]; rcases hc with h | h <;> rw [h] <;> rfl
  refine ⟨by rw [e1, hch, hcp]; rfl, ?_⟩
  rw [e2, hch, hcp', kph_eq]
  by_cases h3 : (tCp x).kphR.val t = 3#2 <;> simp [h3]

theorem bv2_pred (k : BitVec 2) (h : k + 1#2 = 3#2) : k = 2#2 := by
  have := congrArg BitVec.toNat h
  simp [BitVec.toNat_add] at this
  apply BitVec.eq_of_toNat_eq
  have hk := k.isLt
  simp; omega

/-- READ REQUEST vs USE: at a copy write cycle `u` (`CP_F` / `CP_L` with `kphR = 3`), the cycle `u - 1` (where the
    address was presented) is in the same state with `kphR = 2` and the same `aR`. -/
theorem cp_use (x : TIn dom) (u : Nat) (hc : st x u = 13#5 ∨ st x u = 17#5) (hk : (tCp x).kphR.val u = 3#2) :
    ∃ v, u = v + 1 ∧ st x v = st x u ∧ (tCp x).kphR.val v = 2#2 ∧ (tCp x).aR.val v = (tCp x).aR.val u := by
  match u, hc, hk with
  | 0, hc, hk => rw [(cp_run x 0).1] at hk; exact absurd hk (by decide)
  | v + 1, hc, hk =>
    by_cases hs : st x (v + 1) = st x v
    · have hc' : st x v = 13#5 ∨ st x v = 17#5 := by rw [← hs]; exact hc
      obtain ⟨e1, e2⟩ := cp_step x v hc' hs
      rw [e1] at hk
      have h2 := bv2_pred _ hk
      refine ⟨v, rfl, hs.symm, h2, ?_⟩
      rw [e2, h2]; simp
    · have hch : (tCp x).changed.val v = true := by rw [changed_eq]; simpa using hs
      rw [(cp_run x v).2.2.1, hch] at hk; simp at hk

theorem wEn_cp (x : TIn dom) (u : Nat) (hc : st x u = 13#5 ∨ st x u = 17#5) (hk : (tCp x).kphR.val u = 3#2) :
    (tCp x).wEn.val u = true := by
  rw [(cp_comb x (Signal.loop (nextOf (tI x) (tB x))) u).2.2.2.2.2.2.2.2.2.2.1, kph_eq, hk]
  obtain ⟨-, r13, r17, -⟩ := cpfl x u
  rw [r13, r17]; rcases hc with h | h <;> rw [h] <;> simp

/-- FORS's read in `CP_F` (request at `u - 1`, use at `u`): the byte written at a `CP_F` write cycle `u` is FORS's
    `rdData` at `u`, which is FORS's signature memory at `u - 1` at the address `aR(u)[11:0]` presented at `u - 1`
    (gated by `okR` at `u`). -/
theorem cpf_use (x : TIn dom) (u : Nat) (h13 : st x u = 13#5) (hk : (tCp x).kphR.val u = 3#2) :
    (tCp x).wEn.val u = true ∧ (tCp x).wData.val u = (fU (fI0 x)).rdData.val u ∧
    ∃ v, u = v + 1 ∧ st x v = 13#5 ∧ (fInAt (fI0 x) v).rdAddr = ((tSeq x).aR.val u).extractLsb' 0 12 ∧
      (fU (fI0 x)).rdData.val u =
        (if fr_okR (fState (fI0 x) u) then (fState (fI0 x) v).Msig (((tSeq x).aR.val u).extractLsb' 0 12) else 0#8) := by
  refine ⟨wEn_cp x u (Or.inl h13) hk, ?_, ?_⟩
  · obtain ⟨r0, r12, -⟩ := (cpfl x u).2.2.2
    have r13 := (cpfl x u).2.1
    rw [(cp_comb x (Signal.loop (nextOf (tI x) (tB x))) u).2.2.2.2.2.2.2.2.2.2.2.1, r0, r12, r13, h13]
    simp only [show (13#5 == 0#5) = false by decide, show (13#5 == 12#5) = false by decide,
      show (13#5 == 13#5) = true by decide, Bool.false_eq_true, ite_false, ite_true]
    rw [(cp_same x (Signal.loop (nextOf (tI x) (tB x)))).2.2.2.1, (sq_fors x (Signal.loop (nextOf (tI x) (tB x))) 0).1]
  · obtain ⟨v, rfl, hs, -, ha⟩ := cp_use x u (Or.inl h13) hk
    have hA : (fInAt (fI0 x) v).rdAddr = ((tSeq x).aR.val (v + 1)).extractLsb' 0 12 := by
      rw [(fors_cmd x v).2.2.2, ← caR, ← caR, ha]
    refine ⟨v, rfl, by rw [hs, h13], hA, ?_⟩
    rw [(Sparkle.IP.PQC.Proof.ForsResult.f_outs (fI0 x) _).2, ← Sparkle.IP.PQC.Proof.TopForsChain.f_R (fI0 x) (v + 1),
      Sparkle.IP.PQC.Proof.ForsResult.f_sig_latch, Sparkle.IP.PQC.Proof.TopForsChain.f_R, hA,
      Sparkle.IP.PQC.Proof.TopForsChain.f_R]

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
/-- The layer's `rdData` output is its read latch gated by `okR` (kernel `rfl`). -/
theorem l_rd_out (i : LIn dom) (t : Nat) :
    (lU i).rdData.val t = (if lr_okR (lState i t) then (lState i t).Dsig else 0#8) := by
  kernel_rfl'

theorem l_idle_rd (s : LSt) (y : LInV) (h0 : lr_stR s = 0#5) : (lP s y).Dsig = s.Msig y.rdAddr := by
  show s.Msig (lp_sigByte_ra s y) = _
  simp [lp_sigByte_ra, vmux, ll_isIDLE, h0]

theorem l_idle_mem (s : LSt) (y : LInV) (h0 : lr_stR s = 0#5) (hv : lr_vR s = false) (hs : y.start = false) :
    (lP s y).Msig = s.Msig ∧ lr_okR (lP s y) = lr_okR s := by
  have hw : ll_wEn s = false := by
    simp [ll_wEn, ll_isCP_C, ll_isPW, ll_isPUSH, ll_isT_RD, h0, hv, bor_def, band_def]
  refine ⟨?_, ?_⟩
  · show (fun a => if lp_sigByte_we s y && a == lp_sigByte_wa s y then lp_sigByte_wd s y else s.Msig a) = s.Msig
    funext a; simp [lp_sigByte_we, hw]
  · show ln_okR s y = lr_okR s
    simp [ln_okR, vmux, ll_isIDLE, ll_isFE, h0, hs, band_def]

/-- The layer's read in `CP_L` (request at `u - 1`, use at `u`): the byte written at a `CP_L` write cycle `u` is the
    layer's `rdData` at `u`; the layer is IDLE at `u - 1` (`seq_inv`), so its read port takes the external `rdAddr` =
    `aR(u)[10:0]` presented at `u - 1`, and `rdData(u)` is its signature memory at `u - 1` at that address (gated by
    `okR` at `u`). Hypothesis: keygen's port quiet outside requests (for `seq_inv`). -/
theorem cpl_use (x : TIn dom)
    (hq : ∀ t, Sparkle.IP.PQC.Proof.KeygenSplit.kReq (Sparkle.IP.PQC.Proof.KeygenSplit.R (Sparkle.IP.PQC.Proof.KeygenLink.kInAt
      (Sparkle.IP.PQC.Proof.TopSeqView.kI0 x)) t) = false →
      (Sparkle.IP.PQC.Proof.KeygenLink.kInAt (Sparkle.IP.PQC.Proof.TopSeqView.kI0 x) t).dn = false)
    (u : Nat) (h17 : st x u = 17#5) (hk : (tCp x).kphR.val u = 3#2) :
    (tCp x).wEn.val u = true ∧ (tCp x).wData.val u = (lU (lI0 x)).rdData.val u ∧
    ∃ v, u = v + 1 ∧ st x v = 17#5 ∧ lr_stR (lState (lI0 x) v) = 0#5 ∧
      (lInAt (lI0 x) v).rdAddr = ((tSeq x).aR.val u).extractLsb' 0 11 ∧
      (lU (lI0 x)).rdData.val u =
        (if lr_okR (lState (lI0 x) u) then (lState (lI0 x) v).Msig (((tSeq x).aR.val u).extractLsb' 0 11) else 0#8) := by
  refine ⟨wEn_cp x u (Or.inr h17) hk, ?_, ?_⟩
  · obtain ⟨r0, r12, -⟩ := (cpfl x u).2.2.2
    have r13 := (cpfl x u).2.1
    rw [(cp_comb x (Signal.loop (nextOf (tI x) (tB x))) u).2.2.2.2.2.2.2.2.2.2.2.1, r0, r12, r13, h17]
    simp only [show (17#5 == 0#5) = false by decide, show (17#5 == 12#5) = false by decide,
      show (17#5 == 13#5) = false by decide, Bool.false_eq_true, ite_false]
    rw [(cp_same x (Signal.loop (nextOf (tI x) (tB x)))).2.2.2.2.1, seq_lay]
  · obtain ⟨v, rfl, hs, -, ha⟩ := cp_use x u (Or.inr h17) hk
    have hv17 : st x v = 17#5 := by rw [hs, h17]
    have hidle : lr_stR (lState (lI0 x) v) = 0#5 :=
      Classical.byContradiction fun c => by have := (seq_inv x hq v).2 c; rw [hv17] at this; exact absurd this (by decide)
    have hA : (lInAt (lI0 x) v).rdAddr = ((tSeq x).aR.val (v + 1)).extractLsb' 0 11 := by
      show ((tSeq x).aR.val v).extractLsb' 0 11 = _
      rw [← caR, ← caR, ha]
    refine ⟨v, rfl, hv17, hidle, hA, ?_⟩
    rw [l_rd_out, Sparkle.IP.PQC.Proof.TopLayerInv.l_state_step, l_idle_rd _ _ hidle, hA]

theorem bv_ofNat_succ2 (m : Nat) : BitVec.ofNat 2 (m % 4) + 1#2 = BitVec.ofNat 2 ((m + 1) % 4) := by
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]; try omega

theorem bv_ofNat_succ12 (m : Nat) (h : m % 4 = 3) : BitVec.ofNat 12 (m / 4) + 1#12 = BitVec.ofNat 12 ((m + 1) / 4) := by
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]; omega

/-- THE ADDRESS OF EACH COPIED BYTE: in a copy stretch entered at `e + 1` (state `c` = `CP_F` or `CP_L`, entered from a
    different state at `e`), `m` cycles in: `kphR = m % 4` and `aR = m / 4`. So the byte written at offset `4 j + 3`
    has address `j`, read at offset `4 j + 2` (`cp_use`), whatever the timing before the entry. -/
theorem cp_addr (x : TIn dom) (e : Nat) (c : BitVec 5) (hc : c = 13#5 ∨ c = 17#5) (he : st x (e + 1) = c)
    (hpre : st x e ≠ c) :
    ∀ m, (∀ i, i ≤ m → st x (e + 1 + i) = c) →
      (tCp x).kphR.val (e + 1 + m) = BitVec.ofNat 2 (m % 4) ∧ (tCp x).aR.val (e + 1 + m) = BitVec.ofNat 12 (m / 4) := by
  intro m
  induction m with
  | zero =>
    intro _
    have hch : (tCp x).changed.val e = true := by rw [changed_eq, he]; simpa using (Ne.symm hpre)
    obtain ⟨-, -, e1, e2⟩ := cp_run x e
    rw [e1, e2, hch]; exact ⟨rfl, rfl⟩
  | succ m ih =>
    intro hs
    obtain ⟨k1, a1⟩ := ih (fun i hi => hs i (by omega))
    have h0 := hs m (by omega)
    have h1 := hs (m + 1) (Nat.le_refl _)
    have hc' : st x (e + 1 + m) = 13#5 ∨ st x (e + 1 + m) = 17#5 := by rw [h0]; exact hc
    obtain ⟨s1, s2⟩ := cp_step x (e + 1 + m) hc' (by rw [show e + 1 + m + 1 = e + 1 + (m + 1) by omega, h1, h0])
    rw [show e + 1 + (m + 1) = e + 1 + m + 1 by omega, s1, s2, k1, a1]
    refine ⟨bv_ofNat_succ2 m, ?_⟩
    by_cases h3 : m % 4 = 3
    · have : BitVec.ofNat 2 (m % 4) = 3#2 := by rw [h3]
      simp only [this, ite_true]; rw [bv_ofNat_succ12 m h3]
    · have : BitVec.ofNat 2 (m % 4) ≠ 3#2 := by
        intro c'; have := congrArg BitVec.toNat c'; simp at this; omega
      simp only [this, ite_false]
      congr 1; omega

/-- The `j`-th byte copied from FORS: in a `CP_F` stretch entered at `e + 1`, the write at offset `m = 4 j + 3` is
    FORS's signature memory one cycle before, at address `j` (gated by `okR`). -/
theorem cpf_byte (x : TIn dom) (e : Nat) (he : st x (e + 1) = 13#5) (hpre : st x e ≠ 13#5) (m : Nat)
    (hs : ∀ i, i ≤ m → st x (e + 1 + i) = 13#5) (h3 : m % 4 = 3) :
    (tCp x).wEn.val (e + 1 + m) = true ∧
    (tCp x).wData.val (e + 1 + m) = (if fr_okR (fState (fI0 x) (e + 1 + m)) then
      (fState (fI0 x) (e + m)).Msig ((BitVec.ofNat 12 (m / 4)).extractLsb' 0 12) else 0#8) := by
  obtain ⟨k, a⟩ := cp_addr x e 13#5 (Or.inl rfl) he hpre m hs
  have hk : (tCp x).kphR.val (e + 1 + m) = 3#2 := by rw [k, h3]
  obtain ⟨w, d, v, hv, -, -, hr⟩ := cpf_use x (e + 1 + m) (hs m (Nat.le_refl _)) hk
  obtain rfl : v = e + m := by omega
  refine ⟨w, by rw [d, hr, ← caR, a]⟩

open Sparkle.IP.PQC.Proof.TopSeqInv (nx16) in
theorem nx16d (sw kd se df dfl fd cp lf l2 : Bool) :
    stNext 16#5 sw false false false false false kd se df dfl fd cp true lf l2 false = 17#5 := by simp [stNext]
theorem nx17 (sw kd se df dfl fd cp ld lf l2 : Bool) :
    stNext 17#5 sw false false false false false kd se df dfl fd cp ld lf l2 false =
      (if cp && l2 then 18#5 else if cp then 14#5 else 17#5) := by
  cases cp <;> cases l2 <;> simp [stNext]

/-- THE COPY STRETCH AFTER THE LAYER'S DONE (the `CP_L` analogue of `fors_copy`): if the top in `L_W` (16) sees the
    layer's `done` at `d`, then until it leaves to `LD_L` (14) or `OUT` (18) it is in `CP_L` (17). -/
theorem lay_copy (x : TIn dom) (d : Nat) (h16 : st x d = 16#5) (hld : (tSeq x).lay.done.val d = true) :
    ∀ k, (∀ j, j ≤ k → st x (d + 1 + j) ≠ 14#5 ∧ st x (d + 1 + j) ≠ 18#5) → ∀ j, j ≤ k → st x (d + 1 + j) = 17#5 := by
  have s1 : st x (d + 1) = 17#5 := by
    rw [st_step x d (by rw [h16]; decide) (by rw [h16]; decide), h16, hld]; exact nx16d _ _ _ _ _ _ _ _ _
  intro k
  induction k with
  | zero => intro _ j hj; rw [show j = 0 by omega]; exact s1
  | succ k ih =>
    intro hn j hj
    by_cases hjk : j ≤ k
    · exact ih (fun j' hj' => hn j' (by omega)) j hjk
    rw [show j = k + 1 by omega]
    have hp := ih (fun j' hj' => hn j' (by omega)) k (Nat.le_refl _)
    obtain ⟨n14, n18⟩ := hn (k + 1) (Nat.le_refl _)
    rw [show d + 1 + (k + 1) = (d + 1 + k) + 1 by omega] at n14 n18 ⊢
    rw [st_step x _ (by rw [hp]; decide) (by rw [hp]; decide), hp, nx17] at n14 n18 ⊢
    cases hc : (tSeq x).cpEnd.val (d + 1 + k) <;> cases hl : ((tSeq x).lyR.val (d + 1 + k) == 2#2) <;>
      simp_all

/-- The layer gets no command over the copy stretch: `start` (`L_S`), `loadEn` (`layLd`, `LD_L`) and `mLoadEn`
    (`layMLd`, `LD_L`) are low from `d` through `d + 1 + k`. -/
theorem lay_copy_nocmd (x : TIn dom) (d : Nat) (h16 : st x d = 16#5) (hld : (tSeq x).lay.done.val d = true)
    (k : Nat) (hn : ∀ j, j ≤ k → st x (d + 1 + j) ≠ 14#5 ∧ st x (d + 1 + j) ≠ 18#5) (v : Nat) (h1 : d ≤ v)
    (h2 : v ≤ d + 1 + k) :
    (lInAt (lI0 x) v).start = false ∧ (lInAt (lI0 x) v).loadEn = false ∧ (lInAt (lI0 x) v).mLoadEn = false := by
  have hs : st x v = 16#5 ∨ st x v = 17#5 := by
    by_cases hv : v = d
    · subst hv; exact Or.inl h16
    · obtain ⟨j, rfl⟩ : ∃ j, v = d + 1 + j := ⟨v - d - 1, by omega⟩
      exact Or.inr (lay_copy x d h16 hld k hn j (by omega))
  have hLD : (tCp x).isLD_L.val v = false := by
    rw [(cpfl x v).2.2.2.2.2]; rcases hs with h | h <;> rw [h] <;> rfl
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, l1, l2⟩ := cp_comb x (Signal.loop (nextOf (tI x) (tB x))) v
  refine ⟨?_, ?_, ?_⟩
  · rw [lay_start]; rcases hs with h | h <;> rw [h] <;> rfl
  · show (tSeq x).layLd.val v = false
    rw [← (cp_same x (Signal.loop (nextOf (tI x) (tB x)))).2.2.2.2.2.1, l1, hLD]; rfl
  · show (tSeq x).layMLd.val v = false
    rw [← (cp_same x (Signal.loop (nextOf (tI x) (tB x)))).2.2.2.2.2.2.1, l2, hLD]; rfl

/-- THE LAYER HELD OVER THE COPY: from its completion `d` through the copy stretch the layer is idle and keeps its
    signature memory and `okR` (no command; an idle step writes nothing). -/
theorem lay_hold (x : TIn dom) (d : Nat) (h16 : st x d = 16#5) (hld : (tSeq x).lay.done.val d = true)
    (k : Nat) (hn : ∀ j, j ≤ k → st x (d + 1 + j) ≠ 14#5 ∧ st x (d + 1 + j) ≠ 18#5) :
    ∀ m, m ≤ k + 2 → lr_stR (lState (lI0 x) (d + m)) = 0#5 ∧ (lState (lI0 x) (d + m)).Msig = (lState (lI0 x) d).Msig ∧
      lr_okR (lState (lI0 x) (d + m)) = lr_okR (lState (lI0 x) d) := by
  have hd0 : lr_stR (lState (lI0 x) d) = 0#5 := (lay_invs x d).2.1.lD (by rw [← (lay_df x d).1]; exact hld)
  intro m
  induction m with
  | zero => intro _; exact ⟨hd0, rfl, rfl⟩
  | succ m ih =>
    intro hm
    obtain ⟨i0, iM, iO⟩ := ih (by omega)
    obtain ⟨hs, -, -⟩ := lay_copy_nocmd x d h16 hld k hn (d + m) (by omega) (by omega)
    have hv : lr_vR (lState (lI0 x) (d + m)) = false := by
      cases h : lr_vR (lState (lI0 x) (d + m))
      · rfl
      · have := (lay_invs x (d + m)).1.v h; rw [i0] at this; exact absurd this (by decide)
    have hst : st x (d + m) ≠ 15#5 := by
      intro c; rw [lay_start, c] at hs; exact absurd hs (by decide)
    obtain ⟨eM, eO⟩ := l_idle_mem _ (lInAt (lI0 x) (d + m)) i0 hv hs
    rw [show d + (m + 1) = d + m + 1 by omega]
    refine ⟨lidle_next x (d + m) i0 hst, ?_, ?_⟩
    · rw [Sparkle.IP.PQC.Proof.TopLayerInv.l_state_step]; exact eM.trans iM
    · rw [Sparkle.IP.PQC.Proof.TopLayerInv.l_state_step]; exact eO.trans iO

/-- THE `j`-TH BYTE COPIED FROM THE LAYER: after the top sees the layer's `done` in `L_W` at `d`, the write at offset
    `m = 4 j + 3` of the `CP_L` stretch (entered at `d + 1`) is the layer's signature memory AT ITS COMPLETION `d` at
    address `j` (gated by `okR` at `d`): a function of the layer's result only, not of the timing. Hypothesis: keygen's
    port quiet outside requests. -/
theorem cpl_byte (x : TIn dom)
    (hq : ∀ t, Sparkle.IP.PQC.Proof.KeygenSplit.kReq (Sparkle.IP.PQC.Proof.KeygenSplit.R (Sparkle.IP.PQC.Proof.KeygenLink.kInAt
      (Sparkle.IP.PQC.Proof.TopSeqView.kI0 x)) t) = false →
      (Sparkle.IP.PQC.Proof.KeygenLink.kInAt (Sparkle.IP.PQC.Proof.TopSeqView.kI0 x) t).dn = false)
    (d : Nat) (h16 : st x d = 16#5) (hld : (tSeq x).lay.done.val d = true) (m : Nat)
    (hs : ∀ i, i ≤ m → st x (d + 1 + i) = 17#5) (h3 : m % 4 = 3) :
    (tCp x).wEn.val (d + 1 + m) = true ∧
    (tCp x).wData.val (d + 1 + m) = (if lr_okR (lState (lI0 x) d) then
      (lState (lI0 x) d).Msig ((BitVec.ofNat 12 (m / 4)).extractLsb' 0 11) else 0#8) := by
  have hn : ∀ j, j ≤ m → st x (d + 1 + j) ≠ 14#5 ∧ st x (d + 1 + j) ≠ 18#5 := fun j hj => by
    rw [hs j hj]; exact ⟨by decide, by decide⟩
  obtain ⟨k, a⟩ := cp_addr x d 17#5 (Or.inr rfl) (by have := hs 0 (Nat.zero_le _); simpa using this)
    (by rw [h16]; decide) m hs
  have hk : (tCp x).kphR.val (d + 1 + m) = 3#2 := by rw [k, h3]
  obtain ⟨w, dd, v, hv, -, -, -, hr⟩ := cpl_use x hq (d + 1 + m) (hs m (Nat.le_refl _)) hk
  have H := lay_hold x d h16 hld m hn
  obtain ⟨-, -, o1⟩ := H (1 + m) (by omega)
  obtain ⟨-, m0, -⟩ := H m (by omega)
  have hvm : v = d + m := by omega
  refine ⟨w, ?_⟩
  rw [dd, hr, ← caR, a, show d + 1 + m = d + (1 + m) by omega, o1, hvm, m0]

end

end Sparkle.IP.PQC.Proof.TopCopy

#print axioms Sparkle.IP.PQC.Proof.TopCopy.changed_eq
#print axioms Sparkle.IP.PQC.Proof.TopCopy.cp_step
#print axioms Sparkle.IP.PQC.Proof.TopCopy.cp_use
#print axioms Sparkle.IP.PQC.Proof.TopCopy.cpf_use
#print axioms Sparkle.IP.PQC.Proof.TopCopy.l_rd_out
#print axioms Sparkle.IP.PQC.Proof.TopCopy.cpl_use
#print axioms Sparkle.IP.PQC.Proof.TopCopy.cp_addr
#print axioms Sparkle.IP.PQC.Proof.TopCopy.cpf_byte
#print axioms Sparkle.IP.PQC.Proof.TopCopy.lay_copy
#print axioms Sparkle.IP.PQC.Proof.TopCopy.lay_copy_nocmd
#print axioms Sparkle.IP.PQC.Proof.TopCopy.lay_hold
#print axioms Sparkle.IP.PQC.Proof.TopCopy.cpl_byte
