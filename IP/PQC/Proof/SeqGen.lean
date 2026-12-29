/-
  IP.PQC.Proof.SeqGen — the SIGNER SEQUENCER'S WIRING as an abstract configuration, its consequences proved once for
  ANY configuration with that wiring, and the generated top as one instance (notes/pqc/shared-sponge.md, 15.12).

  The repository has no generated DEDICATED signer top with the same units (`SignerTopHW.lean` uses the older units
  `keygenHW` / `htLayerHW` with private sponges, not `keygenHWKept3PortMem` / `htLayerHWPortMem`; the other generated
  tops all share one sponge). So the dedicated side is an abstract configuration: a keygen run `kx` and a layer run
  `lx` (each wired to its own sponges elsewhere: `KDedWired`, `LDedWired`) driven by a sequencer `SeqW` that satisfies
  the WIRING HYPOTHESES `SeqOK`, the explicit transcription of the generated top's wiring:
  * the sequencer state follows `stNext` (TopSeqView's transcription of the generated `stNew`) with keygen's `done` =
    `doneR` and the layer's `done` / `fail`; `keyValidR` follows the generated line; the command lets are low outside
    `IDLE`, `doneLast` outside `OUT`; a sign start has a valid key and no seed byte;
  * keygen's `start` = (`st` = `KG_S`), its `loadEn` = the seed load; the layer's `start` = (`st` = `L_S`);
  * READ WIRING: outside `RD` keygen's read inputs are the layer's `kRdLevel` / `kRdIdx` / `kRdByte`;
  * LATENCY: the layer's `kRdData` at `t + 1` is keygen's `rdData` at `t` (the register `kdR`).
  `top_seqOK`: the generated top satisfies `SeqOK` (from the kernel-`rfl` facts of TopSeqView), so the hypotheses on
  the dedicated side are exactly the wiring the shared top has.

  PROVED for any `SeqOK` configuration (the proofs of TopSeqInv, restated for the abstract wiring):
  * `g_inv` (NON-CONFLICT): keygen busy only in `KG_W`, the layer only in `L_W`;
  * `g_cap_phase`: at a capture of the layer, over `t - 3 .. t` the sequencer is in `L_W` (not `RD`: keygen's read
    inputs are the layer's), keygen is idle, launches nothing, runs nothing and gets no command;
  * `g_cap_read`: the captured word is keygen's kept memory at `t - 2` at the address formed at `t - 3`;
  * `g_sign_back`, `g_kv_inv`, `g_kv_hist`, `g_sign_key`: the sign start of a sign state, the key history, keygen
    without command and held (up to `nrm`) from its last completion `d` before the sign start;
  * `g_cap_key` (THE CONFIGURATION'S OWN KEPT WORD): every capture reads `kWord` of keygen's state at `d`;
  * `g_key_port`: that `d` is three cycles after a keygen port `done` `p`, and the number of keygen port `done`s
    before the sign start is the number before `p` plus one.
-/
import IP.PQC.Proof.TopSeqInv
import IP.PQC.Proof.KeygenLoc

set_option linter.unusedVariables false

namespace Sparkle.IP.PQC.Proof.SeqGen

open Sparkle.Core Sparkle.Core.Domain Sparkle.Core.Signal
open Sparkle.IP.PQC.Proof.TopSeqView (stNext)
open Sparkle.IP.PQC.Proof.TopSeqInv (inSign sn_back sn_2 sn_3 k_idle_stay l_idle_stay l_fail_run kv kWord kWord_nrm
  keptRdAt_nrm inSign_ne)
open Sparkle.IP.PQC.Proof.KeygenStep Sparkle.IP.PQC.Proof.KeygenModel Sparkle.IP.PQC.Proof.KeygenSplit
open Sparkle.IP.PQC.Proof.LayerLink (LSt LInV lS0)
open Sparkle.IP.PQC.Proof.LayerSplit Sparkle.IP.PQC.Proof.LayerPhi
open Sparkle.IP.PQC.Proof.KeygenResult (kNoCmd idle_ctl k_idle_run rdAddr_in rdAddr_nrm)

/-- Keygen's run on inputs `x`. -/
abbrev KR (x : Nat → KInV) (t : Nat) : KSt := Sparkle.IP.PQC.Proof.KeygenSplit.R x t
/-- The layer's run on inputs `x`. -/
abbrev LR (x : Nat → LInV) (t : Nat) : LSt := Sparkle.IP.PQC.Proof.LayerChain.R x t

/-- The sequencer's signals (value level): its state, `keyValidR`, the seed load (`idle && loadEn`), and the other
    arguments of `stNext` (sweep end, the command lets, the step-end lets, the digest's / FORS's results, `lyR == 2`,
    `doneLast`). -/
structure SeqW where
  st : Nat → BitVec 5
  kv : Nat → Bool
  ld : Nat → Bool
  sw : Nat → Bool
  cClr : Nat → Bool
  cKg : Nat → Bool
  cSOk : Nat → Bool
  cSNo : Nat → Bool
  cKNo : Nat → Bool
  se : Nat → Bool
  df : Nat → Bool
  dfl : Nat → Bool
  fd : Nat → Bool
  cp : Nat → Bool
  ly2 : Nat → Bool
  dl : Nat → Bool

/-- THE WIRING HYPOTHESES (see the header): the sequencer `W` drives keygen `kx` and the layer `lx` as the generated
    top does. -/
structure SeqOK (W : SeqW) (kx : Nat → KInV) (lx : Nat → LInV) : Prop where
  st0 : W.st 0 = 0#5
  kv0 : W.kv 0 = false
  step : ∀ t, W.st (t + 1) = stNext (W.st t) (W.sw t) (W.cClr t) (W.cKg t) (W.cSOk t) (W.cSNo t) (W.cKNo t)
    (kr_doneR (KR kx t)) (W.se t) (W.df t) (W.dfl t) (W.fd t) (W.cp t) (lr_doneR (LR lx t)) (lr_failR (LR lx t))
    (W.ly2 t) (W.dl t)
  kvs : ∀ t, W.kv (t + 1) = (if W.cClr t then false else if W.ld t then false else if W.cKg t then false else
    if (W.st t == 3#5 && kr_doneR (KR kx t)) then true else W.kv t)
  off : ∀ t, W.st t ≠ 1#5 → W.cClr t = false ∧ W.cKg t = false ∧ W.cSOk t = false ∧ W.cSNo t = false ∧
    W.cKNo t = false ∧ W.ld t = false
  dlo : ∀ t, W.st t ≠ 18#5 → W.dl t = false
  sok : ∀ t, W.cSOk t = true → W.kv t = true ∧ W.ld t = false
  kst : ∀ t, (kx t).start = (W.st t == 2#5)
  kld : ∀ t, (kx t).loadEn = W.ld t
  lst : ∀ t, (lx t).start = (W.st t == 15#5)
  krd : ∀ t, W.st t ≠ 4#5 → (kx t).rdLevel = lr_kLvR (LR lx t) ∧ (kx t).rdIdx = lr_kIxR (LR lx t) ∧
    (kx t).rdByte = lr_kBR (LR lx t)
  kdr : ∀ t, (lx (t + 1)).kRdData = kl_memByte2 (KR kx t)

section G

variable {W : SeqW} {kx : Nat → KInV} {lx : Nat → LInV}

theorem kR_succ (x : Nat → KInV) (t : Nat) : KR x (t + 1) = kP (KR x t) (x t) := rfl
theorem lR_succ (x : Nat → LInV) (t : Nat) : LR x (t + 1) = lP (LR x t) (x t) := rfl
theorem kR_zero (x : Nat → KInV) : kr_stR (KR x 0) = 0#6 := rfl
theorem lR_zero (x : Nat → LInV) : lr_stR (LR x 0) = 0#5 := rfl

/-- The sequencer's next state outside `IDLE` and `OUT`. -/
theorem g_st_step (h : SeqOK W kx lx) (t : Nat) (h1 : W.st t ≠ 1#5) (h18 : W.st t ≠ 18#5) :
    W.st (t + 1) = stNext (W.st t) (W.sw t) false false false false false (kr_doneR (KR kx t)) (W.se t) (W.df t)
      (W.dfl t) (W.fd t) (W.cp t) (lr_doneR (LR lx t)) (lr_failR (LR lx t)) (W.ly2 t) false := by
  obtain ⟨a1, a2, a3, a4, a5, -⟩ := h.off t h1
  rw [h.step t, a1, a2, a3, a4, a5, h.dlo t h18]

theorem kidle_next (h : SeqOK W kx lx) (t : Nat) (h0 : kr_stR (KR kx t) = 0#6) (h2 : W.st t ≠ 2#5) :
    kr_stR (KR kx (t + 1)) = 0#6 :=
  k_idle_stay _ _ h0 (by rw [h.kst]; simpa using h2)

theorem lidle_next (h : SeqOK W kx lx) (t : Nat) (h0 : lr_stR (LR lx t) = 0#5) (h15 : W.st t ≠ 15#5) :
    lr_stR (LR lx (t + 1)) = 0#5 :=
  l_idle_stay _ _ h0 (by rw [h.lst]; simpa using h15)

/-- NON-CONFLICT (`seq_inv` for any `SeqOK` configuration): keygen is busy only while the sequencer is in `KG_W`, the
    layer only in `L_W`. Hypotheses: keygen's port quiet outside requests; the layer's `LInv2` (its `done` only at
    `IDLE`; from its run contract). -/
theorem g_inv (h : SeqOK W kx lx) (hq : ∀ t, kReq (KR kx t) = false → (kx t).dn = false)
    (hl : ∀ t, Sparkle.IP.PQC.Proof.LayerHold.LInv2 (LR lx t)) :
    ∀ t, (kr_stR (KR kx t) ≠ 0#6 → W.st t = 3#5) ∧ (lr_stR (LR lx t) ≠ 0#5 → W.st t = 16#5) := by
  have hK : ∀ t, InvK (KR kx t) := fun t => run_invK _ hq t
  intro t
  induction t with
  | zero => exact ⟨fun c => absurd (kR_zero kx) c, fun c => absurd (lR_zero lx) c⟩
  | succ t ih =>
    obtain ⟨hk, hlw⟩ := ih
    have kI : W.st t ≠ 3#5 → kr_stR (KR kx t) = 0#6 := fun c => Classical.byContradiction fun c' => c (hk c')
    have lI : W.st t ≠ 16#5 → lr_stR (LR lx t) = 0#5 := fun c => Classical.byContradiction fun c' => c (hlw c')
    by_cases h2 : W.st t = 2#5
    · have e : W.st (t + 1) = 3#5 := by
        rw [g_st_step h t (by rw [h2]; decide) (by rw [h2]; decide), h2]; exact Sparkle.IP.PQC.Proof.TopSeqInv.nx2 _ _ _ _ _ _ _ _ _ _
      exact ⟨fun _ => e, fun c => absurd (lidle_next h t (lI (by rw [h2]; decide)) (by rw [h2]; decide)) c⟩
    by_cases h3 : W.st t = 3#5
    · refine ⟨fun c => ?_, fun c => absurd (lidle_next h t (lI (by rw [h3]; decide)) (by rw [h3]; decide)) c⟩
      cases hd : kr_doneR (KR kx t)
      · rw [g_st_step h t (by rw [h3]; decide) (by rw [h3]; decide), h3, hd]
        exact Sparkle.IP.PQC.Proof.TopSeqInv.nx3 _ _ _ _ _ _ _ _ _
      · exact absurd (kidle_next h t ((hK t).dn hd) (by rw [h3]; decide)) c
    by_cases h15 : W.st t = 15#5
    · have e : W.st (t + 1) = 16#5 := by
        rw [g_st_step h t (by rw [h15]; decide) (by rw [h15]; decide), h15]
        exact Sparkle.IP.PQC.Proof.TopSeqInv.nx15 _ _ _ _ _ _ _ _ _ _
      exact ⟨fun c => absurd (kidle_next h t (kI h3) (by rw [h15]; decide)) c, fun _ => e⟩
    by_cases h16 : W.st t = 16#5
    · refine ⟨fun c => absurd (kidle_next h t (kI h3) (by rw [h16]; decide)) c, fun c => ?_⟩
      cases hd : lr_doneR (LR lx t)
      · cases hf : lr_failR (LR lx t)
        · rw [g_st_step h t (by rw [h16]; decide) (by rw [h16]; decide), h16, hd, hf]
          exact Sparkle.IP.PQC.Proof.TopSeqInv.nx16 _ _ _ _ _ _ _ _
        · exact absurd (lidle_next h t (l_fail_run lx t hf) (by rw [h16]; decide)) c
      · exact absurd (lidle_next h t ((hl t).lD hd) (by rw [h16]; decide)) c
    exact ⟨fun c => absurd (kidle_next h t (kI h3) h2) c, fun c => absurd (lidle_next h t (lI h16) h15) c⟩

/-- THE PHASE OF A CAPTURE (`cap_phase` for any `SeqOK` configuration): at a capture cycle `t` of the layer, over
    `t - 3 .. t` the sequencer is in `L_W` (so not in `RD`: keygen's read inputs are the layer's), keygen is idle with
    no launch and no running operation and gets no command, and the layer's read address is that of `t`. -/
theorem g_cap_phase (h : SeqOK W kx lx) (hq : ∀ t, kReq (KR kx t) = false → (kx t).dn = false)
    (hl : ∀ t, Sparkle.IP.PQC.Proof.LayerHold.LInv2 (LR lx t)) (t : Nat)
    (hc : Sparkle.IP.PQC.Proof.LayerKRead.lCap (LR lx t) = true) :
    3 ≤ t ∧ ∀ j, j ≤ 3 → W.st (t - j) = 16#5 ∧ kr_stR (KR kx (t - j)) = 0#6 ∧
      kr_launchR (KR kx (t - j)) = false ∧ kr_opRunR (KR kx (t - j)) = false ∧ kNoCmd (kx (t - j)) ∧
      Sparkle.IP.PQC.Proof.LayerChain.lKAddr (LR lx (t - j)) = Sparkle.IP.PQC.Proof.LayerChain.lKAddr (LR lx t) := by
  obtain ⟨h3, -, hh⟩ := Sparkle.IP.PQC.Proof.LayerKCap.l_cap_hist (LR lx) lx (fun _ => rfl) rfl t hc
  have hnz : lr_stR (LR lx t) ≠ 0#5 := by
    simp only [Sparkle.IP.PQC.Proof.LayerKRead.lCap, ll_isT_RD, ll_isR_RD, Bool.and_eq_true, Bool.or_eq_true,
      beq_iff_eq] at hc
    rcases hc.1 with e | e <;> rw [e] <;> decide
  refine ⟨h3, fun j hj => ?_⟩
  obtain ⟨a1, a2, a3, a4⟩ := hh j hj
  have hs : W.st (t - j) = 16#5 := (g_inv h hq hl (t - j)).2 (by rw [a1]; exact hnz)
  have hk : kr_stR (KR kx (t - j)) = 0#6 :=
    Classical.byContradiction fun c => by have := (g_inv h hq hl (t - j)).1 c; rw [hs] at this; exact absurd this (by decide)
  obtain ⟨hla, hop, -⟩ := idle_ctl _ hq _ hk
  obtain ⟨-, -, -, -, -, hld⟩ := h.off (t - j) (by rw [hs]; decide)
  refine ⟨hs, hk, hla, hop, ⟨by rw [h.kst, hs]; rfl, by rw [h.kld, hld]⟩, ?_⟩
  simp only [Sparkle.IP.PQC.Proof.LayerChain.lKAddr, a2, a3, a4]

/-- THE WORD A CAPTURE READS (`cap_read` for any `SeqOK` configuration; READ WIRING and LATENCY): at a capture cycle
    `t`, `kRdData` is keygen's kept memory at `t - 2` at the address formed at `t - 3` from the layer's read address. -/
theorem g_cap_read (h : SeqOK W kx lx) (hq : ∀ t, kReq (KR kx t) = false → (kx t).dn = false)
    (hl : ∀ t, Sparkle.IP.PQC.Proof.LayerHold.LInv2 (LR lx t)) (t : Nat)
    (hc : Sparkle.IP.PQC.Proof.LayerKRead.lCap (LR lx t) = true) :
    (lx t).kRdData = keptRdAt (KR kx (t - 2))
      (kl_rdAddr (KR kx (t - 3)) (kv (Sparkle.IP.PQC.Proof.LayerChain.lKAddr (LR lx t)))) := by
  obtain ⟨h3, hp⟩ := g_cap_phase h hq hl t hc
  obtain ⟨hs, hk, hla, hop, -, ha⟩ := hp 3 (by omega)
  obtain ⟨c, rfl⟩ : ∃ c, t = c + 3 := ⟨t - 3, by omega⟩
  simp only [show c + 3 - 3 = c by omega, show c + 3 - 2 = c + 1 by omega] at *
  rw [show c + 3 = (c + 2) + 1 by omega, h.kdr (c + 2)]
  rw [show c + 2 = c + 2 from rfl, k_rd_port _ c hk hla hop]
  simp only [Sparkle.IP.PQC.Proof.LayerChain.lKAddr, Prod.mk.injEq] at ha
  obtain ⟨ha1, ha2, ha3⟩ := ha
  obtain ⟨r1, r2, r3⟩ := h.krd c (by rw [hs]; decide)
  congr 1
  apply rdAddr_in
  · rw [r1]; exact ha1
  · rw [r2]; exact ha2
  · rw [r3]; exact ha3

/-- A sign state at `t` is reached from a sign start (`cSOk`) at `s0 < t` through sign states only. -/
theorem g_sign_back (h : SeqOK W kx lx) : ∀ t, inSign (W.st t) →
    ∃ s0, s0 < t ∧ W.cSOk s0 = true ∧ ∀ u, s0 < u → u ≤ t → inSign (W.st u) := by
  intro t
  induction t with
  | zero => intro c; rw [h.st0] at c; exact absurd c (by unfold inSign; decide)
  | succ t ih =>
    intro c
    rcases sn_back _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (h.step t).symm c with hs | hs
    · obtain ⟨s0, a, b, e⟩ := ih hs
      exact ⟨s0, by omega, b, fun u h1 h2 => if q : u = t + 1 then q ▸ c else e u h1 (by omega)⟩
    · exact ⟨t, by omega, hs, fun u h1 h2 => by rw [show u = t + 1 by omega]; exact c⟩

/-- The key is invalid in `KG_S` / `KG_W`. -/
theorem g_kv_inv (h : SeqOK W kx lx) : ∀ t, (W.st t = 2#5 ∨ W.st t = 3#5) → W.kv t = false := by
  intro t
  induction t with
  | zero => intro c; rw [h.st0] at c; rcases c with c | c <;> exact absurd c (by decide)
  | succ t ih =>
    intro c
    rw [h.kvs t]
    cases c1 : W.cClr t
    · cases c2 : W.ld t
      · cases c3 : W.cKg t
        · simp only [Bool.false_eq_true, ↓reduceIte]
          have e := (h.step t).symm
          rw [c1, c3] at e
          rcases c with c | c
          · exact absurd (sn_2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ e c) (by decide)
          · rcases sn_3 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ e c with h2 | ⟨h3, hd⟩
            · rw [h2]; simpa using ih (Or.inl h2)
            · rw [h3, hd]; simpa using ih (Or.inr h3)
        · simp
      · simp
    · simp

/-- THE KEYGEN HISTORY OF A VALID KEY: a cycle `d < s` in `KG_W` with keygen's `done`, and no `KG_S` / `KG_W` and no
    seed load over `d + 1 .. s - 1`. -/
theorem g_kv_hist (h : SeqOK W kx lx) : ∀ s, W.kv s = true →
    ∃ d, d < s ∧ W.st d = 3#5 ∧ kr_doneR (KR kx d) = true ∧
      ∀ u, d < u → u < s → W.st u ≠ 2#5 ∧ W.st u ≠ 3#5 ∧ W.ld u = false := by
  intro s
  induction s with
  | zero => intro c; rw [h.kv0] at c; exact absurd c (by decide)
  | succ s ih =>
    intro c
    rw [h.kvs s] at c
    cases c1 : W.cClr s
    · cases c2 : W.ld s
      · cases c3 : W.cKg s
        · simp only [c1, c2, c3, Bool.false_eq_true, ↓reduceIte] at c
          cases c4 : (W.st s == 3#5 && kr_doneR (KR kx s))
          · simp only [c4, Bool.false_eq_true, ↓reduceIte] at c
            obtain ⟨d, a, b, e, f⟩ := ih c
            refine ⟨d, by omega, b, e, fun u h1 h2 => ?_⟩
            by_cases hu : u = s
            · subst hu
              refine ⟨fun e2 => ?_, fun e3 => ?_, c2⟩
              · rw [g_kv_inv h u (Or.inl e2)] at c; exact absurd c (by decide)
              · rw [g_kv_inv h u (Or.inr e3)] at c; exact absurd c (by decide)
            · exact f u h1 (by omega)
          · simp only [Bool.and_eq_true, beq_iff_eq] at c4
            exact ⟨s, by omega, c4.1, c4.2, fun u h1 h2 => absurd h2 (by omega)⟩
        · simp [c1, c2, c3] at c
      · simp [c1, c2] at c
    · simp [c1] at c

/-- The key history of a sign-state cycle `u` (`SignKey` for any `SeqOK` configuration). -/
def GKey (W : SeqW) (kx : Nat → KInV) (u s0 d : Nat) : Prop :=
  d < s0 ∧ s0 < u ∧ W.st s0 = 1#5 ∧ W.cSOk s0 = true ∧ (∀ v, s0 < v → v ≤ u → inSign (W.st v)) ∧ W.st d = 3#5 ∧
  kr_doneR (KR kx d) = true ∧ kr_stR (KR kx d) = 0#6 ∧ (∀ v, d < v → v < s0 → W.st v ≠ 2#5 ∧ W.st v ≠ 3#5)

theorem k_nocmd_g (h : SeqOK W kx lx) (u : Nat) (h2 : W.st u ≠ 2#5) (hl : W.ld u = false) : kNoCmd (kx u) :=
  ⟨by rw [h.kst]; simpa using h2, by rw [h.kld, hl]⟩

/-- KEYGEN DURING A SIGN (`sign_key` for any `SeqOK` configuration): keygen gets no command from its last completion
    `d` before the sign start to `u`, and its state over `d .. u + 1` is its state at `d` up to `nrm`. -/
theorem g_sign_key (h : SeqOK W kx lx) (hq : ∀ t, kReq (KR kx t) = false → (kx t).dn = false) (u : Nat)
    (hsig : inSign (W.st u)) :
    ∃ s0 d, GKey W kx u s0 d ∧ (∀ v, d ≤ v → v ≤ u → kNoCmd (kx v)) ∧
      ∀ m, d + m ≤ u + 1 → nrm (KR kx (d + m)) = nrm (KR kx d) := by
  obtain ⟨s0, hs0t, hok, hrange⟩ := g_sign_back h u hsig
  have hs1 : W.st s0 = 1#5 := Classical.byContradiction fun c => by rw [(h.off s0 c).2.2.1] at hok; exact absurd hok (by decide)
  obtain ⟨hkv, hl0⟩ := h.sok s0 hok
  obtain ⟨d, hds, hd3, hdd, hdr⟩ := g_kv_hist h s0 hkv
  have hd0 : kr_stR (KR kx d) = 0#6 := (run_invK _ hq d).dn hdd
  have nocmd : ∀ v, d ≤ v → v ≤ u → kNoCmd (kx v) := by
    intro v h1 h2
    by_cases a : v = d
    · subst a; exact k_nocmd_g h _ (by rw [hd3]; decide) (h.off _ (by rw [hd3]; decide)).2.2.2.2.2
    by_cases b : v < s0
    · obtain ⟨n2, -, nl⟩ := hdr v (by omega) b
      exact k_nocmd_g h _ n2 nl
    by_cases c : v = s0
    · rw [c]; exact k_nocmd_g h _ (by rw [hs1]; decide) hl0
    · obtain ⟨n1, n2, -⟩ := inSign_ne (hrange v (by omega) (by omega))
      exact k_nocmd_g h _ n2 (h.off v n1).2.2.2.2.2
  refine ⟨s0, d, ⟨hds, hs0t, hs1, hok, hrange, hd3, hdd, hd0, fun v a b => ⟨(hdr v a b).1, (hdr v a b).2.1⟩⟩,
    nocmd, fun m hm => ?_⟩
  exact k_idle_run _ hq d hd0 m (fun j hj => nocmd (d + j) (by omega) (by omega))

/-- THE CONFIGURATION'S OWN KEPT WORD (`top_cap_key` for any `SeqOK` configuration): every capture of the layer at `t`
    reads, at its address, the kept word of keygen's state at `d`, the last keygen completion before the sign start
    `s0`; keygen's state at the read is that state up to `nrm`. -/
theorem g_cap_key (h : SeqOK W kx lx) (hq : ∀ t, kReq (KR kx t) = false → (kx t).dn = false)
    (hl : ∀ t, Sparkle.IP.PQC.Proof.LayerHold.LInv2 (LR lx t)) (t : Nat)
    (hc : Sparkle.IP.PQC.Proof.LayerKRead.lCap (LR lx t) = true) :
    ∃ s0 d, GKey W kx t s0 d ∧ s0 + 3 < t ∧
      (lx t).kRdData = kWord (KR kx d) (Sparkle.IP.PQC.Proof.LayerChain.lKAddr (LR lx t)) ∧
      nrm (KR kx (t - 2)) = nrm (KR kx d) := by
  obtain ⟨h3, hp⟩ := g_cap_phase h hq hl t hc
  have hsig : inSign (W.st t) := by
    have := (hp 0 (by omega)).1; rw [Nat.sub_zero] at this; rw [this]; unfold inSign; decide
  obtain ⟨s0, d, hk, -, hn⟩ := g_sign_key h hq t hsig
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
  refine ⟨s0, d, hk, hs03, ?_, r2⟩
  rw [g_cap_read h hq hl t hc, ← keptRdAt_nrm, ← rdAddr_nrm, r2, r3, ← kWord_nrm]
  rfl

theorem kndone_dn (x : Nat → KInV) (p : Nat) (h : (x p).dn = true) : kndone x (p + 1) = kndone x p + 1 := by
  unfold kndone
  rw [Sparkle.IP.PQC.Proof.DigestModel.acc_step]; simp only [h, ite_true]
  simp

theorem kndone_const (x : Nat → KInV) (a : Nat) : ∀ n, (∀ u, a ≤ u → u < a + n → (x u).dn = false) →
    kndone x (a + n) = kndone x a
  | 0 => fun _ => rfl
  | n + 1 => fun hn => by
    have e := kndone_const x a n (fun u h1 h2 => hn u h1 (by omega))
    unfold kndone at e ⊢
    rw [show a + (n + 1) = (a + n) + 1 by omega, Sparkle.IP.PQC.Proof.DigestModel.acc_step]
    simp only [hn (a + n) (by omega) (by omega), Bool.false_eq_true, ite_false, List.append_nil]
    exact e

/-- No seed load between the last completion `d` and the sign start `s0` of a key history: a seed load clears the
    key, and only a completion in `KG_W` sets it again. -/
theorem g_key_noload (h : SeqOK W kx lx) (u s0 d : Nat) (hk : GKey W kx u s0 d) :
    ∀ v, d < v → v < s0 → W.ld v = false := by
  intro v h1 h2
  apply Classical.byContradiction
  intro hl
  have hl' : W.ld v = true := by simpa using hl
  have hz : ∀ n, v + 1 + n ≤ s0 → W.kv (v + 1 + n) = false := by
    intro n
    induction n with
    | zero => intro _; rw [Nat.add_zero, h.kvs v, hl']; cases W.cClr v <;> rfl
    | succ n ih =>
      intro hn
      rw [show v + 1 + (n + 1) = (v + 1 + n) + 1 by omega, h.kvs]
      have h3 := (hk.2.2.2.2.2.2.2.2 (v + 1 + n) (by omega) (by omega)).2
      have e3 : (W.st (v + 1 + n) == 3#5) = false := by simpa using h3
      rw [e3, ih (by omega)]
      cases W.cClr (v + 1 + n) <;> cases W.ld (v + 1 + n) <;> cases W.cKg (v + 1 + n) <;> rfl
  have := hz (s0 - (v + 1)) (by omega)
  rw [show v + 1 + (s0 - (v + 1)) = s0 by omega, (h.sok s0 hk.2.2.2.1).1] at this
  exact absurd this (by decide)

/-- KEYGEN HELD OVER A KEY HISTORY: in `GKey W kx u s0 d`, keygen gets no command over `d .. u` and its state over
    `d .. u + 1` is its state at `d` up to `nrm` (for ANY `s0`, `d` with `GKey`, not only the ones `g_sign_key`
    constructs). -/
theorem g_key_hold (h : SeqOK W kx lx) (hq : ∀ t, kReq (KR kx t) = false → (kx t).dn = false) (u s0 d : Nat)
    (hk : GKey W kx u s0 d) :
    (∀ v, d ≤ v → v ≤ u → kNoCmd (kx v)) ∧ ∀ m, d + m ≤ u + 1 → nrm (KR kx (d + m)) = nrm (KR kx d) := by
  obtain ⟨hds, hs0t, hs1, hok, hrange, hd3, hdd, hd0, hdr⟩ := hk
  have hl0 := (h.sok s0 hok).2
  have hnl := g_key_noload h u s0 d ⟨hds, hs0t, hs1, hok, hrange, hd3, hdd, hd0, hdr⟩
  have nocmd : ∀ v, d ≤ v → v ≤ u → kNoCmd (kx v) := by
    intro v h1 h2
    by_cases a : v = d
    · subst a; exact k_nocmd_g h _ (by rw [hd3]; decide) (h.off _ (by rw [hd3]; decide)).2.2.2.2.2
    by_cases b : v < s0
    · exact k_nocmd_g h _ (hdr v (by omega) b).1 (hnl v (by omega) b)
    by_cases c : v = s0
    · rw [c]; exact k_nocmd_g h _ (by rw [hs1]; decide) hl0
    · obtain ⟨n1, n2, -⟩ := inSign_ne (hrange v (by omega) (by omega))
      exact k_nocmd_g h _ n2 (h.off v n1).2.2.2.2.2
  exact ⟨nocmd, fun m hm => k_idle_run _ hq d hd0 m (fun j hj => nocmd (d + j) (by omega) (by omega))⟩

/-- THE KEYGEN PORT HISTORY OF A KEY: in `GKey W kx u s0 d`, `d = p + 3` for a keygen port `done` at `p` (the fold's
    hash), keygen is busy without hash launch over `p + 1`, `p + 2`, and the number of keygen port `done`s before the
    sign start `s0` is the number before `p` plus one (no port `done` over `p + 1 .. s0 - 1`). -/
theorem g_key_port (h : SeqOK W kx lx) (hq : ∀ t, kReq (KR kx t) = false → (kx t).dn = false) (u s0 d : Nat)
    (hk : GKey W kx u s0 d) :
    ∃ p, d = p + 3 ∧ (kx p).dn = true ∧
      (∀ j, j < 2 → kr_stR (KR kx (p + 1 + j)) ≠ 0#6 ∧ kLaunchH (KR kx (p + 1 + j)) = false) ∧
      kndone kx s0 = kndone kx p + 1 := by
  have hn := (g_key_hold h hq u s0 d hk).2
  obtain ⟨p, hdp, hpd, hstr, -, hn1, hn2⟩ := Sparkle.IP.PQC.Proof.KeygenLoc.k_done_phase kx hq d hk.2.2.2.2.2.2.1
  refine ⟨p, hdp, hpd, hstr, ?_⟩
  have hidle : ∀ v, d ≤ v → v < s0 → (kx v).dn = false := by
    intro v h1 h2
    have e := hn (v - d) (by have := hk.2.1; omega)
    rw [show d + (v - d) = v by omega] at e
    have hs : kr_stR (KR kx v) = 0#6 := by
      have := congrArg kr_stR e; change kr_stR (KR kx v) = kr_stR (KR kx d) at this
      rw [this]; exact hk.2.2.2.2.2.2.2.1
    exact hq v (idle_ctl _ hq v hs).2.2.1
  have e1 := kndone_dn kx p hpd
  have e2 := kndone_const kx (p + 1) (s0 - (p + 1)) (fun v h1 h2 => by
    rcases (show v = p + 1 ∨ v = p + 2 ∨ d ≤ v by omega) with rfl | rfl | hv
    · exact hn1
    · exact hn2
    · exact hidle v hv (by have := hk.1; omega))
  rw [show p + 1 + (s0 - (p + 1)) = s0 by have := hk.1; omega] at e2
  rw [e2, e1]

end G

/-! ## The generated top is an instance -/

section Top
open Sparkle.IP.PQC.Proof.TopSeqView Sparkle.IP.PQC.Proof.SpArbiterTop Sparkle.IP.PQC.Proof.SpArbiterTopArb
open Sparkle.IP.PQC.Proof.SpArbiterBridge (nextOf viewOf)
open Sparkle.IP.PQC.Proof.TopSeqInv (st st_step_gen cmds_off doneLast_off signOk_facts kg_start lay_start
  kg_done lay_df seq_kg seq_lay l_outs_seq idle_eq top_kdR lay_invs)
open Sparkle.IP.PQC.Proof.KeygenLink (KIn kU kState kInAt)
open Sparkle.IP.PQC.Proof.LayerLink (LIn lU lState lInAt)

variable {dom : DomainConfig}

/-- The top's sequencer signals. -/
noncomputable def topW (x : TIn dom) : SeqW :=
  ⟨fun t => st x t, fun t => (tSeq x).keyValidR.val t, fun t => (tSeq x).idle.val t && x.loadEn.val t,
   fun t => (tSeq x).sweepEnd.val t, fun t => (tSeq x).cmdClr.val t, fun t => (tSeq x).cmdKg.val t,
   fun t => (tSeq x).cmdSignOk.val t, fun t => (tSeq x).cmdSignNo.val t, fun t => (tSeq x).cmdKgNo.val t,
   fun t => (tSeq x).stEnd.val t, fun t => (tSeq x).dig.found.val t, fun t => (tSeq x).dig.fail.val t,
   fun t => (tSeq x).fors.done.val t, fun t => (tSeq x).cpEnd.val t, fun t => ((tSeq x).lyR.val t == 2#2),
   fun t => (tSeq x).doneLast.val t⟩

theorem kR_top (x : TIn dom) (t : Nat) : KR (kInAt (kI0 x)) t = kState (kI0 x) t :=
  Sparkle.IP.PQC.Proof.TopKeygenChain.k_R _ t
theorem lR_top (x : TIn dom) (t : Nat) : LR (lInAt (lI0 x)) t = lState (lI0 x) t :=
  Sparkle.IP.PQC.Proof.TopLayerInv.l_R _ t

/-- THE GENERATED TOP SATISFIES THE WIRING HYPOTHESES (from the kernel-`rfl` facts of TopSeqView): the hypotheses
    `SeqOK` put on the dedicated configuration are the wiring of the shared top. -/
theorem top_seqOK (x : TIn dom) : SeqOK (topW x) (kInAt (kI0 x)) (lInAt (lI0 x)) := by
  refine ⟨(seq_run x 0).1, (seq_run x 0).2.1, fun t => ?_, fun t => ?_, fun t h1 => ?_, fun t h => ?_, fun t h => ?_,
    fun t => kg_start x t, fun t => rfl, fun t => lay_start x t, fun t h4 => ?_, fun t => ?_⟩
  · show st x (t + 1) = _
    rw [st_step_gen x t, kg_done, (lay_df x t).1, (lay_df x t).2, kR_top, lR_top]; rfl
  · show (tSeq x).keyValidR.val (t + 1) = _
    rw [(seq_run x t).2.2.2.2, kR_top, ← kg_done]
    have hW : (tSeq x).isKG_W.val t = (st x t == 3#5) := (sq_comb x (Signal.loop (nextOf (tI x) (tB x))) t).2.2.1
    rw [hW]; rfl
  · obtain ⟨a0, a1, a2, a3, a4, a5⟩ := cmds_off x t h1
    exact ⟨a1, a2, a3, a4, a5, by show ((tSeq x).idle.val t && x.loadEn.val t) = false; rw [a0]; rfl⟩
  · exact doneLast_off x t h
  · obtain ⟨-, hk, hl⟩ := signOk_facts x t h
    exact ⟨hk, by show ((tSeq x).idle.val t && x.loadEn.val t) = false; rw [hl]; simp⟩
  · have hrd : (tSeq x).isRD.val t = false := by
      rw [(sq_comb x (Signal.loop (nextOf (tI x) (tB x))) t).2.2.2.1]; show (st x t == 4#5) = false
      have h4' : st x t ≠ 4#5 := h4
      simpa using h4'
    rw [lR_top]
    refine ⟨?_, ?_, ?_⟩
    · show (if (tSeq x).isRD.val t = true then _ else (tSeq x).lay.kRdLevel.val t) = _
      rw [hrd, seq_lay, (l_outs_seq _ t).2.2.1]; rfl
    · show (if (tSeq x).isRD.val t = true then _ else (tSeq x).lay.kRdIdx.val t) = _
      rw [hrd, seq_lay, (l_outs_seq _ t).2.2.2.1]; rfl
    · show (if (tSeq x).isRD.val t = true then _ else (tSeq x).lay.kRdByte.val t) = _
      rw [hrd, seq_lay, (l_outs_seq _ t).2.2.2.2]; rfl
  · rw [(top_kdR x t).1, (top_kdR x t).2, (Sparkle.IP.PQC.Proof.KeygenResult.k_outs (kI0 x) t).2, kR_top]

/-- The top's layer satisfies `LInv2` along its run (`lay_invs`). -/
theorem top_linv2 (x : TIn dom) (t : Nat) : Sparkle.IP.PQC.Proof.LayerHold.LInv2 (LR (lInAt (lI0 x)) t) := by
  rw [lR_top]; exact (lay_invs x t).2.1

end Top

end Sparkle.IP.PQC.Proof.SeqGen

#print axioms Sparkle.IP.PQC.Proof.SeqGen.g_inv
#print axioms Sparkle.IP.PQC.Proof.SeqGen.g_cap_phase
#print axioms Sparkle.IP.PQC.Proof.SeqGen.g_cap_read
#print axioms Sparkle.IP.PQC.Proof.SeqGen.g_sign_back
#print axioms Sparkle.IP.PQC.Proof.SeqGen.g_kv_inv
#print axioms Sparkle.IP.PQC.Proof.SeqGen.g_kv_hist
#print axioms Sparkle.IP.PQC.Proof.SeqGen.g_sign_key
#print axioms Sparkle.IP.PQC.Proof.SeqGen.g_cap_key
#print axioms Sparkle.IP.PQC.Proof.SeqGen.g_key_noload
#print axioms Sparkle.IP.PQC.Proof.SeqGen.g_key_hold
#print axioms Sparkle.IP.PQC.Proof.SeqGen.g_key_port
#print axioms Sparkle.IP.PQC.Proof.SeqGen.top_seqOK
#print axioms Sparkle.IP.PQC.Proof.SeqGen.top_linv2
