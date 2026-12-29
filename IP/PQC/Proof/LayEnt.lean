/-
  IP.PQC.Proof.LayEnt — THE ENTRY DATA OF THE FIRST `LD_L` OF A SIGN from the history before the `F_W` exit, for ANY
  sequencer with the signer's wiring (notes/pqc/shared-sponge.md, section 15.33, items 1-3).

  1. `KStep W F` (the key-buffer pointer `pP` and the key buffer `bM` outside the load phases): `pP` holds outside
     `RD`, `LD_D`, `LD_F`, `LD_L` and in `LD_F` outside segment 0; `bM` holds outside `SWP`, `RD`, `LD_D`. (Proved for
     the top and for the closed model in LayFirstE.)
  2. ONE CONFIGURATION, AT AN `F_W` EXIT `d` (`att_exit`): its last found exit `c` and the `RD -> LD_D` step `v` of
     that attempt (the last entry of `ent W c`, index `|boutS 8 W c|`), the states over `v + 1 .. d` (`LD_D` 112
     cycles, `LD_F` 52 cycles, then `D_S` / `D_W` up to `c`, `LD_I` / `F_S` / `F_W` up to `d`).
     `kw_entry`: at a later cycle `u` reached without `SWP` / `RD` / `LD_D` / `LD_F` / `LD_L`, the 21 key-buffer bytes
     from `pP + 32` are the bytes 32 .. 51 of the `LD_D` window of the attempt (`winAt F (v + 1)`; the 21st one is the
     first again: `pP < 20`, `itn20_20`). `seed_entryL`: at an `LD_L` entry the 32 seed-buffer bytes from `sP` are the
     seed window of the offers (`swin (eoff W E u)`, SeedWin's invariant). `cap_eoff`: the latched attempt cap is a
     fold over the offer history (as CopyLAgree's `h_eoff`).
  3. TWO CONFIGURATIONS (`ent_first`): at their `k`-th `F_W` exits `d1` / `d2` (`nexit` equal), from the external
     offers (`EPre`), the digest's idle commands (`DCmdPre`) and the load windows (`WinPre`) up to the exits only, and
     an `LD_L` entry `u` reached from the exit through `CP_R` / `CP_F` (states 12 / 13): the offer histories at the
     entries are EQUAL (`eq_of_last` at the attempts' `LD_D` entries, same index from the found-exit counts), the
     digest states at the last found exits are EQUAL (`exits8_st`) and held to the entries (`dig_hold`), hence equal
     key windows, seed windows, tree / leaf / height at layer 0 (`treeOf` / `leafOf` / `hOf` with `lyR = 0`) and
     attempt caps at the entries (with equal reset values of `h` and `cap`). Nothing at or after the entries is used.
-/
import IP.PQC.Proof.LayFirst
import IP.PQC.Proof.CprAgree

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Sparkle.IP.PQC.Proof.LayEnt

open Sparkle.Core
open Sparkle.IP.PQC.Proof.SeqGen Sparkle.IP.PQC.Proof.ExtHist Sparkle.IP.PQC.Proof.BoutSplit
open Sparkle.IP.PQC.Proof.KeygenModel Sparkle.IP.PQC.Proof.KeygenSplit
open Sparkle.IP.PQC.Proof.LayerLink (LSt LInV)
open Sparkle.IP.PQC.Proof.ForsModel (FInV)
open Sparkle.IP.PQC.Proof.DigestModel (DInV DSt RunOK Sim dSt)
open Sparkle.IP.PQC.Proof.DigestLoc (DCmdPre)
open Sparkle.IP.PQC.Proof.Bpre8 (DigOK DR bpre8_of)
open Sparkle.IP.PQC.Proof.DigFeed (FdS DFeed ent isEnt itn inc20 winAt winL segOf pPOf byteOf ld_run app32_ne
  WinPre w_into5 w_into6 idx_of_pre acc_le sgn_off eoff_step ent_step)
open Sparkle.IP.PQC.Proof.MemWin (MS MFeed ptr_lt itn20_20 acc_mem eoff_entry eq_of_last eoff_const)
open Sparkle.IP.PQC.Proof.CmdHist (SeqD)
open Sparkle.IP.PQC.Proof.ForsFeed (FFeed GS lf_run pPF segF dig_hold)
open Sparkle.IP.PQC.Proof.ForsBlk (inA pend inA_back pk_form)
open Sparkle.IP.PQC.Proof.SeedWin (SFeed swin sq sp_hold swOk)
open Sparkle.IP.PQC.Proof.ForsExit (isExit nexit)
open Sparkle.IP.PQC.Proof.OutGen (exit_fnd in911 nfnd count_pos cnt89)
open Sparkle.IP.PQC.Proof.CopyLAgree (hL h_eoff)
open Sparkle.IP.PQC.Proof.LayFeed (treeOf leafOf hOf treeOf_sim leafOf_sim m5)

/-! ## 1. The key-buffer pointer and buffer outside the load phases -/

/-- THE KEY-BUFFER HOLD CONDITION (see the header, item 1). -/
structure KStep (W : SeqW) (F : FdS) : Prop where
  pp : ∀ t, W.st t ≠ 4#5 → W.st t ≠ 5#5 → W.st t ≠ 6#5 → W.st t ≠ 14#5 → F.pP (t + 1) = F.pP t
  p6 : ∀ t, W.st t = 6#5 → F.seg t ≠ 0#3 → F.pP (t + 1) = F.pP t
  bm : ∀ t, W.st t ≠ 0#5 → W.st t ≠ 4#5 → W.st t ≠ 5#5 → F.bM (t + 1) = F.bM t

/-- The latched attempt cap as a fold over the offers (taken at every accepted sign command). -/
def capL (n : BitVec 33) (L : List EIn) : BitVec 33 := L.foldl (fun n e => if aSign 1#5 e then e.cap else n) n

theorem leafOf0 (h : BitVec 5) (b : BitVec 4) (s : DSt) :
    leafOf 0#2 h b s = (0#27 ++ Sparkle.IP.PQC.Proof.ForsFeed.dLeafS s) &&& m5 h := by
  simp [leafOf]
theorem hOf0 (h : BitVec 5) (b : BitVec 4) : hOf 0#2 h b = h := by
  simp [hOf]

theorem bout_fnd (W : SeqW) (c : Nat) (a : W.st c = 8#5) (b : W.st (c + 1) = 9#5) :
    boutS 8#5 W (c + 1) = boutS 8#5 W c ++ [(8#5, 9#5)] := by
  unfold boutS
  rw [Sparkle.IP.PQC.Proof.SpArbiter.acc_succ, Nat.zero_add]
  have : isOutS 8#5 W c = true := by unfold isOutS; rw [a, b]; rfl
  rw [this, a, b]; rfl

section G

variable {W : SeqW} {kx : Nat → KInV} {lx : Nat → LInV} {D : SeqD} {E : Nat → EIn} {sc : Nat → BitVec 6}
  {xD : Nat → DInV} {xf : Nat → FInV} {F : FdS} {G : GS} {M : MS} {wp : Nat → Bool}

/-- THE LATCHED ATTEMPT CAP IS A FOLD OVER THE OFFER HISTORY. -/
theorem cap_eoff (hW : SeqOK W kx lx) (he : SeqE W D E sc) (hf : DFeed W E xD F) :
    ∀ T, F.cap T = capL (F.cap 0) (eoff W E T)
  | 0 => rfl
  | T + 1 => by
    rw [hf.cps, eoff_step]
    by_cases h1 : W.st T = 1#5
    · have hs : (W.cSOk T || W.cSNo T) = aSign 1#5 (E T) := by
        rw [he.sok, he.sno, h1]; unfold aSNo aSOk
        cases aSign 1#5 (E T) <;> cases W.kv T <;> cases (E T).ld <;> rfl
      rw [hs, cap_eoff hW he hf T]
      simp only [aIdle, h1, beq_self_eq_true, Bool.true_and]
      cases hp : presented (E T)
      · obtain ⟨a, b, c, -, -⟩ := not_presented hp
        have : aSign 1#5 (E T) = false := by simp [aSign, c]
        simp [this]
      · simp only [ite_true, capL, List.foldl_append, List.foldl_cons, List.foldl_nil]
        have hm : aSign 1#5 (mask (E T)) = aSign 1#5 (E T) := rfl
        rw [hm]
        cases ha : aSign 1#5 (E T)
        · rfl
        · have hsg : (E T).sign = true := by simp only [aSign, Bool.and_eq_true] at ha; exact ha.2
          simp [mask, hsg]
    · rw [sgn_off hW T h1, cap_eoff hW he hf T]; simp [aIdle, h1]

/-- THE SEED WINDOW AT AN `LD_L` ENTRY: the 32 bytes from `sP` are the seed window of the offers up to the entry. -/
theorem seed_entryL (hW : SeqOK W kx lx) (he : SeqE W D E sc) (hm : MFeed W E kx F M) (hg : FFeed W E xf F G xD)
    (hs : SFeed W E F G M wp) (t0 : Nat) (h0 : W.st t0 ≠ 0#5) (h1 : W.st t0 ≠ 1#5) (h6 : W.st t0 ≠ 6#5)
    (h14 : W.st t0 ≠ 14#5) (h14' : W.st (t0 + 1) = 14#5) : swOk G (t0 + 1) (swin (eoff W E (t0 + 1))) := by
  have hP := (sq hW he hm hg hs t0).1 ⟨h6, h14⟩
  obtain ⟨em, eq⟩ := hs.soth t0 h0 h1
  have hc : (W.st t0 == 6#5 || W.st t0 == 14#5) = false := by simp [h6, h14]
  have hP1 := sp_hold hW hs t0 (t0 + 1) hP h0 (by omega)
    (fun v p q => by rw [show v = t0 by omega]; exact ⟨h0, h1⟩) (by rw [eq]; simp [hc]) em
  exact hP1.2.2 (fun c => by rw [h14'] at c; exact absurd c.1 (by decide))

/-- THE ATTEMPT OF AN `F_W` EXIT (see the header, item 2). -/
theorem att_exit (hW : SeqOK W kx lx) (hf : DFeed W E xD F) (hg : FFeed W E xf F G xD) (d : Nat)
    (hx : isExit W d = true) :
    ∃ c v, v + 165 ≤ c ∧ c < d ∧ W.st v = 4#5 ∧ W.st (v + 1) = 5#5 ∧ W.st c = 8#5 ∧ W.st (c + 1) = 9#5 ∧
      W.df c = true ∧ nfnd W c = nexit W d ∧
      (∀ w, v < w → w ≤ c → inA (W.st w) = true) ∧
      (∀ w, v + 165 ≤ w → w ≤ c → W.st w = 7#5 ∨ W.st w = 8#5) ∧
      (∀ w, c < w → w ≤ d → in911 (W.st w) = true) ∧
      (ent W c)[(boutS 8#5 W c).length]? = some v := by
  have hx' := hx
  simp only [isExit, Bool.and_eq_true, beq_iff_eq] at hx'
  obtain ⟨c, hcd, a8, b9, hdf, hv, hn⟩ := exit_fnd hW d hx'.1 hx'.2
  have ia : inA (W.st c) = true := by rw [a8]; decide
  obtain ⟨v, hvc, hie, hr⟩ := inA_back hW c ia
  have hie' := hie
  simp only [isEnt, Bool.and_eq_true, beq_iff_eq] at hie'
  obtain ⟨H, h6⟩ := ld_run hW hf v hie'.1 hie'.2
  have h5' : W.st (v + 112) = 5#5 := by have := (H 111 (by omega)).st; rwa [show v + 1 + 111 = v + 112 by omega] at this
  have h6' : W.st (v + 113) = 6#5 := by rwa [show v + 1 + 112 = v + 113 by omega] at h6
  obtain ⟨HF, h7⟩ := lf_run hW hg (v + 112) h5' h6'
  have h7' : W.st (v + 165) = 7#5 := by rwa [show v + 112 + 1 + 52 = v + 165 by omega] at h7
  -- `c` lies after the `LD_D` / `LD_F` phases
  have hc165 : v + 165 ≤ c := by
    apply Classical.byContradiction; intro hlt
    by_cases a : c ≤ v + 112
    · have := (H (c - (v + 1)) (by omega)).st
      rw [show v + 1 + (c - (v + 1)) = c by omega, a8] at this; exact absurd this (by decide)
    · have := (HF (c - (v + 113)) (by omega)).st
      rw [show v + 112 + 1 + (c - (v + 113)) = c by omega, a8] at this; exact absurd this (by decide)
  -- from `v + 165` to `c` only `D_S` / `D_W`
  have h78 : ∀ n, v + 165 + n ≤ c → W.st (v + 165 + n) = 7#5 ∨ W.st (v + 165 + n) = 8#5 := by
    intro n
    induction n with
    | zero => intro _; exact Or.inl h7'
    | succ n ih =>
      intro hn'
      have hp := ih (by omega)
      have hi := hr (v + 165 + (n + 1)) (by omega) (by omega)
      have key : ∀ s : BitVec 5, inA s = true → s = 5#5 ∨ s = 6#5 ∨ s = 7#5 ∨ s = 8#5 := by decide +kernel
      rcases key _ hi with e | e | e | e
      · rcases w_into5 hW (v + 165 + n) (by rw [show v + 165 + n + 1 = v + 165 + (n + 1) by omega]; exact e) with
          f | f <;> rcases hp with g | g <;> rw [g] at f <;> exact absurd f (by decide)
      · rcases w_into6 hW (v + 165 + n) (by rw [show v + 165 + n + 1 = v + 165 + (n + 1) by omega]; exact e) with
          f | f <;> rcases hp with g | g <;> rw [g] at f <;> exact absurd f (by decide)
      · exact Or.inl e
      · exact Or.inr e
  -- `v` is the last entry of `ent W c`
  have hlen := (pk_form hW c).2
  rw [ia] at hlen
  simp only [ite_true] at hlen
  have hidx : (ent W c)[(ent W c).length - 1]? = some v := by
    have hrange : ∀ w, v + 1 ≤ w → w < c → isEnt W w = false := fun w a b => by
      have := hr w (by omega) (by omega)
      have key : ∀ s : BitVec 5, inA s = true → s ≠ 4#5 := by decide +kernel
      have h4 := key _ this
      simp only [isEnt, Bool.and_eq_false_iff, beq_eq_false_iff_ne, ne_eq]
      exact Or.inl h4
    have hc : ent W c = ent W (v + 1) := by
      have : ∀ n, v + 1 + n ≤ c → ent W (v + 1 + n) = ent W (v + 1) := by
        intro n
        induction n with
        | zero => intro _; rfl
        | succ n ih =>
          intro hn'
          rw [show v + 1 + (n + 1) = v + 1 + n + 1 by omega, ent_step, hrange _ (by omega) (by omega), ih (by omega)]
          simp
      have := this (c - (v + 1)) (by omega)
      rwa [show v + 1 + (c - (v + 1)) = c by omega] at this
    rw [hc, ent_step, hie]
    simp
  rw [hlen, Nat.add_sub_cancel] at hidx
  exact ⟨c, v, hc165, hcd, hie'.1, hie'.2, a8, b9, hdf, hn, hr,
    fun w a b => by have := h78 (w - (v + 165)) (by omega); rwa [show v + 165 + (w - (v + 165)) = w by omega] at this,
    hv, hidx⟩

/-- THE KEY WINDOW AT A LATER CYCLE `u`: the 21 key-buffer bytes from `pP + 32` are the `LD_D` window's bytes
    32 .. 51 of the attempt (the 21st is the first again). -/
theorem kw_entry (hW : SeqOK W kx lx) (hf : DFeed W E xD F) (hm : MFeed W E kx F M) (hg : FFeed W E xf F G xD)
    (hk : KStep W F) (v u : Nat) (h4 : W.st v = 4#5) (h5 : W.st (v + 1) = 5#5) (hvu : v + 165 ≤ u)
    (hr : ∀ w, v + 165 ≤ w → w < u →
      W.st w ≠ 0#5 ∧ W.st w ≠ 4#5 ∧ W.st w ≠ 5#5 ∧ W.st w ≠ 6#5 ∧ W.st w ≠ 14#5)
    (q : Nat) (hq : q ≤ 20) :
    F.bM u ((0#2 ++ itn inc20 q (F.pP u)) + 32#7) = winAt F (v + 1) (32 + q % 20) := by
  obtain ⟨H, h6⟩ := ld_run hW hf v h4 h5
  have H1 := H 111 (by omega)
  have hst : W.st (v + 112) = 5#5 := by have := H1.st; rwa [show v + 1 + 111 = v + 112 by omega] at this
  have h6' : W.st (v + 113) = 6#5 := by rwa [show v + 1 + 112 = v + 113 by omega] at h6
  obtain ⟨-, -, ep, -, eb, -⟩ := hg.ent6 (v + 112) hst h6'
  have hp0 : F.pP (v + 113) = F.pP (v + 1) := by
    rw [ep]; have := H1.p; rw [show v + 1 + 111 = v + 112 by omega] at this; rw [this]
    unfold pPOf; rw [show min (111 - 32) 20 = 20 by omega]
    exact itn20_20 _ (ptr_lt hW hm (v + 1)).1
  have hb0 : ∀ p : BitVec 5, F.bM (v + 113) ((0#2 ++ p) + 32#7) = F.bM (v + 1) ((0#2 ++ p) + 32#7) := by
    intro p
    rw [eb]; have := H1.bm ((0#2 ++ p) + 32#7) (fun j _ _ e => app32_ne _ _ e)
    rwa [show v + 1 + 111 = v + 112 by omega] at this
  -- through `LD_F`
  obtain ⟨HF, -⟩ := lf_run hW hg (v + 112) hst h6'
  have HF1 := HF 51 (by omega)
  have e164 : v + 112 + 1 + 51 = v + 164 := by omega
  have s164 : W.st (v + 164) = 6#5 := by rw [← e164]; exact HF1.st
  have g164 : F.seg (v + 164) = 1#3 := by rw [← e164, HF1.seg]; decide
  have p164 : F.pP (v + 164) = F.pP (v + 113) := by
    rw [← e164, HF1.p]; unfold pPF; rw [show min 51 20 = 20 by omega]
    rw [show v + 112 + 1 = v + 113 by omega]
    exact itn20_20 _ (ptr_lt hW hm (v + 113)).1
  have b164 : F.bM (v + 164) = F.bM (v + 113) := by
    rw [← e164, HF1.bm]
  have p165 : F.pP (v + 165) = F.pP (v + 1) := by
    rw [hk.p6 (v + 164) s164 (by rw [g164]; decide), p164, hp0]
  have b165 : ∀ p : BitVec 5, F.bM (v + 165) ((0#2 ++ p) + 32#7) = F.bM (v + 1) ((0#2 ++ p) + 32#7) := by
    intro p
    rw [hk.bm (v + 164) (by rw [s164]; decide) (by rw [s164]; decide) (by rw [s164]; decide), b164, hb0]
  -- held up to `u`
  have hold : ∀ n, v + 165 + n ≤ u → F.pP (v + 165 + n) = F.pP (v + 165) ∧ F.bM (v + 165 + n) = F.bM (v + 165) := by
    intro n
    induction n with
    | zero => intro _; exact ⟨rfl, rfl⟩
    | succ n ih =>
      intro hn
      obtain ⟨a0, a4, a5, a6, a14⟩ := hr (v + 165 + n) (by omega) (by omega)
      obtain ⟨ip, ib⟩ := ih (by omega)
      rw [← Nat.add_assoc, hk.pp _ a4 a5 a6 a14, hk.bm _ a0 a4 a5, ip, ib]
      exact ⟨rfl, rfl⟩
  obtain ⟨hpu, hbu⟩ := hold (u - (v + 165)) (by omega)
  rw [show v + 165 + (u - (v + 165)) = u by omega] at hpu hbu
  rw [hbu, hpu, b165, p165]
  -- the window byte
  have hlt := (ptr_lt hW hm (v + 1)).1
  have hq' : itn inc20 q (F.pP (v + 1)) = itn inc20 (q % 20) (F.pP (v + 1)) := by
    by_cases c : q < 20
    · rw [Nat.mod_eq_of_lt c]
    · rw [show q = 20 by omega]; exact itn20_20 _ hlt
  rw [hq']
  have hr20 : q % 20 < 20 := Nat.mod_lt _ (by omega)
  unfold winAt
  rw [Sparkle.IP.PQC.Proof.ForsWin.segOf_32 _ hr20]
  unfold byteOf pPOf
  simp only [show (1#3 == 0#3) = false by decide, Bool.false_eq_true, ite_false, beq_self_eq_true, ite_true]
  rw [show min (32 + q % 20 - 32) 20 = q % 20 by omega]

end G

/-! ## 3. Two configurations at their `k`-th `F_W` exits -/

section Two

variable {W1 W2 : SeqW} {kx1 kx2 : Nat → KInV} {lx1 lx2 : Nat → LInV} {D1 D2 : SeqD} {E1 E2 : Nat → EIn}
  {sc1 sc2 : Nat → BitVec 6} {xD1 xD2 : Nat → DInV} {xf1 xf2 : Nat → FInV} {F1 F2 : FdS} {G1 G2 : GS}
  {M1 M2 : MS} {wp1 wp2 : Nat → Bool} {Fs : BitVec 8 → BitVec 16 → List (BitVec 8 × Bool) → List (BitVec 8)}

/-- THE ENTRY DATA OF THE FIRST `LD_L` AFTER MATCHED `F_W` EXITS (see the header, item 3). -/
theorem ent_first (h1 : SeqOK W1 kx1 lx1) (h2 : SeqOK W2 kx2 lx2) (e1 : SeqE W1 D1 E1 sc1)
    (e2 : SeqE W2 D2 E2 sc2) (df1 : DFeed W1 E1 xD1 F1) (df2 : DFeed W2 E2 xD2 F2) (m1 : MFeed W1 E1 kx1 F1 M1)
    (m2 : MFeed W2 E2 kx2 F2 M2) (g1 : FFeed W1 E1 xf1 F1 G1 xD1) (g2 : FFeed W2 E2 xf2 F2 G2 xD2)
    (s1 : SFeed W1 E1 F1 G1 M1 wp1) (s2 : SFeed W2 E2 F2 G2 M2 wp2) (hd1 : DigOK W1 xD1) (hd2 : DigOK W2 xD2)
    (ok1 : RunOK xD1 Fs) (ok2 : RunOK xD2 Fs) (k1 : KStep W1 F1) (k2 : KStep W2 F2)
    (hh0 : G1.h 0 = G2.h 0) (hc0 : F1.cap 0 = F2.cap 0)
    (d1 d2 u1 u2 : Nat) (hc : DCmdPre xD1 xD2 d1 d2) (hep : EPre W1 E1 W2 E2 d1 d2)
    (hw : WinPre W1 F1 W2 F2 d1 d2)
    (hx1 : isExit W1 d1 = true) (hx2 : isExit W2 d2 = true) (hn : nexit W1 d1 = nexit W2 d2)
    (hu1 : d1 + 1 < u1) (hu2 : d2 + 1 < u2)
    (r1 : ∀ w, d1 < w → w < u1 → W1.st w = 12#5 ∨ W1.st w = 13#5)
    (r2 : ∀ w, d2 < w → w < u2 → W2.st w = 12#5 ∨ W2.st w = 13#5)
    (l1 : W1.st u1 = 14#5) (l2 : W2.st u2 = 14#5) :
    eoff W1 E1 u1 = eoff W2 E2 u2 ∧
    (∀ q, q ≤ 20 → F1.bM u1 ((0#2 ++ itn inc20 q (F1.pP u1)) + 32#7) =
      F2.bM u2 ((0#2 ++ itn inc20 q (F2.pP u2)) + 32#7)) ∧
    (∀ q, q < 32 → G1.sM u1 (0#2 ++ (G1.sP u1 + BitVec.ofNat 5 q)) = G2.sM u2 (0#2 ++ (G2.sP u2 + BitVec.ofNat 5 q))) ∧
    treeOf 0#2 (DR xD1 u1) = treeOf 0#2 (DR xD2 u2) ∧
    leafOf 0#2 (G1.h u1) (D1.bk u1) (DR xD1 u1) = leafOf 0#2 (G2.h u2) (D2.bk u2) (DR xD2 u2) ∧
    hOf 0#2 (G1.h u1) (D1.bk u1) = hOf 0#2 (G2.h u2) (D2.bk u2) ∧
    F1.cap u1 = F2.cap u2 := by
  obtain ⟨c1, v1, hv1, hc1, a4, a5, a8, a9, adf, an, air, a78, a911, aidx⟩ := att_exit h1 df1 g1 d1 hx1
  obtain ⟨c2, v2, hv2, hc2, b4, b5, b8, b9, bdf, bn, bir, b78, b911, bidx⟩ := att_exit h2 df2 g2 d2 hx2
  -- the found exits of the same rank
  have hb := bpre8_of h1 h2 hd1 hd2 ok1 ok2 d1 d2 hc
  have hcp := hb (c1 + 1) (c2 + 1) (by omega) (by omega)
  rw [bout_fnd _ c1 a8 a9, bout_fnd _ c2 b8 b9] at hcp
  have hk := count_pos (8#5, 9#5) _ _ hcp (by rw [cnt89, cnt89, an, bn, hn])
  have o1 : isOutS 8#5 W1 c1 = true := by unfold isOutS; rw [a8, a9]; rfl
  have o2 : isOutS 8#5 W2 c2 = true := by unfold isOutS; rw [b8, b9]; rfl
  have hdr : DR xD1 c1 = DR xD2 c2 :=
    Sparkle.IP.PQC.Proof.ForsBlk.exits8_st h1 h2 hd1 hd2 ok1 ok2 d1 d2 hc _ c1 c2 hc1 hc2 o1 o2 hk rfl
  -- the attempts' `LD_D` entries have the same index; the offer histories there are equal
  have i1 : (ent W1 d1)[(boutS 8#5 W1 c1).length]? = some v1 := idx_of_pre (acc_le (isEnt W1) id (by omega)) aidx
  have i2 : (ent W2 d2)[(boutS 8#5 W1 c1).length]? = some v2 := by
    rw [hk]; exact idx_of_pre (acc_le (isEnt W2) id (by omega)) bidx
  obtain ⟨-, -, aB, P1, c1', hP1, ha1, hb1⟩ := eoff_entry h1 e1 df1 d1 _ v1 i1
  obtain ⟨-, -, bB, P2, c2', hP2, ha2, hb2⟩ := eoff_entry h2 e2 df2 d2 _ v2 i2
  have hL := eq_of_last (false, 0#6) _ _ P1 P2 c1' c2' _ (hep (v1 + 1) (v2 + 1) (by omega) (by omega)) hP1 hP2
    ha1 hb1 ha2 hb2
  -- the states from the attempt to the entry
  have st1 : ∀ w, v1 < w → w < u1 → W1.st w ≠ 1#5 ∧ W1.st w ≠ 0#5 ∧ W1.st w ≠ 4#5 := by
    intro w a b
    have key : ∀ s : BitVec 5, inA s = true → s ≠ 1#5 ∧ s ≠ 0#5 ∧ s ≠ 4#5 := by decide +kernel
    have key2 : ∀ s : BitVec 5, in911 s = true → s ≠ 1#5 ∧ s ≠ 0#5 ∧ s ≠ 4#5 := by decide +kernel
    by_cases x1 : w ≤ c1
    · exact key _ (air w a x1)
    · by_cases x2 : w ≤ d1
      · exact key2 _ (a911 w (by omega) x2)
      · rcases r1 w (by omega) b with e | e <;> rw [e] <;> exact ⟨by decide, by decide, by decide⟩
  have st2 : ∀ w, v2 < w → w < u2 → W2.st w ≠ 1#5 ∧ W2.st w ≠ 0#5 ∧ W2.st w ≠ 4#5 := by
    intro w a b
    have key : ∀ s : BitVec 5, inA s = true → s ≠ 1#5 ∧ s ≠ 0#5 ∧ s ≠ 4#5 := by decide +kernel
    have key2 : ∀ s : BitVec 5, in911 s = true → s ≠ 1#5 ∧ s ≠ 0#5 ∧ s ≠ 4#5 := by decide +kernel
    by_cases x1 : w ≤ c2
    · exact key _ (bir w a x1)
    · by_cases x2 : w ≤ d2
      · exact key2 _ (b911 w (by omega) x2)
      · rcases r2 w (by omega) b with e | e <;> rw [e] <;> exact ⟨by decide, by decide, by decide⟩
  have eo1 : eoff W1 E1 u1 = eoff W1 E1 (v1 + 1) := by
    have := eoff_const W1 E1 (v1 + 1) (u1 - (v1 + 1)) (fun w a b => (st1 w (by omega) (by omega)).1)
    rwa [show v1 + 1 + (u1 - (v1 + 1)) = u1 by omega] at this
  have eo2 : eoff W2 E2 u2 = eoff W2 E2 (v2 + 1) := by
    have := eoff_const W2 E2 (v2 + 1) (u2 - (v2 + 1)) (fun w a b => (st2 w (by omega) (by omega)).1)
    rwa [show v2 + 1 + (u2 - (v2 + 1)) = u2 by omega] at this
  have heo : eoff W1 E1 u1 = eoff W2 E2 u2 := by rw [eo1, eo2, hL]
  -- the digest held from the found exits to the entries
  have hi1 : dSt (DR xD1 c1) = 0#3 := by
    apply Classical.byContradiction; intro c
    have := (Sparkle.IP.PQC.Proof.DigRun.d_ff xD1 c1 c).1
    rw [← hd1.fo c1, adf] at this; exact absurd this (by decide)
  have hi2 : dSt (DR xD2 c2) = 0#3 := by
    apply Classical.byContradiction; intro c
    have := (Sparkle.IP.PQC.Proof.DigRun.d_ff xD2 c2 c).1
    rw [← hd2.fo c2, bdf] at this; exact absurd this (by decide)
  have n57 : ∀ s : BitVec 5, (s = 8#5 ∨ in911 s = true ∨ s = 12#5 ∨ s = 13#5) → (s == 7#5) = false ∧ (s == 5#5) = false := by
    decide +kernel
  have sim1 : Sim (DR xD1 u1) (DR xD1 c1) := by
    have := dig_hold ok1 c1 hi1 (u1 - c1) (fun j hj => by
      have hs : W1.st (c1 + j) = 8#5 ∨ in911 (W1.st (c1 + j)) = true ∨ W1.st (c1 + j) = 12#5 ∨
          W1.st (c1 + j) = 13#5 := by
        by_cases j0 : j = 0
        · left; rw [j0, Nat.add_zero, a8]
        · by_cases x2 : c1 + j ≤ d1
          · exact Or.inr (Or.inl (a911 _ (by omega) x2))
          · rcases r1 (c1 + j) (by omega) (by omega) with e | e
            · exact Or.inr (Or.inr (Or.inl e))
            · exact Or.inr (Or.inr (Or.inr e))
      rw [hd1.start, df1.ld]; exact n57 _ hs)
    rwa [show c1 + (u1 - c1) = u1 by omega] at this
  have sim2 : Sim (DR xD2 u2) (DR xD2 c2) := by
    have := dig_hold ok2 c2 hi2 (u2 - c2) (fun j hj => by
      have hs : W2.st (c2 + j) = 8#5 ∨ in911 (W2.st (c2 + j)) = true ∨ W2.st (c2 + j) = 12#5 ∨
          W2.st (c2 + j) = 13#5 := by
        by_cases j0 : j = 0
        · left; rw [j0, Nat.add_zero, b8]
        · by_cases x2 : c2 + j ≤ d2
          · exact Or.inr (Or.inl (b911 _ (by omega) x2))
          · rcases r2 (c2 + j) (by omega) (by omega) with e | e
            · exact Or.inr (Or.inr (Or.inl e))
            · exact Or.inr (Or.inr (Or.inr e))
      rw [hd2.start, df2.ld]; exact n57 _ hs)
    rwa [show c2 + (u2 - c2) = u2 by omega] at this
  -- `h` and `cap`
  have hh : G1.h u1 = G2.h u2 := by rw [h_eoff h1 e1 g1, h_eoff h2 e2 g2, hh0, heo]
  have hcap : F1.cap u1 = F2.cap u2 := by rw [cap_eoff h1 e1 df1, cap_eoff h2 e2 df2, hc0, heo]
  -- the state before the entries
  have p1 : W1.st (u1 - 1) = 12#5 ∨ W1.st (u1 - 1) = 13#5 := r1 _ (by omega) (by omega)
  have p2 : W2.st (u2 - 1) = 12#5 ∨ W2.st (u2 - 1) = 13#5 := r2 _ (by omega) (by omega)
  refine ⟨heo, ?_, ?_, ?_, ?_, ?_, hcap⟩
  · -- the key windows
    intro q hq
    have hr1 : ∀ w, v1 + 165 ≤ w → w < u1 →
        W1.st w ≠ 0#5 ∧ W1.st w ≠ 4#5 ∧ W1.st w ≠ 5#5 ∧ W1.st w ≠ 6#5 ∧ W1.st w ≠ 14#5 := by
      intro w a b
      have key : ∀ s : BitVec 5, (s = 7#5 ∨ s = 8#5 ∨ in911 s = true ∨ s = 12#5 ∨ s = 13#5) →
          s ≠ 0#5 ∧ s ≠ 4#5 ∧ s ≠ 5#5 ∧ s ≠ 6#5 ∧ s ≠ 14#5 := by decide +kernel
      apply key
      by_cases x1 : w ≤ c1
      · rcases a78 w a x1 with e | e
        · exact Or.inl e
        · exact Or.inr (Or.inl e)
      · by_cases x2 : w ≤ d1
        · exact Or.inr (Or.inr (Or.inl (a911 w (by omega) x2)))
        · rcases r1 w (by omega) b with e | e
          · exact Or.inr (Or.inr (Or.inr (Or.inl e)))
          · exact Or.inr (Or.inr (Or.inr (Or.inr e)))
    have hr2 : ∀ w, v2 + 165 ≤ w → w < u2 →
        W2.st w ≠ 0#5 ∧ W2.st w ≠ 4#5 ∧ W2.st w ≠ 5#5 ∧ W2.st w ≠ 6#5 ∧ W2.st w ≠ 14#5 := by
      intro w a b
      have key : ∀ s : BitVec 5, (s = 7#5 ∨ s = 8#5 ∨ in911 s = true ∨ s = 12#5 ∨ s = 13#5) →
          s ≠ 0#5 ∧ s ≠ 4#5 ∧ s ≠ 5#5 ∧ s ≠ 6#5 ∧ s ≠ 14#5 := by decide +kernel
      apply key
      by_cases x1 : w ≤ c2
      · rcases b78 w a x1 with e | e
        · exact Or.inl e
        · exact Or.inr (Or.inl e)
      · by_cases x2 : w ≤ d2
        · exact Or.inr (Or.inr (Or.inl (b911 w (by omega) x2)))
        · rcases r2 w (by omega) b with e | e
          · exact Or.inr (Or.inr (Or.inr (Or.inl e)))
          · exact Or.inr (Or.inr (Or.inr (Or.inr e)))
    rw [kw_entry h1 df1 m1 g1 k1 v1 u1 a4 a5 (by omega) hr1 q hq,
      kw_entry h2 df2 m2 g2 k2 v2 u2 b4 b5 (by omega) hr2 q hq]
    have hW := hw _ v1 v2 i1 i2
    have hlt : 32 + q % 20 < 112 := by have := Nat.mod_lt q (show 20 > 0 by omega); omega
    have := congrArg (fun L => L[32 + q % 20]?) hW
    simp only [winL, List.getElem?_map, List.getElem?_range hlt, Option.map_some, Option.some.injEq] at this
    exact this
  · -- the seed windows
    intro q hq
    have w1 := seed_entryL h1 e1 m1 g1 s1 (u1 - 1)
      (by rcases p1 with e | e <;> rw [e] <;> decide) (by rcases p1 with e | e <;> rw [e] <;> decide)
      (by rcases p1 with e | e <;> rw [e] <;> decide) (by rcases p1 with e | e <;> rw [e] <;> decide)
      (by rw [show u1 - 1 + 1 = u1 by omega]; exact l1)
    have w2 := seed_entryL h2 e2 m2 g2 s2 (u2 - 1)
      (by rcases p2 with e | e <;> rw [e] <;> decide) (by rcases p2 with e | e <;> rw [e] <;> decide)
      (by rcases p2 with e | e <;> rw [e] <;> decide) (by rcases p2 with e | e <;> rw [e] <;> decide)
      (by rw [show u2 - 1 + 1 = u2 by omega]; exact l2)
    rw [show u1 - 1 + 1 = u1 by omega] at w1
    rw [show u2 - 1 + 1 = u2 by omega] at w2
    rw [w1 q hq, w2 q hq, heo]
  · -- tree
    rw [treeOf_sim sim1, treeOf_sim sim2, hdr]
  · -- leaf
    rw [leafOf_sim sim1, leafOf_sim sim2, leafOf0, leafOf0, hdr, hh]
  · -- height
    rw [hOf0, hOf0, hh]

end Two

end Sparkle.IP.PQC.Proof.LayEnt

#print axioms Sparkle.IP.PQC.Proof.LayEnt.cap_eoff
#print axioms Sparkle.IP.PQC.Proof.LayEnt.seed_entryL
#print axioms Sparkle.IP.PQC.Proof.LayEnt.att_exit
#print axioms Sparkle.IP.PQC.Proof.LayEnt.kw_entry
#print axioms Sparkle.IP.PQC.Proof.LayEnt.ent_first
