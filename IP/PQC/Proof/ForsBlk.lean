/-
  IP.PQC.Proof.ForsBlk — FORS's phase blocks (`FBlkPre`, ForsFeed) DERIVED, except the `LD_F` windows, from the
  external offers and the digest's idle commands (notes/pqc/shared-sponge.md, section 15.25).

  1. THE PHASE KINDS (`pk_form`): for any sequencer with `SeqOK`, the kinds of the FORS phase entries before `T`
     (`LD_D -> LD_F`: 5, `D_W -> LD_I`: 8) are `Fl (boutS 8 W T)` followed by a pending `LD_F` (the state is in 6, 7
     or 8): each transition out of `D_W` closes an attempt whose kinds are `[5, 8]` (found) or `[5]` (fail). The same
     induction counts the `RD -> LD_D` steps: `|ent W T| = |boutS 8 W T| + [st T in 5..8]`. `pk_compat`: `BPre8`
     gives prefix-compatible kind lists.
  2. AN `LD_I` ENTRY (`ent_last`, `eoff_ld`): an entry `t` (in `D_W`) lies in the attempt of the last `RD -> LD_D` step
     `v` before it, with no `IDLE` in between, so the offer history up to `t` is the one up to `v + 1`, which ends with
     the attempt's sign-OK offer (`eoff_entry`). `nT_eoff`: the latched `nT` is a fold over the offer history (taken
     at every accepted sign command), so at an `LD_I` entry it is the attempt's sign-OK `nT`.
  3. THE DIGEST AT THE EXITS (`exits8_st`): at the `k`-th transitions out of `D_W` below the bounds the two digest
     states are EQUAL (`Bpre8.exits8` and `DigRun.d_run_out`), with the idle digest commands compared only up to the
     bounds (`DCmdPre`).
  4. MAIN (`fblkpre_of`): for two configurations with `SeqOK`, `SeqE`, `DFeed`, `FFeed`, `DigOK` and digest run
     contracts, `EPre` + `DCmdPre` up to the bounds and the `LD_F` windows `FWinPreK` (the window of the `k`-th phase
     entries, when both are `LD_F` entries) give `FBlkPre`. The `LD_I` blocks (the digest's index bits, `tree0`,
     `leaf0` at the exit, the attempt's `nT`) are derived; the kinds are derived (`BPre8` from `DCmdPre`,
     `Bpre8.bpre8_of`). NOT derived here: `FWinPreK` (the 20 key bytes `bM` at `pP + 32` and the 32 seed bytes `sM`
     from `sP` at the `LD_F` entries).
-/
import IP.PQC.Proof.ForsFeed
import IP.PQC.Proof.MemWin

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Sparkle.IP.PQC.Proof.ForsBlk

open Sparkle.Core
open Sparkle.IP.PQC.Proof.SeqGen Sparkle.IP.PQC.Proof.ExtHist Sparkle.IP.PQC.Proof.BoutSplit
open Sparkle.IP.PQC.Proof.TopSeqView (stNext)
open Sparkle.IP.PQC.Proof.KeygenModel Sparkle.IP.PQC.Proof.KeygenSplit
open Sparkle.IP.PQC.Proof.LayerLink (LSt LInV)
open Sparkle.IP.PQC.Proof.ForsModel
open Sparkle.IP.PQC.Proof.DigestModel (DInV DSt RunOK ndone dSt acc_step)
open Sparkle.IP.PQC.Proof.DigestLoc (DCmdPre dcmdpre_mono)
open Sparkle.IP.PQC.Proof.SpArbiter (acc acc_succ)
open Sparkle.IP.PQC.Proof.Bpre8 (DigOK DR st8 st7 st_into8 isOut8 run8 nd_entry exits8 bpre8_of)
open Sparkle.IP.PQC.Proof.DigFeed (FdS DFeed ent isEnt ent_step w_st4 w_st5 w_st6 w_into5 w_into6 w_into7 sgn_off
  sAccL sOut sgS sAccL_append eoff_step)
open Sparkle.IP.PQC.Proof.MemWin (eoff_entry eq_of_last eoff_const eoff_off acc_mem)
open Sparkle.IP.PQC.Proof.CmdHist (SeqD)
open Sparkle.IP.PQC.Proof.ForsFeed

/-! ## 1. The phase kinds -/

def pend (s : BitVec 5) : Bool := (s == 6#5 || s == 7#5) || s == 8#5
def inA (s : BitVec 5) : Bool := s == 5#5 || pend s
def kblk (p : BitVec 5 × BitVec 5) : List (BitVec 5) := if p.2 == 9#5 then [5#5, 8#5] else [5#5]
def Fl (o : List (BitVec 5 × BitVec 5)) : List (BitVec 5) := (o.map kblk).flatten
def pk (W : SeqW) (T : Nat) : List (BitVec 5) := (pent W T).map W.st

def cnt5 (L : List (BitVec 5)) : Nat := (L.filter (· == 5#5)).length

theorem cnt5_append (a b : List (BitVec 5)) : cnt5 (a ++ b) = cnt5 a + cnt5 b := by
  simp [cnt5, List.filter_append]

theorem cnt5_Fl : ∀ o : List (BitVec 5 × BitVec 5), cnt5 (Fl o) = o.length
  | [] => rfl
  | p :: o => by
    show cnt5 (kblk p ++ Fl o) = o.length + 1
    rw [cnt5_append, cnt5_Fl o]
    unfold kblk; split <;> simp [cnt5] <;> omega

theorem Fl_append (a b : List (BitVec 5 × BitVec 5)) : Fl (a ++ b) = Fl a ++ Fl b := by simp [Fl]

syntax "fin_pk" : tactic
set_option hygiene false in
macro_rules
  | `(tactic| fin_pk) => `(tactic| first
      | exact ih2
      | exact ⟨rfl, ih2⟩
      | omega
      | exact ⟨rfl, by omega⟩
      | (constructor <;> simp_all [Fl, kblk])
      | (simp_all [Fl, kblk]; omega))

section G

variable {W : SeqW} {kx : Nat → KInV} {lx : Nat → LInV}

/-- THE KINDS AND THE ATTEMPT COUNT (see the header, item 1). -/
theorem pk_form (hW : SeqOK W kx lx) : ∀ T,
    pk W T = Fl (boutS 8#5 W T) ++ (if pend (W.st T) then [5#5] else []) ∧
    (ent W T).length = (boutS 8#5 W T).length + (if inA (W.st T) then 1 else 0)
  | 0 => by simp [pk, pent, ent, boutS, acc, Fl, pend, inA, hW.st0]
  | T + 1 => by
    obtain ⟨ih1, ih2⟩ := pk_form hW T
    have hp : pk W (T + 1) = pk W T ++ (if isPE W T then [W.st T] else []) := by
      unfold pk; rw [pent_step]; split <;> simp
    rw [hp, ih1, boutS_succ, ent_step, Fl_append, List.length_append, List.length_append]
    by_cases h4 : W.st T = 4#5
    · have hs := w_st4 hW T h4
      have hpe : isPE W T = false := by simp [isPE, h4]
      have ho : isOutS 8#5 W T = false := by simp [isOutS, h4]
      rw [hpe, ho]
      cases hse : W.se T
      · rw [hse] at hs
        have he : isEnt W T = false := by simp [isEnt, hs]
        rw [he]; simp [hs, h4, pend, inA] at ih2 ⊢; fin_pk
      · rw [hse] at hs
        have he : isEnt W T = true := by simp [isEnt, hs, h4]
        rw [he]; simp [hs, h4, pend, inA] at ih2 ⊢; fin_pk
    by_cases h5 : W.st T = 5#5
    · have hs := w_st5 hW T h5
      have ho : isOutS 8#5 W T = false := by simp [isOutS, h5]
      have he : isEnt W T = false := by simp [isEnt, h5]
      rw [ho, he]
      cases hse : W.se T
      · rw [hse] at hs
        have hpe : isPE W T = false := by simp [isPE, hs, h5]
        rw [hpe]; simp [hs, h5, pend, inA] at ih2 ⊢; fin_pk
      · rw [hse] at hs
        have hpe : isPE W T = true := by simp [isPE, hs, h5]
        rw [hpe]; simp [hs, h5, pend, inA] at ih2 ⊢; fin_pk
    by_cases h6 : W.st T = 6#5
    · have hs := w_st6 hW T h6
      have ho : isOutS 8#5 W T = false := by simp [isOutS, h6]
      have he : isEnt W T = false := by simp [isEnt, h6]
      have hpe : isPE W T = false := by simp [isPE, h6]
      rw [ho, he, hpe]
      cases hse : W.se T <;> rw [hse] at hs <;> simp [hs, h6, pend, inA] at ih2 ⊢ <;> fin_pk
    by_cases h7 : W.st T = 7#5
    · have hs := st7 hW T h7
      have ho : isOutS 8#5 W T = false := by simp [isOutS, h7]
      have he : isEnt W T = false := by simp [isEnt, h7]
      have hpe : isPE W T = false := by simp [isPE, h7]
      rw [ho, he, hpe]
      simp [hs, h7, pend, inA] at ih2 ⊢; fin_pk
    by_cases h8 : W.st T = 8#5
    · have hs := w_st8 hW T h8
      have he : isEnt W T = false := by simp [isEnt, h8]
      rw [he]
      cases hdf : W.df T
      · cases hdl : W.dfl T
        · rw [hdf, hdl] at hs
          have hs' : W.st (T + 1) = 8#5 := hs
          have ho : isOutS 8#5 W T = false := by simp [isOutS, hs', h8]
          have hpe : isPE W T = false := by simp [isPE, hs', h8]
          rw [ho, hpe]; simp [hs', h8, pend, inA] at ih2 ⊢; fin_pk
        · rw [hdf, hdl] at hs
          have hs' : W.st (T + 1) = 19#5 := hs
          have ho : isOutS 8#5 W T = true := by simp [isOutS, hs', h8]
          have hpe : isPE W T = false := by simp [isPE, hs', h8]
          rw [ho, hpe]
          simp [hs', h8, pend, inA, Fl, kblk] at ih2 ⊢; fin_pk
      · rw [hdf] at hs
        have hs' : W.st (T + 1) = 9#5 := hs
        have ho : isOutS 8#5 W T = true := by simp [isOutS, hs', h8]
        have hpe : isPE W T = true := by simp [isPE, hs', h8]
        rw [ho, hpe]
        simp [hs', h8, pend, inA, Fl, kblk] at ih2 ⊢; fin_pk
    -- every other state: nothing changes, and states 5..8 are not entered
    have hpe : isPE W T = false := by simp [isPE, h5, h8]
    have ho : isOutS 8#5 W T = false := by simp [isOutS, h8]
    have he : isEnt W T = false := by simp [isEnt, h4]
    rw [hpe, ho, he]
    have n5 : W.st (T + 1) ≠ 5#5 := fun e => by rcases w_into5 hW T e with a | a <;> contradiction
    have n6 : W.st (T + 1) ≠ 6#5 := fun e => by rcases w_into6 hW T e with a | a <;> contradiction
    have n7 : W.st (T + 1) ≠ 7#5 := fun e => h6 (w_into7 hW T e)
    have n8 : W.st (T + 1) ≠ 8#5 := fun e => h7 (st_into8 hW T h8 e)
    simp [pend, inA, h5, h6, h7, h8, n5, n6, n7, n8] at ih2 ⊢; fin_pk

end G

/-- Compatible outcome lists give compatible kind lists. -/
theorem pk_compat_of (o1 o2 : List (BitVec 5 × BitVec 5)) (p1 p2 : Bool) (h : Compat o1 o2) :
    Compat (Fl o1 ++ (if p1 then [5#5] else [])) (Fl o2 ++ (if p2 then [5#5] else [])) := by
  have key : ∀ (a b : List (BitVec 5 × BitVec 5)) (q1 q2 : Bool), a <+: b →
      Compat (Fl a ++ (if q1 then [5#5] else [])) (Fl b ++ (if q2 then [5#5] else [])) := by
    intro a b q1 q2 hab
    obtain ⟨r, rfl⟩ := hab
    cases r with
    | nil =>
      simp only [List.append_nil]
      cases q1 <;> cases q2 <;> simp [Compat]
    | cons p r =>
      have h5 : Fl a ++ [5#5] <+: Fl (a ++ p :: r) := by
        rw [Fl_append]
        refine (List.prefix_append_right_inj (Fl a)).mpr ?_
        show [5#5] <+: kblk p ++ Fl r
        unfold kblk; split <;> simp
      left
      refine List.IsPrefix.trans ?_ (h5.trans (List.prefix_append _ _))
      cases q1 <;> simp
  rcases h with h | h
  · exact key _ _ _ _ h
  · rcases key _ _ p2 p1 h with e | e
    · exact Or.inr e
    · exact Or.inl e

section G

variable {W : SeqW} {kx : Nat → KInV} {lx : Nat → LInV}

/-- The phase entries before an entry `t` (the `k`-th) are the first `k`. -/
theorem pent_take {T k t : Nat} (h : (pent W T)[k]? = some t) :
    isPE W t = true ∧ t < T ∧ pent W t = (pent W T).take k ∧ pent W (t + 1) = pent W t ++ [t] := by
  obtain ⟨hp, htT, hl⟩ := acc_mem (isPE W) T k t h
  have hs : pent W (t + 1) = pent W t ++ [t] := by rw [pent_step, hp]; rfl
  refine ⟨hp, htT, ?_, hs⟩
  have hpre : pent W t <+: pent W T := Sparkle.IP.PQC.Proof.DigFeed.acc_le (isPE W) id (Nat.le_of_lt htT)
  have hl' : (pent W (t + 1)).length = k + 1 := hl
  have hlen : (pent W t).length = k := by rw [hs] at hl'; simp at hl'; omega
  obtain ⟨r, hr⟩ := hpre
  rw [← hr, List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]

end G

/-! ## 2. The attempt of an `LD_I` entry and the latched `nT` -/

section G

variable {W : SeqW} {kx : Nat → KInV} {lx : Nat → LInV} {D : SeqD} {E : Nat → EIn} {sc : Nat → BitVec 6}

theorem inA_back (hW : SeqOK W kx lx) : ∀ t, inA (W.st t) = true →
    ∃ v, v < t ∧ isEnt W v = true ∧ ∀ w, v < w → w ≤ t → inA (W.st w) = true
  | 0, h => by rw [hW.st0] at h; exact absurd h (by decide)
  | t + 1, h => by
    by_cases hc : inA (W.st t) = true
    · obtain ⟨v, a, b, r⟩ := inA_back hW t hc
      exact ⟨v, by omega, b, fun w p q => by
        rcases Nat.lt_or_ge w (t + 1) with l | l
        · exact r w p (by omega)
        · rw [show w = t + 1 by omega]; exact h⟩
    · refine ⟨t, by omega, ?_, fun w p q => by rw [show w = t + 1 by omega]; exact h⟩
      have key : ∀ s : BitVec 5, inA s = true → s = 5#5 ∨ s = 6#5 ∨ s = 7#5 ∨ s = 8#5 := by decide +kernel
      have key' : ∀ s : BitVec 5, inA s = false → s ≠ 5#5 ∧ s ≠ 6#5 ∧ s ≠ 7#5 ∧ s ≠ 8#5 := by decide +kernel
      obtain ⟨n5, n6, n7, n8⟩ := key' _ (by simpa using hc)
      simp only [isEnt, Bool.and_eq_true, beq_iff_eq]
      rcases key _ h with e | e | e | e
      · rcases w_into5 hW t e with a | a
        · exact ⟨a, e⟩
        · exact absurd a n5
      · rcases w_into6 hW t e with a | a <;> contradiction
      · exact absurd (w_into7 hW t e) n6
      · exact absurd (st_into8 hW t n8 e) n7

/-- THE ATTEMPT OF A CYCLE IN 5..8: the last `RD -> LD_D` step `v` before it is the last element of `ent W t`, and no
    `IDLE` lies in between, so the offer history up to `t` is the one up to `v + 1`. -/
theorem ent_last (hW : SeqOK W kx lx) (t : Nat) (h : inA (W.st t) = true) :
    ∃ v, (ent W t)[(ent W t).length - 1]? = some v ∧ 1 ≤ (ent W t).length ∧ eoff W E t = eoff W E (v + 1) := by
  obtain ⟨v, hv, he, hr⟩ := inA_back hW t h
  have hrange : ∀ w, v + 1 ≤ w → w < t → isEnt W w = false := fun w a b => by
    have := hr w (by omega) (by omega)
    simp only [inA, pend, Bool.or_eq_true, beq_iff_eq] at this
    simp only [isEnt, Bool.and_eq_false_iff, beq_eq_false_iff_ne, ne_eq]
    left; rcases this with e | ((e | e) | e) <;> rw [e] <;> decide
  have hent : ent W t = ent W v ++ [v] := by
    have h1 : ent W (v + 1) = ent W v ++ [v] := by rw [ent_step, he]; rfl
    have h2 : ∀ n, v + 1 + n ≤ t → ent W (v + 1 + n) = ent W (v + 1) := by
      intro n
      induction n with
      | zero => intro _; rfl
      | succ n ih =>
        intro hn
        rw [show v + 1 + (n + 1) = v + 1 + n + 1 by omega, ent_step, hrange _ (by omega) (by omega)]
        simp only [Bool.false_eq_true, if_false, List.append_nil]; exact ih (by omega)
    rw [← h1, show t = v + 1 + (t - (v + 1)) by omega]; exact h2 _ (by omega)
  refine ⟨v, by rw [hent]; simp, by rw [hent]; simp, ?_⟩
  rw [show t = v + 1 + (t - (v + 1)) by omega]
  refine eoff_const W E (v + 1) _ (fun w a b => ?_)
  have := hr w (by omega) (by omega)
  simp only [inA, pend, Bool.or_eq_true, beq_iff_eq] at this
  rcases this with e | ((e | e) | e) <;> rw [e] <;> decide

/-- The latched `nT` as a fold over the offers (taken at every accepted sign command). -/
def nTL (n : BitVec 5) (L : List EIn) : BitVec 5 := L.foldl (fun n e => if aSign 1#5 e then e.nT else n) n

theorem nT_eoff (hW : SeqOK W kx lx) (he : SeqE W D E sc) {xf : Nat → FInV} {F : FdS} {G : GS} {xD : Nat → DInV}
    (hg : FFeed W E xf F G xD) : ∀ T, G.nT T = nTL (G.nT 0) (eoff W E T)
  | 0 => rfl
  | T + 1 => by
    rw [hg.nts, eoff_step]
    by_cases h1 : W.st T = 1#5
    · have hs : (W.cSOk T || W.cSNo T) = aSign 1#5 (E T) := by
        rw [he.sok, he.sno, h1]; unfold aSNo aSOk
        cases aSign 1#5 (E T) <;> cases W.kv T <;> cases (E T).ld <;> rfl
      rw [hs, nT_eoff hW he hg T]
      simp only [aIdle, h1, beq_self_eq_true, Bool.true_and]
      cases hp : presented (E T)
      · obtain ⟨a, b, c, -, -⟩ := not_presented hp
        have : aSign 1#5 (E T) = false := by simp [aSign, c]
        simp [this]
      · simp only [if_true, nTL, List.foldl_append, List.foldl_cons, List.foldl_nil]
        have hm : aSign 1#5 (mask (E T)) = aSign 1#5 (E T) := rfl
        rw [hm]
        cases ha : aSign 1#5 (E T)
        · rfl
        · have hsg : (E T).sign = true := by simp only [aSign, Bool.and_eq_true] at ha; exact ha.2
          simp [mask, hsg]
    · rw [sgn_off hW T h1, nT_eoff hW he hg T]; simp [aIdle, h1]

theorem nTL_last (n : BitVec 5) (P : List EIn) (e : EIn) (h : aSign 1#5 e = true) : nTL n (P ++ [e]) = e.nT := by
  simp [nTL, List.foldl_append, h]

/-- The last offer of a history whose accepted sign-OK count grows by one is an accepted sign. -/
theorem last_sign (s : Bool × BitVec 6) (P : List EIn) (e : EIn) (k : Nat) (a : (sAccL s P).length = k)
    (b : (sAccL s (P ++ [e])).length = k + 1) : aSign 1#5 e = true := by
  rw [sAccL_append] at b
  simp only [List.length_append, a] at b
  have : (sAccL (List.foldl sgS s P) [e]).length = 1 := by omega
  revert this
  show (sOut _ e ++ []).length = 1 → _
  unfold sOut aSOk
  cases aSign 1#5 e <;> simp

end G

/-! ## 3. The digest at the exits of `D_W` -/

section Two

variable {W1 W2 : SeqW} {kx1 kx2 : Nat → KInV} {lx1 lx2 : Nat → LInV} {x1 x2 : Nat → DInV}
  {F : BitVec 8 → BitVec 16 → List (BitVec 8 × Bool) → List (BitVec 8)}

/-- THE DIGEST STATES AT THE `k`-TH EXITS OF `D_W` (below the bounds) ARE EQUAL. -/
theorem exits8_st (h1 : SeqOK W1 kx1 lx1) (h2 : SeqOK W2 kx2 lx2) (hd1 : DigOK W1 x1) (hd2 : DigOK W2 x2)
    (ok1 : RunOK x1 F) (ok2 : RunOK x2 F) (B1 B2 : Nat) (hc : DCmdPre x1 x2 B1 B2) (k c1 c2 : Nat)
    (hb1 : c1 < B1) (hb2 : c2 < B2) (o1 : isOutS 8#5 W1 c1 = true) (o2 : isOutS 8#5 W2 c2 = true)
    (n1 : (boutS 8#5 W1 c1).length = k) (n2 : (boutS 8#5 W2 c2).length = k) : DR x1 c1 = DR x2 c2 := by
  obtain ⟨u1, hu1, s1, r1, run1⟩ := run8 h1 hd1 o1
  obtain ⟨u2, hu2, s2, r2, run2⟩ := run8 h2 hd2 o2
  have e1 := nd_entry h1 hd1 ok1 o1 hu1 s1 r1
  have e2 := nd_entry h2 hd2 ok2 o2 hu2 s2 r2
  have hn : ndone x1 u1 = ndone x2 u2 := by
    cases k with
    | zero => rw [e1.1 n1, e2.1 n2]
    | succ j =>
      obtain ⟨y1, p1, q1, m1, -, f1⟩ := e1.2 j n1
      obtain ⟨y2, p2, q2, m2, -, f2⟩ := e2.2 j n2
      rw [f1, f2]; exact (exits8 h1 h2 hd1 hd2 ok1 ok2 B1 B2 hc j y1 y2 (by omega) (by omega) q1 q2 m1 m2).2
  exact (Sparkle.IP.PQC.Proof.DigRun.d_run_out ok1 ok2 (dcmdpre_mono x1 x2 B1 B2 c1 c2 (by omega) (by omega) hc)
    run1 run2 (Nat.le_refl _) (Nat.le_refl _) hn).1

end Two

/-! ## 4. `FBlkPre` from the offers, the digest commands and the `LD_F` windows -/

/-- THE `LD_F` WINDOWS AGREE: the `k`-th phase entries before the bounds, when both are `LD_F` entries, have equal
    windows (the 20 bytes of `bM` from `pP + 32` and the 32 bytes of `sM` from `sP` at the entry). -/
def FWinPreK (W1 : SeqW) (F1 : FdS) (G1 : GS) (W2 : SeqW) (F2 : FdS) (G2 : GS) (B1 B2 : Nat) : Prop :=
  ∀ (k t1 t2 : Nat), (pent W1 B1)[k]? = some t1 → (pent W2 B2)[k]? = some t2 → W1.st t1 = 5#5 → W2.st t2 = 5#5 →
    fwinL F1 G1 (t1 + 1) = fwinL F2 G2 (t2 + 1)

section Two

variable {W1 W2 : SeqW} {kx1 kx2 : Nat → KInV} {lx1 lx2 : Nat → LInV} {D1 D2 : SeqD} {E1 E2 : Nat → EIn}
  {sc1 sc2 : Nat → BitVec 6} {xf1 xf2 : Nat → FInV} {F1 F2 : FdS} {G1 G2 : GS} {xD1 xD2 : Nat → DInV}
  {F : BitVec 8 → BitVec 16 → List (BitVec 8 × Bool) → List (BitVec 8)}

/-- MAIN: `FBlkPre` from `EPre`, `DCmdPre` and the `LD_F` windows (see the header, item 4). -/
theorem fblkpre_of (h1 : SeqOK W1 kx1 lx1) (h2 : SeqOK W2 kx2 lx2) (e1 : SeqE W1 D1 E1 sc1)
    (e2 : SeqE W2 D2 E2 sc2) (df1 : DFeed W1 E1 xD1 F1) (df2 : DFeed W2 E2 xD2 F2) (g1 : FFeed W1 E1 xf1 F1 G1 xD1)
    (g2 : FFeed W2 E2 xf2 F2 G2 xD2) (hd1 : DigOK W1 xD1) (hd2 : DigOK W2 xD2) (ok1 : RunOK xD1 F)
    (ok2 : RunOK xD2 F) (B1 B2 : Nat) (hep : EPre W1 E1 W2 E2 B1 B2) (hc : DCmdPre xD1 xD2 B1 B2)
    (hw : FWinPreK W1 F1 G1 W2 F2 G2 B1 B2) : FBlkPre W1 F1 G1 xD1 W2 F2 G2 xD2 B1 B2 := by
  intro k t1 t2 ht1 ht2
  obtain ⟨p1, tB1, tk1, -⟩ := pent_take ht1
  obtain ⟨p2, tB2, tk2, -⟩ := pent_take ht2
  -- the kinds
  have hb8 := bpre8_of h1 h2 hd1 hd2 ok1 ok2 B1 B2 hc
  have hK : Compat (pk W1 B1) (pk W2 B2) := by
    rw [(pk_form h1 B1).1, (pk_form h2 B2).1]
    exact pk_compat_of _ _ _ _ (hb8 B1 B2 (Nat.le_refl _) (Nat.le_refl _))
  have g1k : (pk W1 B1)[k]? = some (W1.st t1) := by simp [pk, List.getElem?_map, ht1]
  have g2k : (pk W2 B2)[k]? = some (W2.st t2) := by simp [pk, List.getElem?_map, ht2]
  have hst : W1.st t1 = W2.st t2 := Sparkle.IP.PQC.Proof.DigFeed.idx_of_compat hK g1k g2k
  have hpre : pk W1 t1 = pk W2 t2 := by
    have a1 : pk W1 t1 = (pk W1 B1).take k := by simp [pk, tk1, List.map_take]
    have a2 : pk W2 t2 = (pk W2 B2).take k := by simp [pk, tk2, List.map_take]
    rw [a1, a2]
    have l1 : k < (pk W1 B1).length := by
      rcases Nat.lt_or_ge k (pk W1 B1).length with h | h
      · exact h
      · rw [List.getElem?_eq_none h] at g1k; exact absurd g1k (by simp)
    have l2 : k < (pk W2 B2).length := by
      rcases Nat.lt_or_ge k (pk W2 B2).length with h | h
      · exact h
      · rw [List.getElem?_eq_none h] at g2k; exact absurd g2k (by simp)
    rcases hK with ⟨r, hr⟩ | ⟨r, hr⟩
    · rw [← hr, List.take_append_of_le_length (by omega)]
    · rw [← hr, List.take_append_of_le_length (by omega)]
  have hpe1 := p1
  simp only [isPE, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at p1 p2
  rcases p1 with ⟨a5, a6⟩ | ⟨a8, a9⟩
  · -- `LD_F` entries
    have b5 : W2.st t2 = 5#5 := by rw [← hst, a5]
    unfold fblk
    rw [if_pos a5, if_pos b5, hw k t1 t2 ht1 ht2 a5 b5]
  · -- `LD_I` entries
    have b8 : W2.st t2 = 8#5 := by rw [← hst, a8]
    have b9 : W2.st (t2 + 1) = 9#5 := by
      rcases p2 with ⟨c5, -⟩ | ⟨-, c9⟩
      · rw [c5] at b8; exact absurd b8 (by decide)
      · exact c9
    have n5 : W1.st t1 ≠ 5#5 := by rw [a8]; decide
    have m5 : W2.st t2 ≠ 5#5 := by rw [b8]; decide
    -- the exit index
    have f1 := pk_form h1 t1
    have f2 := pk_form h2 t2
    have pe1 : pend (W1.st t1) = true := by rw [a8]; decide
    have pe2 : pend (W2.st t2) = true := by rw [b8]; decide
    have ia1 : inA (W1.st t1) = true := by rw [a8]; decide
    have ia2 : inA (W2.st t2) = true := by rw [b8]; decide
    rw [pe1, if_pos rfl] at f1
    rw [pe2, if_pos rfl] at f2
    rw [ia1, if_pos rfl] at f1
    rw [ia2, if_pos rfl] at f2
    have hFl : Fl (boutS 8#5 W1 t1) = Fl (boutS 8#5 W2 t2) := by
      have := f1.1.symm.trans (hpre.trans f2.1)
      exact List.append_inj_left' this rfl
    have hlen : (boutS 8#5 W1 t1).length = (boutS 8#5 W2 t2).length := by
      rw [← cnt5_Fl, ← cnt5_Fl, hFl]
    have o1 : isOutS 8#5 W1 t1 = true := by simp [isOutS, a8, a9]
    have o2 : isOutS 8#5 W2 t2 = true := by simp [isOutS, b8, b9]
    have hDR := exits8_st h1 h2 hd1 hd2 ok1 ok2 B1 B2 hc _ t1 t2 tB1 tB2 o1 o2 rfl hlen.symm
    -- the attempt's `nT`
    obtain ⟨v1, hv1, hl1, ho1⟩ := ent_last (E := E1) h1 t1 ia1
    obtain ⟨v2, hv2, hl2, ho2⟩ := ent_last (E := E2) h2 t2 ia2
    have hj : (ent W1 t1).length - 1 = (ent W2 t2).length - 1 := by rw [f1.2, f2.2, hlen]
    have hv1' : (ent W1 t1)[(ent W1 t1).length - 1]? = some v1 := hv1
    have hv2' : (ent W2 t2)[(ent W1 t1).length - 1]? = some v2 := by rw [hj]; exact hv2
    obtain ⟨-, -, vB1, P1, c1, hP1, ha1, hb1⟩ := eoff_entry h1 e1 df1 t1 _ v1 hv1'
    obtain ⟨-, -, vB2, P2, c2, hP2, ha2, hb2⟩ := eoff_entry h2 e2 df2 t2 _ v2 hv2'
    have hL := eq_of_last (false, 0#6) _ _ P1 P2 c1 c2 _ (hep (v1 + 1) (v2 + 1) (by omega) (by omega)) hP1 hP2
      ha1 hb1 ha2 hb2
    have hs1 : aSign 1#5 c1 = true := last_sign _ P1 c1 _ ha1 (by rw [← hP1]; exact hb1)
    have hs2 : aSign 1#5 c2 = true := last_sign _ P2 c2 _ ha2 (by rw [← hP2]; exact hb2)
    have hc12 : c1 = c2 := by
      have := hP1.symm.trans (hL.trans hP2)
      exact (List.append_inj' this rfl).2 |> List.singleton_inj.mp
    have hnT : G1.nT t1 = G2.nT t2 := by
      rw [nT_eoff h1 e1 g1, nT_eoff h2 e2 g2, ho1, ho2, hP1, hP2, nTL_last _ _ _ hs1, nTL_last _ _ _ hs2, hc12]
    unfold fblk iblk
    rw [if_neg n5, if_neg m5, hDR, hnT]

end Two

end Sparkle.IP.PQC.Proof.ForsBlk

#print axioms Sparkle.IP.PQC.Proof.ForsBlk.pk_form
#print axioms Sparkle.IP.PQC.Proof.ForsBlk.pk_compat_of
#print axioms Sparkle.IP.PQC.Proof.ForsBlk.ent_last
#print axioms Sparkle.IP.PQC.Proof.ForsBlk.nT_eoff
#print axioms Sparkle.IP.PQC.Proof.ForsBlk.exits8_st
#print axioms Sparkle.IP.PQC.Proof.ForsBlk.fblkpre_of
