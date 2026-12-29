/-
  IP.PQC.Proof.CopyClosed — THE CLOSED MODEL'S FORS COPY `CP_F`: a copy address register driving FORS's `rdAddr` (no
  longer 0), the registered read, and the copied byte sequence, by construction (notes/pqc/shared-sponge.md,
  section 15.27, item 2).

  THE MODEL (`ccR sp ext g`): ForsClosed's closed model `cgR` with three more registers, the generated top's lines:
  * `aR` (copy address): 0 when the state changes, `+ 1` in `CP_F` / `CP_L` after `kph = 3`, else held (the top's `aR`,
    `cp_step`; `kph` is FeedClosed's register, the top's `kphR`);
  * `lenR` (copy length): `fLenV nT` when the sequencer sees FORS's `done` in `F_W`, else held (the top's `lenR` in
    `F_W`, `lenR_step`; the `L_W` length is not modelled here);
  * `dsig` (FORS's sig read latch): FORS's signature memory at `aR` of the cycle before.
  The sequencer's copy end in `CP_F` is the generated `cpEnd` (`kph = 3 && aR + 1 == lenR`, `cpEndC`), fed back as
  `cp` while in `CP_F` (`setCp`; outside `CP_F` the external `cp` is passed unchanged, so `CP_L`'s copy end stays a
  free input). So the closed component IS `cgR sp (extC sp ext g) g` (`cc_c`) and every ForsClosed / SeedLive /
  ForsExit theorem applies with `ext := extC sp ext g` (the offers are unchanged, `dE_extC`).
  THE FORS UNIT OF THE MODEL is FORS's register function with `rdAddr = aR` (`xfC`): its state is the closed model's
  FORS state with the sig latch `dsig` (`fCC`), and `fCC_run`: `R (xfC ..) t = fCC .. t` (the latch is the only part of
  FORS's state that reads `rdAddr`, `fP_rd`, kernel `rfl`). The copy writes `wEnC` = `kph = 3` in `CP_F` / `CP_L` (the
  top's `wEn` in a copy state) with data FORS's `rdData` (`fRd`: `okR ? Dsig : 0`, the generated output) in `CP_F`.

  PROVED (closed model, any sponge definition with `SpongeOK`, any `ext`, `g`):
  * `cpC_addr`: in a copy stretch, `m` cycles in, `kph = m % 4`, `aR = m / 4`;
  * `cpC_stretch`: entered with `lenR = L >= 1`, `CP_F` lasts exactly `4 L` cycles and is left to `LD_L`;
  * `cpC_use`: at a write cycle `u` (`kph = 3`) the address was presented at `u - 1` in `CP_F` (`rdAddr = aR(u)`), and
    the byte is FORS's signature memory AT `u - 1` at that address (the registered read) gated by `okR` AT `u`;
  * `cpC_wlist`, `cpfC_seq`: after the sequencer sees FORS's `done` in `F_W` at `d` (`nT <> 0`), the bytes written over
    the `CP_F` stretch are FORS's signature memory AT `d` at addresses `0 .. L - 1` gated by `okR` AT `d`
    (`L = fLenV nT`), the closed analogue of the top's `cpf_seq`.
-/
import IP.PQC.Proof.ForsExit
import IP.PQC.Proof.CopyProfile

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Sparkle.IP.PQC.Proof.CopyClosed

open Sparkle.Core Sparkle.Core.Domain
open Sparkle.IP.PQC.Proof
open Sparkle.IP.PQC.Proof.SeqGen Sparkle.IP.PQC.Proof.DedModel Sparkle.IP.PQC.Proof.ExtHist
open Sparkle.IP.PQC.Proof.ExtChain (MIn dE)
open Sparkle.IP.PQC.Proof.FeedClosed
open Sparkle.IP.PQC.Proof.ForsStep Sparkle.IP.PQC.Proof.ForsModel
open Sparkle.IP.PQC.Proof.ForsSplit (fP R fr_doneR fr_okR fr_stR fReq FRunOK run_invF nrm)
open Sparkle.IP.PQC.Proof.ForsFeed
open Sparkle.IP.PQC.Proof.ForsClosed
open Sparkle.IP.PQC.Proof.TopHistView (fLenV)
open Sparkle.IP.PQC.Proof.CopyLen (fLenV_zero)
open Sparkle.IP.PQC.Proof.TopCopy (bv_ofNat_succ2 bv_ofNat_succ12)
open Sparkle.IP.PQC.Proof.TopSeqInv (nx11 nx12 nx13)
open Sparkle.IP.PQC.Proof.SpArbiter (acc acc_succ)
open Sparkle.IP.PQC.Proof.ForsResult (f_idle_run f_sig_latch)
open Sparkle.IP.PQC.Proof.Stutter (run)

variable {σ : Type}

/-! ## 1. The register lines and the model -/

/-- The model with the copy registers. -/
structure CC (σ : Type) where
  c : CG σ
  aR : BitVec 12
  lenR : BitVec 12
  dsig : BitVec 8

/-- The generated `cpEnd` (in a copy state). -/
def cpEndC (s : CC σ) : Bool := (s.c.q.kph == 3#2) && (s.aR + 1#12 == s.lenR)

/-- The external input with the copy end of `CP_F` fed back. -/
def setCp (e : DIn) (s : CC σ) : DIn := { e with cp := if s.c.q.m.st == 13#5 then cpEndC s else e.cp }

/-- ONE CYCLE: the closed model with FORS (`cgStep`) on the input with the copy end fed back, and the copy registers. -/
def ccStep (sp : Sponge σ) (s : CC σ) (e : DIn) (g : MIn) : CC σ :=
  let n := cgStep sp s.c (setCp e s) g
  let st := s.c.q.m.st
  ⟨n,
   (if !(n.q.m.st == st) then 0#12 else if ((st == 13#5 || st == 17#5) && s.c.q.kph == 3#2) then s.aR + 1#12
    else s.aR),
   (if (st == 11#5 && fr_doneR s.c.f) then fLenV s.c.nT else s.lenR),
   s.c.f.Msig s.aR⟩

def cc0 (sp : Sponge σ) : CC σ := ⟨cg0 sp, 0#12, 0#12, 0#8⟩

/-- THE CLOSED RUN WITH THE COPY REGISTERS. -/
def ccR (sp : Sponge σ) (ext : Nat → DIn) (g : Nat → MIn) : Nat → CC σ
  | 0 => cc0 sp
  | t + 1 => ccStep sp (ccR sp ext g t) (ext t) (g t)

/-- The input stream of ForsClosed's model: `ext` with `CP_F`'s copy end fed back. -/
def extC (sp : Sponge σ) (ext : Nat → DIn) (g : Nat → MIn) (t : Nat) : DIn := setCp (ext t) (ccR sp ext g t)

/-- The sequencer of the model. -/
abbrev WC (sp : Sponge σ) (ext : Nat → DIn) (g : Nat → MIn) : SeqW := WD sp (extF sp (extG sp (extC sp ext g) g) g)

/-- FORS's input stream in the model: ForsClosed's with `rdAddr = aR`. -/
def xfC (sp : Sponge σ) (ext : Nat → DIn) (g : Nat → MIn) (t : Nat) : FInV :=
  { xfG sp (extC sp ext g) g t with rdAddr := (ccR sp ext g t).aR }

/-- FORS's state in the model: the closed model's FORS registers and memories with the sig latch `dsig`. -/
def fCC (sp : Sponge σ) (ext : Nat → DIn) (g : Nat → MIn) (t : Nat) : FSt :=
  { (ccR sp ext g t).c.f with Dsig := (ccR sp ext g t).dsig }

/-- FORS's `rdData` from its state (the generated output, `ForsResult.f_outs`). -/
def fRd (s : FSt) : BitVec 8 := if fr_okR s then s.Dsig else 0#8

/-- The copy's write enable (the top's `wEn` in a copy state) and data (FORS's `rdData` in `CP_F`). -/
def wEnC (sp : Sponge σ) (ext : Nat → DIn) (g : Nat → MIn) (t : Nat) : Bool :=
  (((ccR sp ext g t).c.q.m.st == 13#5) || ((ccR sp ext g t).c.q.m.st == 17#5)) && ((ccR sp ext g t).c.q.kph == 3#2)
def wDataC (sp : Sponge σ) (ext : Nat → DIn) (g : Nat → MIn) (t : Nat) : BitVec 8 :=
  if (ccR sp ext g t).c.q.m.st == 13#5 then fRd (fCC sp ext g t) else 0#8

/-! ## 2. The components -/

section Facts
variable (sp : Sponge σ) (ext : Nat → DIn) (g : Nat → MIn)

/-- THE CLOSED COMPONENT IS FORSCLOSED'S RUN on `ext` with `CP_F`'s copy end fed back. -/
theorem cc_c : ∀ t, (ccR sp ext g t).c = cgR sp (extC sp ext g) g t
  | 0 => rfl
  | t + 1 => by
    show cgStep sp (ccR sp ext g t).c (setCp (ext t) (ccR sp ext g t)) (g t) =
      cgStep sp (cgR sp (extC sp ext g) g t) _ _
    rw [cc_c t]; rfl

/-- The external offers are unchanged. -/
theorem dE_extC : dE (extC sp ext g) g = dE ext g := rfl

/-- The sequencer's state, `fd`, `cp`. -/
theorem stC (t : Nat) : (WC sp ext g).st t = (ccR sp ext g t).c.q.m.st := by
  rw [stG, cc_c]

theorem fdC (t : Nat) : (WC sp ext g).fd t = fr_doneR (ccR sp ext g t).c.f := by
  show fr_doneR (cgR sp (extC sp ext g) g t).f = _; rw [cc_c]

theorem cpC (t : Nat) (h : (ccR sp ext g t).c.q.m.st = 13#5) : (WC sp ext g).cp t = cpEndC (ccR sp ext g t) := by
  show (extC sp ext g t).cp = _
  simp [extC, setCp, h]

/-- The register lines along the run. -/
theorem kphC (t : Nat) : (ccR sp ext g (t + 1)).c.q.kph =
    (if !((ccR sp ext g (t + 1)).c.q.m.st == (ccR sp ext g t).c.q.m.st) then 0#2 else
      if ((((ccR sp ext g t).c.q.m.st == 4#5) || (ccR sp ext g t).c.q.m.st == 13#5) ||
        (ccR sp ext g t).c.q.m.st == 17#5) then (ccR sp ext g t).c.q.kph + 1#2 else (ccR sp ext g t).c.q.kph) := by
  show kphN (ccR sp ext g t).c.q (ccR sp ext g (t + 1)).c.q.m.st = _
  rfl

theorem aRC (t : Nat) : (ccR sp ext g (t + 1)).aR =
    (if !((ccR sp ext g (t + 1)).c.q.m.st == (ccR sp ext g t).c.q.m.st) then 0#12 else
      if ((((ccR sp ext g t).c.q.m.st == 13#5) || (ccR sp ext g t).c.q.m.st == 17#5) &&
        (ccR sp ext g t).c.q.kph == 3#2) then (ccR sp ext g t).aR + 1#12 else (ccR sp ext g t).aR) := rfl

theorem lenC (t : Nat) : (ccR sp ext g (t + 1)).lenR =
    (if ((ccR sp ext g t).c.q.m.st == 11#5 && fr_doneR (ccR sp ext g t).c.f) then fLenV (ccR sp ext g t).c.nT
     else (ccR sp ext g t).lenR) := rfl

theorem dsigC (t : Nat) : (ccR sp ext g (t + 1)).dsig = (ccR sp ext g t).c.f.Msig (ccR sp ext g t).aR := rfl

/-- The sig latch is the only part of FORS's state that reads `rdAddr` (kernel `rfl`). -/
theorem fP_rd (s : FSt) (x : FInV) (d : BitVec 8) (a : BitVec 12) :
    fP { s with Dsig := d } { x with rdAddr := a } = { fP s x with Dsig := s.Msig a } := rfl

/-- THE MODEL'S FORS IS FORS's REGISTER FUNCTION WITH `rdAddr = aR`. -/
theorem fCC_run : ∀ t, R (xfC sp ext g) t = fCC sp ext g t
  | 0 => rfl
  | t + 1 => by
    show fP (R (xfC sp ext g) t) (xfC sp ext g t) = fCC sp ext g (t + 1)
    rw [fCC_run t]
    unfold fCC xfC
    rw [fP_rd]
    have hx : xfG sp (extC sp ext g) g t = fInG sp (ccR sp ext g t).c := by unfold xfG; rw [cc_c]
    rw [hx]; rfl

/-- Its memories and registers are ForsClosed's FORS's (on `extC`); only the sig latch differs. -/
theorem fCC_G (t : Nat) :
    (fCC sp ext g t).Msig = (R (xfG sp (extC sp ext g) g) t).Msig ∧
    fr_okR (fCC sp ext g t) = fr_okR (R (xfG sp (extC sp ext g) g) t) ∧
    fr_stR (fCC sp ext g t) = fr_stR (R (xfG sp (extC sp ext g) g) t) := by
  rw [fR_G, ← cc_c]; exact ⟨rfl, rfl, rfl⟩

end Facts

/-! ## 3. The copy addresses (sequences) -/

/-- THE ADDRESS OF EACH COPIED BYTE for any counters with the copy lines: in a copy stretch entered at `e + 1`,
    `m` cycles in, `kph = m % 4` and `aR = m / 4`. -/
theorem cp_addr_g (st : Nat → BitVec 5) (kph : Nat → BitVec 2) (aR : Nat → BitVec 12)
    (hstep : ∀ t, (st t = 13#5 ∨ st t = 17#5) → st (t + 1) = st t →
      kph (t + 1) = kph t + 1#2 ∧ aR (t + 1) = (if kph t = 3#2 then aR t + 1#12 else aR t))
    (hent : ∀ t, st (t + 1) ≠ st t → kph (t + 1) = 0#2 ∧ aR (t + 1) = 0#12)
    (e : Nat) (c : BitVec 5) (hc : c = 13#5 ∨ c = 17#5) (he : st (e + 1) = c) (hpre : st e ≠ c) :
    ∀ m, (∀ i, i ≤ m → st (e + 1 + i) = c) →
      kph (e + 1 + m) = BitVec.ofNat 2 (m % 4) ∧ aR (e + 1 + m) = BitVec.ofNat 12 (m / 4) := by
  intro m
  induction m with
  | zero =>
    intro _
    obtain ⟨a, b⟩ := hent e (by rw [he]; exact Ne.symm hpre)
    exact ⟨a, b⟩
  | succ m ih =>
    intro hs
    obtain ⟨k1, a1⟩ := ih (fun i hi => hs i (by omega))
    have h0 := hs m (by omega)
    have h1 := hs (m + 1) (Nat.le_refl _)
    have hc' : st (e + 1 + m) = 13#5 ∨ st (e + 1 + m) = 17#5 := by rw [h0]; exact hc
    obtain ⟨s1, s2⟩ := hstep (e + 1 + m) hc' (by rw [show e + 1 + m + 1 = e + 1 + (m + 1) by omega, h1, h0])
    rw [show e + 1 + (m + 1) = e + 1 + m + 1 by omega, s1, s2, k1, a1]
    refine ⟨bv_ofNat_succ2 m, ?_⟩
    by_cases h3 : m % 4 = 3
    · have : BitVec.ofNat 2 (m % 4) = 3#2 := by rw [h3]
      simp only [this, ite_true]; rw [bv_ofNat_succ12 m h3]
    · have : BitVec.ofNat 2 (m % 4) ≠ 3#2 := by
        intro c'; have := congrArg BitVec.toNat c'; simp at this; omega
      simp only [this, ite_false]
      congr 1; omega

section Copy
variable (sp : Sponge σ) (ext : Nat → DIn) (g : Nat → MIn)

/-- The state of the model along the run. -/
abbrev stc (t : Nat) : BitVec 5 := (ccR sp ext g t).c.q.m.st

theorem cc_step (t : Nat) : ((stc sp ext g t = 13#5 ∨ stc sp ext g t = 17#5) → stc sp ext g (t + 1) = stc sp ext g t →
      (ccR sp ext g (t + 1)).c.q.kph = (ccR sp ext g t).c.q.kph + 1#2 ∧
      (ccR sp ext g (t + 1)).aR = (if (ccR sp ext g t).c.q.kph = 3#2 then (ccR sp ext g t).aR + 1#12
        else (ccR sp ext g t).aR)) := by
  intro hc hk
  rw [kphC, aRC]
  simp only [stc] at hc hk
  rw [hk]
  rcases hc with h | h <;> rw [h] <;> by_cases h3 : (ccR sp ext g t).c.q.kph = 3#2 <;> simp [h3]

theorem cc_ent (t : Nat) (h : stc sp ext g (t + 1) ≠ stc sp ext g t) :
    (ccR sp ext g (t + 1)).c.q.kph = 0#2 ∧ (ccR sp ext g (t + 1)).aR = 0#12 := by
  simp only [stc] at h
  rw [kphC, aRC]
  have : ((ccR sp ext g (t + 1)).c.q.m.st == (ccR sp ext g t).c.q.m.st) = false := by simpa using h
  simp [this]

/-- THE ADDRESS OF EACH COPIED BYTE in the model. -/
theorem cpC_addr (e : Nat) (c : BitVec 5) (hc : c = 13#5 ∨ c = 17#5) (he : stc sp ext g (e + 1) = c)
    (hpre : stc sp ext g e ≠ c) :
    ∀ m, (∀ i, i ≤ m → stc sp ext g (e + 1 + i) = c) →
      (ccR sp ext g (e + 1 + m)).c.q.kph = BitVec.ofNat 2 (m % 4) ∧
      (ccR sp ext g (e + 1 + m)).aR = BitVec.ofNat 12 (m / 4) :=
  cp_addr_g (stc sp ext g) (fun t => (ccR sp ext g t).c.q.kph) (fun t => (ccR sp ext g t).aR)
    (cc_step sp ext g) (cc_ent sp ext g) e c hc he hpre

/-- The sequencer's step out of `CP_F` (13): to `LD_L` (14) at the copy end, else stay. -/
theorem st13 (t : Nat) (h : stc sp ext g t = 13#5) :
    stc sp ext g (t + 1) = (if cpEndC (ccR sp ext g t) then 14#5 else 13#5) := by
  have hW := ded_seqOK sp (extF sp (extG sp (extC sp ext g) g) g)
  have h' : (WC sp ext g).st t = 13#5 := by rw [stC]; exact h
  have e := g_st_step hW t (by rw [h']; decide) (by rw [h']; decide)
  rw [h', nx13, cpC sp ext g t h] at e
  simp only [stc]; rw [← stC, e]

theorem bv_beq_ofNat12 (a : Nat) (v : BitVec 12) (ha : a < 4096) : (BitVec.ofNat 12 a == v) = decide (a = v.toNat) := by
  by_cases h : a = v.toNat
  · subst h; simp
  · have : BitVec.ofNat 12 a ≠ v := fun c => h (by rw [← c]; simp; omega)
    simp [this, h]

/-- THE `CP_F` STRETCH OF THE MODEL HAS LENGTH `4 L`: entered at `e + 1` with `lenR = L >= 1`, the model stays in
    `CP_F` over offsets `0 .. 4 L - 1` and is in `LD_L` at offset `4 L`; the write at offset `4 j + 3` (`kph = 3`) has
    address `j`, presented also at offset `4 j + 2`. -/
theorem cpC_stretch (e : Nat) (he : stc sp ext g (e + 1) = 13#5) (hpre : stc sp ext g e ≠ 13#5) (L : Nat)
    (hLv : ((ccR sp ext g (e + 1)).lenR).toNat = L) (hL1 : 1 ≤ L) :
    (∀ m, m < 4 * L → stc sp ext g (e + 1 + m) = 13#5) ∧ stc sp ext g (e + 1 + 4 * L) = 14#5 ∧
    (∀ j, j < L → (ccR sp ext g (e + 1 + (4 * j + 3))).c.q.kph = 3#2 ∧
      (ccR sp ext g (e + 1 + (4 * j + 2))).aR = BitVec.ofNat 12 j ∧
      (ccR sp ext g (e + 1 + (4 * j + 3))).aR = BitVec.ofNat 12 j) := by
  have hLt : L < 4096 := hLv ▸ ((ccR sp ext g (e + 1)).lenR).isLt
  -- lenR held while not in F_W
  have hlen : ∀ m, (∀ i, i ≤ m → stc sp ext g (e + 1 + i) = 13#5) →
      (ccR sp ext g (e + 1 + m)).lenR = (ccR sp ext g (e + 1)).lenR := by
    intro m
    induction m with
    | zero => intro _; rfl
    | succ m ih =>
      intro hs
      rw [show e + 1 + (m + 1) = (e + 1 + m) + 1 by omega, lenC, ← ih (fun i hi => hs i (by omega))]
      have h0 := hs m (by omega)
      simp only [stc] at h0
      rw [h0]; simp
  have hcp : ∀ m, m < 4 * L → (∀ i, i ≤ m → stc sp ext g (e + 1 + i) = 13#5) →
      cpEndC (ccR sp ext g (e + 1 + m)) = decide (m % 4 = 3 ∧ m / 4 + 1 = L) := by
    intro m hm hs
    obtain ⟨k, a⟩ := cpC_addr sp ext g e 13#5 (Or.inl rfl) he hpre m hs
    unfold cpEndC
    rw [k, a, hlen m hs, Sparkle.IP.PQC.Proof.CopyLen.bv_succ12, bv_beq_ofNat12 _ _ (by omega), hLv]
    have h4 : m % 4 < 4 := Nat.mod_lt _ (by decide)
    by_cases h3 : m % 4 = 3
    · simp [h3]
    · have : BitVec.ofNat 2 (m % 4) ≠ 3#2 := fun e' => by
        have := congrArg BitVec.toNat e'; simp at this; omega
      simp [this, h3]
  have hstay : ∀ m, m < 4 * L → ∀ i, i ≤ m → stc sp ext g (e + 1 + i) = 13#5 := by
    intro m
    induction m with
    | zero => intro _ i hi; rw [show i = 0 by omega]; exact he
    | succ m ih =>
      intro hm i hi
      by_cases hi' : i ≤ m
      · exact ih (by omega) i hi'
      rw [show i = m + 1 by omega]
      have hs := ih (by omega)
      have hcf : cpEndC (ccR sp ext g (e + 1 + m)) = false := by
        rw [hcp m (by omega) hs]; simp <;> omega
      rw [show e + 1 + (m + 1) = (e + 1 + m) + 1 by omega, st13 sp ext g _ (hs m (Nat.le_refl _)), hcf]; rfl
  have hsL := hstay (4 * L - 1) (by omega)
  have hend : cpEndC (ccR sp ext g (e + 1 + (4 * L - 1))) = true := by
    rw [hcp _ (by omega) hsL]; simp <;> omega
  refine ⟨fun m hm => hstay m hm m (Nat.le_refl _), ?_, fun j hj => ?_⟩
  · rw [show e + 1 + 4 * L = (e + 1 + (4 * L - 1)) + 1 by omega, st13 sp ext g _ (hsL _ (Nat.le_refl _)), hend]; rfl
  · obtain ⟨k, a⟩ := cpC_addr sp ext g e 13#5 (Or.inl rfl) he hpre (4 * j + 3) (hstay (4 * j + 3) (by omega))
    obtain ⟨-, a2⟩ := cpC_addr sp ext g e 13#5 (Or.inl rfl) he hpre (4 * j + 2) (hstay (4 * j + 2) (by omega))
    refine ⟨by rw [k, show (4 * j + 3) % 4 = 3 by omega], by rw [a2, show (4 * j + 2) / 4 = j by omega],
      by rw [a, show (4 * j + 3) / 4 = j by omega]⟩

/-- REQUEST vs USE in the model: at a `CP_F` write cycle `u` (`kph = 3`), the address was presented at `u - 1` in
    `CP_F` with the same `aR` (FORS's `rdAddr` there), and the byte written at `u` is FORS's signature memory AT `u - 1`
    at that address (the registered read, `f_sig_latch`), gated by `okR` AT `u`. -/
theorem cpC_use (u : Nat) (h13 : stc sp ext g u = 13#5) (hk : (ccR sp ext g u).c.q.kph = 3#2) :
    wEnC sp ext g u = true ∧ wDataC sp ext g u = fRd (R (xfC sp ext g) u) ∧
    ∃ v, u = v + 1 ∧ stc sp ext g v = 13#5 ∧ (xfC sp ext g v).rdAddr = (ccR sp ext g u).aR ∧
      wDataC sp ext g u = (if fr_okR (R (xfC sp ext g) u) then (R (xfC sp ext g) v).Msig (ccR sp ext g u).aR
        else 0#8) := by
  have hw : wEnC sp ext g u = true := by
    unfold wEnC; simp only [stc] at h13; rw [h13, hk]; rfl
  have hd : wDataC sp ext g u = fRd (R (xfC sp ext g) u) := by
    unfold wDataC; simp only [stc] at h13; rw [h13, fCC_run]; rfl
  refine ⟨hw, hd, ?_⟩
  match u, h13, hk, hd with
  | 0, h13, _, _ => simp [stc, ccR, cc0, cg0, cf0, dS0] at h13
  | v + 1, h13, hk, hd =>
    have hs : stc sp ext g (v + 1) = stc sp ext g v := by
      apply Classical.byContradiction; intro c
      rw [(cc_ent sp ext g v c).1] at hk; exact absurd hk (by decide)
    have hc' : stc sp ext g v = 13#5 ∨ stc sp ext g v = 17#5 := Or.inl (by rw [← hs]; exact h13)
    obtain ⟨e1, e2⟩ := cc_step sp ext g v hc' hs
    rw [e1] at hk
    have h2 := Sparkle.IP.PQC.Proof.TopCopy.bv2_pred _ hk
    have ha : (ccR sp ext g (v + 1)).aR = (ccR sp ext g v).aR := by rw [e2, h2]; simp
    refine ⟨v, rfl, by rw [← hs]; exact h13, by rw [ha]; rfl, ?_⟩
    rw [hd]
    unfold fRd
    rw [f_sig_latch]
    show (if fr_okR (R (xfC sp ext g) (v + 1)) then (R (xfC sp ext g) v).Msig (ccR sp ext g v).aR else 0#8) = _
    rw [ha]

/-- THE BYTES WRITTEN OVER THE MODEL'S `CP_F` STRETCH are the bytes at offsets `4 j + 3`, `j < L`. -/
theorem cpC_wlist (e : Nat) (he : stc sp ext g (e + 1) = 13#5) (hpre : stc sp ext g e ≠ 13#5) (L : Nat)
    (hLv : ((ccR sp ext g (e + 1)).lenR).toNat = L) (hL1 : 1 ≤ L) :
    acc (wEnC sp ext g) (wDataC sp ext g) (e + 1) (4 * L) =
      (List.range L).map (fun j => wDataC sp ext g (e + 1 + (4 * j + 3))) := by
  obtain ⟨hstay, -, -⟩ := cpC_stretch sp ext g e he hpre L hLv hL1
  have hw : ∀ m, m < 4 * L → wEnC sp ext g (e + 1 + m) = decide (m % 4 = 3) := by
    intro m hm
    have hs := hstay m hm
    obtain ⟨k, -⟩ := cpC_addr sp ext g e 13#5 (Or.inl rfl) he hpre m (fun i hi => hstay i (by omega))
    unfold wEnC
    simp only [stc] at hs
    rw [hs, k]
    have h4 : m % 4 < 4 := Nat.mod_lt _ (by decide)
    by_cases h3 : m % 4 = 3
    · simp [h3]
    · have : BitVec.ofNat 2 (m % 4) ≠ 3#2 := fun e' => by
        have := congrArg BitVec.toNat e'; simp at this; omega
      simp [this, h3]
  have key : ∀ j, j ≤ L →
      acc (wEnC sp ext g) (wDataC sp ext g) (e + 1) (4 * j) =
        (List.range j).map (fun j => wDataC sp ext g (e + 1 + (4 * j + 3))) := by
    intro j
    induction j with
    | zero => intro _; rfl
    | succ j ih =>
      intro hj
      rw [show 4 * (j + 1) = 4 * j + 1 + 1 + 1 + 1 by omega, acc_succ, acc_succ, acc_succ, acc_succ, ih (by omega),
        hw (4 * j) (by omega), hw (4 * j + 1) (by omega), hw (4 * j + 2) (by omega), hw (4 * j + 3) (by omega),
        List.range_succ, List.map_append]
      simp [show (4 * j) % 4 = 0 by omega, show (4 * j + 1) % 4 = 1 by omega, show (4 * j + 2) % 4 = 2 by omega,
        show (4 * j + 3) % 4 = 3 by omega]
  exact key _ (Nat.le_refl _)

/-- After an `F_W` exit (`st = 11` with FORS's `done`) the model is in `CP_R` / `CP_F` until it reaches `LD_L`. -/
theorem fors_copy_g {W : SeqW} {kx : Nat → KeygenModel.KInV} {lx : Nat → LayerLink.LInV} (hW : SeqOK W kx lx)
    (d : Nat) (h11 : W.st d = 11#5) (hfd : W.fd d = true) :
    ∀ k, (∀ j, j ≤ k → W.st (d + 1 + j) ≠ 14#5) → ∀ j, j ≤ k → (W.st (d + 1 + j) = 12#5 ∨ W.st (d + 1 + j) = 13#5) := by
  have s1 : W.st (d + 1) = 12#5 := by
    rw [g_st_step hW d (by rw [h11]; decide) (by rw [h11]; decide), h11, hfd]; exact nx11 _ _ _ _ _ _ _ _ _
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
    · rw [g_st_step hW _ (by rw [hp]; decide) (by rw [hp]; decide), hp, nx12]
      cases W.se (d + 1 + k) <;> simp
    · have e := g_st_step hW _ (by rw [hp]; decide) (by rw [hp]; decide)
      rw [hp, nx13] at e
      rw [e]
      cases hc : W.cp (d + 1 + k)
      · simp
      · rw [e, hc] at hn14; exact absurd rfl hn14

/-- THE WHOLE SEQUENCE COPIED FROM FORS IN THE MODEL: after the model's sequencer sees FORS's `done` in `F_W` at `d`
    with `nT <> 0`, the `CP_F` stretch entered at `e + 1` (`d <= e`, no `LD_L` over `d + 1 .. e`) lasts `4 L` cycles,
    `L = fLenV nT` (taken at `d`), is left to `LD_L`, and the bytes written over it are FORS's signature memory AT `d`
    at addresses `0 .. L - 1`, gated by `okR` AT `d` (FORS idle and given no command from `d` on). -/
theorem cpfC_seq (dom : DomainConfig) (F : BitVec 8 → BitVec 16 → List (BitVec 8 × Bool) → List (BitVec 8))
    (hsp : SpongeOK dom sp F)
    (d : Nat) (h11 : stc sp ext g d = 11#5) (hfd : (WC sp ext g).fd d = true) (hn : (ccR sp ext g d).c.nT ≠ 0#5)
    (e : Nat) (hde : d ≤ e) (hmid : ∀ j, d < j → j ≤ e → stc sp ext g j ≠ 14#5)
    (he : stc sp ext g (e + 1) = 13#5) (hpre : stc sp ext g e ≠ 13#5) :
    let L := (fLenV (ccR sp ext g d).c.nT).toNat
    1 ≤ L ∧ (∀ m, m < 4 * L → stc sp ext g (e + 1 + m) = 13#5) ∧ stc sp ext g (e + 1 + 4 * L) = 14#5 ∧
    acc (wEnC sp ext g) (wDataC sp ext g) (e + 1) (4 * L) =
      (List.range L).map (fun j => if fr_okR (R (xfG sp (extC sp ext g) g) d) then
        (R (xfG sp (extC sp ext g) g) d).Msig ((BitVec.ofNat 12 j).extractLsb' 0 12) else 0#8) := by
  intro L
  have hW := ded_seqOK sp (extF sp (extG sp (extC sp ext g) g) g)
  have hL0 : 1 ≤ L := by
    have : fLenV (ccR sp ext g d).c.nT ≠ 0#12 := fun c => hn ((fLenV_zero _).mp c)
    apply Classical.byContradiction; intro c
    exact this (BitVec.eq_of_toNat_eq (by simp; omega))
  have hW11 : (WC sp ext g).st d = 11#5 := by rw [stC]; exact h11
  -- lenR at the entry: set at d, held over CP_R
  have hfdf : fr_doneR (ccR sp ext g d).c.f = true := by rw [← fdC]; exact hfd
  have hlen : ∀ i, i ≤ e - d → (ccR sp ext g (d + 1 + i)).lenR = fLenV (ccR sp ext g d).c.nT := by
    intro i
    induction i with
    | zero => intro _; rw [show d + 1 + 0 = d + 1 by omega, lenC]; simp only [stc] at h11; rw [h11, hfdf]; rfl
    | succ i ih =>
      intro hi
      rw [show d + 1 + (i + 1) = (d + 1 + i) + 1 by omega, lenC, ← ih (by omega)]
      have hc := fors_copy_g hW d hW11 hfd i (fun j hj => by rw [stC]; exact hmid _ (by omega) (by omega)) i
        (Nat.le_refl _)
      rw [stC] at hc
      rcases hc with h | h <;> rw [h] <;> simp
  have hLv : ((ccR sp ext g (e + 1)).lenR).toNat = L := by
    rw [show e + 1 = d + 1 + (e - d) by omega, hlen (e - d) (Nat.le_refl _)]
  obtain ⟨hstay, hlast, haddr⟩ := cpC_stretch sp ext g e he hpre L hLv hL0
  have hw := cpC_wlist sp ext g e he hpre L hLv hL0
  refine ⟨hL0, hstay, hlast, ?_⟩
  rw [hw]
  -- FORS held from d: idle, no command
  have ok := ded_fRunOK_G sp (extC sp ext g) g dom F hsp
  have hq : ∀ t, fReq (R (xfG sp (extC sp ext g) g) t) = false → (xfG sp (extC sp ext g) g t).dn = false :=
    fun t h => (ok.quiet t h).2
  have hfo := ded_fOK_G sp (extC sp ext g) g
  have hff := ded_ffeed_G sp (extC sp ext g) g
  have hd0 : fr_stR (R (xfG sp (extC sp ext g) g) d) = 0#6 := by
    apply (run_invF _ hq d).dn
    rw [← hfo.fd]; exact hfd
  have hstD : ∀ v, d ≤ v → v < e + 1 + 4 * L →
      (WC sp ext g).st v = 11#5 ∨ (WC sp ext g).st v = 12#5 ∨ (WC sp ext g).st v = 13#5 := by
    intro v h1 h2
    by_cases hv : v = d
    · left; rw [hv]; exact hW11
    · by_cases hv2 : v ≤ e
      · right
        obtain ⟨j, rfl⟩ : ∃ j, v = d + 1 + j := ⟨v - d - 1, by omega⟩
        exact fors_copy_g hW d hW11 hfd j (fun j' hj' => by rw [stC]; exact hmid _ (by omega) (by omega)) j
          (Nat.le_refl _)
      · right; right
        rw [stC, show v = e + 1 + (v - (e + 1)) by omega]; exact hstay _ (by omega)
  have hheld : ∀ m, d + m ≤ e + 1 + 4 * L →
      nrm (R (xfG sp (extC sp ext g) g) (d + m)) = nrm (R (xfG sp (extC sp ext g) g) d) := by
    intro m hm
    exact f_idle_run _ hq d hd0 m (fun j hj => by
      have hs := hstD (d + j) (by omega) (by omega)
      refine ⟨?_, ?_, ?_⟩
      · rw [hfo.start]; rcases hs with h | h | h <;> rw [h] <;> decide
      · rw [hff.ld]; rcases hs with h | h | h <;> rw [h] <;> decide
      · rw [hff.li]; rcases hs with h | h | h <;> rw [h] <;> decide)
  apply List.map_congr_left
  intro j hj
  have hj' : j < L := List.mem_range.mp hj
  obtain ⟨hk3, -, ha3⟩ := haddr j hj'
  obtain ⟨-, -, v, hv, hs13, -, hdat⟩ := cpC_use sp ext g (e + 1 + (4 * j + 3)) (hstay _ (by omega)) hk3
  rw [hdat, ha3]
  have hvv : v = e + 1 + (4 * j + 2) := by omega
  subst hvv
  have m1 := hheld (e + 1 + (4 * j + 3) - d) (by omega)
  have m0 := hheld (e + 1 + (4 * j + 2) - d) (by omega)
  rw [show d + (e + 1 + (4 * j + 3) - d) = e + 1 + (4 * j + 3) by omega] at m1
  rw [show d + (e + 1 + (4 * j + 2) - d) = e + 1 + (4 * j + 2) by omega] at m0
  have ok1 : fr_okR (R (xfC sp ext g) (e + 1 + (4 * j + 3))) = fr_okR (R (xfG sp (extC sp ext g) g) d) := by
    rw [fCC_run, (fCC_G sp ext g _).2.1]; exact (Sparkle.IP.PQC.Proof.ForsFin.nrm_parts m1).2.2.1
  have ms : (R (xfC sp ext g) (e + 1 + (4 * j + 2))).Msig = (R (xfG sp (extC sp ext g) g) d).Msig := by
    rw [fCC_run, (fCC_G sp ext g _).1]; exact (Sparkle.IP.PQC.Proof.ForsFin.nrm_parts m0).2.2.2.2
  rw [ok1, ms, show (BitVec.ofNat 12 j).extractLsb' 0 12 = BitVec.ofNat 12 j by
    apply BitVec.eq_of_toNat_eq; simp]

end Copy

end Sparkle.IP.PQC.Proof.CopyClosed

#print axioms Sparkle.IP.PQC.Proof.CopyClosed.cc_c
#print axioms Sparkle.IP.PQC.Proof.CopyClosed.fCC_run
#print axioms Sparkle.IP.PQC.Proof.CopyClosed.fCC_G
#print axioms Sparkle.IP.PQC.Proof.CopyClosed.cp_addr_g
#print axioms Sparkle.IP.PQC.Proof.CopyClosed.cpC_addr
#print axioms Sparkle.IP.PQC.Proof.CopyClosed.cpC_stretch
#print axioms Sparkle.IP.PQC.Proof.CopyClosed.cpC_use
#print axioms Sparkle.IP.PQC.Proof.CopyClosed.cpC_wlist
#print axioms Sparkle.IP.PQC.Proof.CopyClosed.fors_copy_g
#print axioms Sparkle.IP.PQC.Proof.CopyClosed.cpfC_seq
