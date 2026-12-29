/-
  IP.PQC.Proof.MemWin — the WINDOW of a digest load phase (the 112 bytes `winL F u` compared by `WinPre`) DERIVED, at
  the `LD_D` entry, from the history up to the entry only: the message bytes from the external offers since the last
  sweep, the key / PRF bytes from keygen's kept memory at the last keygen completion before the sign start
  (notes/pqc/shared-sponge.md, section 15.22). Stated for ANY sequencer `W` with the signer's wiring (`SeqOK`, `SeqE`),
  the feeder condition `DFeed` and the MEMORY-WIRING condition `MFeed` below; `TopMemFeed.top_mfeed`: the generated
  top satisfies `MFeed`.

  1. `MFeed W E kx F M` (`M`: the `RD` byte phase counter `kph`, the keygen read register `kd`, the sweep counter
     `sw`): the reset values of the pointers `pP`, `tP`, `mP` (0); `pP` / `tP` step by `inc20` or hold; the `RD`
     phase: entered with `seg = c = kph = 0`, `kph` counts mod 4, the byte counters step at `kph = 3` (segment ends
     19 / 19 / 31, `lvR`), the segment-2 end at `kph = 3` is the step end; at `kph = 3` the byte `kd` is written into
     `bM` at `pP + 32` / `tP + 64` / `fP` (segment 0 / 1 / 2) and that pointer advances; keygen's read address in
     `RD` is level 12 / 14 / 13 by segment, index 0, byte `c[4:0]` (`lvlR`); `kd (t + 1)` is keygen's read data at
     `t`; the message memory: at `IDLE` an offered message byte (`mLd`, simultaneous with any command) is written at
     `mP` and `mP` advances mod 40; at `SWP` the byte at `sw[6:0]` is cleared; elsewhere `mM` holds and `mP` advances
     only in `LD_D` segment 3; `sw` restarts at 0 on entering `SWP`, counts there, and the sweep end is `sw = 8191`.
  2. POINTERS (`ptr_lt`): `pP`, `tP` < 20 and `mP` < 40 always; `inc20` / `inc40` iterated are `+ i` mod 20 / 40.
  3. THE SWEEP (`sweep_end`): at the step `SWP -> IDLE` every byte of `mM` is 0.
  4. THE MESSAGE WINDOW (`mq`, `MP`): an abstract machine `mStep` over the external offer history `eoff` (the idle
     machine `sgS`, the window `w` of the 40 last message bytes, a pending-sweep flag set by an offer that leaves
     `IDLE` for `SWP`, `ERR` or a sign) gives, at every cycle outside `SWP` and `LD_D`, the 40 bytes of `mM` from
     `mP` on: `w` (or 0 at an `IDLE` after a sweep). `LD_D` rotates `mP` 40 times and returns it (`inc40^40 = id`).
  5. THE `RD` PHASE (`rd_run`): from its entry it lasts 288 cycles (72 bytes, 4 cycles each), counters / pointers in
     closed form, `bM` at the `LD_D` entry is the chain of the 72 writes (`bC`), written at 72 distinct addresses.
     The last write is at the `RD -> LD_D` step itself (into `bM` at the entry, the ONE-CYCLE GAP: the read at the
     entry is registered, from the contents before that write, at the next address).
  6. THE KEY BYTES (`g_rd_word`): the byte written at `kph = 3` of `RD` byte `j` is keygen's read data two cycles after
     the address was presented at `kph = 0`, which is the kept word of keygen's state at `d`, the last keygen
     completion before the sign start (`GKey`, `g_sign_key`).
  7. MAIN (`win_entry`): at an `LD_D` entry `t0 + 1`, `winL F (t0 + 1) = winSpec (KR kx d) (mwin (eoff W E (t0 + 1)))`
     with `GKey W kx (t0 + 1) s0 d`. `winpre_of`: two configurations with equal external offers (`EPre`) and keys
     equal up to `nrm` at the load phases with the same index (`KeyEq`) satisfy `WinPre`; `dcmdpre_mem`: `DCmdPre`
     from `EPre` and `KeyEq`.
-/
import IP.PQC.Proof.DigFeed

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Sparkle.IP.PQC.Proof.MemWin

open Sparkle.Core
open Sparkle.IP.PQC.Proof.SeqGen Sparkle.IP.PQC.Proof.ExtHist
open Sparkle.IP.PQC.Proof.TopSeqView (stNext)
open Sparkle.IP.PQC.Proof.TopSeqInv (inSign kv kWord kWord_nrm keptRdAt_nrm inSign_ne)
open Sparkle.IP.PQC.Proof.KeygenModel Sparkle.IP.PQC.Proof.KeygenSplit
open Sparkle.IP.PQC.Proof.KeygenResult (kNoCmd idle_ctl rdAddr_in rdAddr_nrm)
open Sparkle.IP.PQC.Proof.LayerLink (LSt LInV)
open Sparkle.IP.PQC.Proof.DigestModel (DInV)
open Sparkle.IP.PQC.Proof.DigestLoc (DCmdPre)
open Sparkle.IP.PQC.Proof.SpArbiter (acc acc_succ)
open Sparkle.IP.PQC.Proof.DigestModel (acc_step)
open Sparkle.IP.PQC.Proof.Bpre8 (DigOK)
open Sparkle.IP.PQC.Proof.DigFeed

/-! ## 1. The memory-wiring condition -/

/-- The other memory-side signals of one configuration: the `RD` byte phase, keygen's read register, the sweep
    counter. -/
structure MS where
  kph : Nat → BitVec 2
  kd : Nat → BitVec 8
  sw : Nat → BitVec 13

/-- The last byte index of each `RD` segment (the generated `segLastV` in state 4). -/
def lvR (s : BitVec 3) : BitVec 8 := if s == 0#3 then 19#8 else if s == 1#3 then 19#8 else if s == 2#3 then 31#8 else 0#8
/-- Keygen's read level in `RD` by segment. -/
def lvlR (s : BitVec 3) : BitVec 5 := if s == 0#3 then 12#5 else if s == 1#3 then 14#5 else 13#5
/-- The `bMem` write address in `RD` by segment. -/
def addrRD (s : BitVec 3) (f p q : BitVec 5) : BitVec 7 :=
  if s == 0#3 then (0#2 ++ p) + 32#7 else if s == 1#3 then (0#2 ++ q) + 64#7 else 0#2 ++ f

/-- THE MEMORY-WIRING CONDITION (see the header, item 1). -/
structure MFeed (W : SeqW) (E : Nat → EIn) (kx : Nat → KInV) (F : FdS) (M : MS) : Prop where
  p0 : F.pP 0 = 0#5
  t0 : F.tP 0 = 0#5
  m0 : F.mP 0 = 0#6
  ps : ∀ t, F.pP (t + 1) = F.pP t ∨ F.pP (t + 1) = inc20 (F.pP t)
  ts : ∀ t, F.tP (t + 1) = F.tP t ∨ F.tP (t + 1) = inc20 (F.tP t)
  rden : ∀ t, W.st t ≠ 4#5 → W.st (t + 1) = 4#5 → F.seg (t + 1) = 0#3 ∧ F.c (t + 1) = 0#8 ∧ M.kph (t + 1) = 0#2
  rdse : ∀ t, W.st t = 4#5 → W.se t = (((M.kph t == 3#2) && (F.c t == lvR (F.seg t))) && (F.seg t == 2#3))
  rdst : ∀ t, W.st t = 4#5 → W.st (t + 1) = 4#5 →
    M.kph (t + 1) = M.kph t + 1#2 ∧
    F.c (t + 1) = (if M.kph t == 3#2 then (if F.c t == lvR (F.seg t) then 0#8 else F.c t + 1#8) else F.c t) ∧
    F.seg (t + 1) = (if M.kph t == 3#2 then (if F.c t == lvR (F.seg t) then F.seg t + 1#3 else F.seg t) else F.seg t)
  rdw : ∀ t, W.st t = 4#5 →
    F.pP (t + 1) = (if (M.kph t == 3#2 && F.seg t == 0#3) then inc20 (F.pP t) else F.pP t) ∧
    F.tP (t + 1) = (if (M.kph t == 3#2 && F.seg t == 1#3) then inc20 (F.tP t) else F.tP t) ∧
    F.fP (t + 1) = (if (M.kph t == 3#2 && F.seg t == 2#3) then F.fP t + 1#5 else F.fP t) ∧
    F.bM (t + 1) = (if M.kph t == 3#2 then wr (F.bM t) (addrRD (F.seg t) (F.fP t) (F.pP t) (F.tP t)) (M.kd t)
      else F.bM t)
  rda : ∀ t, W.st t = 4#5 → (kx t).rdLevel = lvlR (F.seg t) ∧ (kx t).rdIdx = 0#10 ∧
    (kx t).rdByte = (F.c t).extractLsb' 0 5
  kdl : ∀ t, M.kd (t + 1) = kl_memByte2 (KR kx t)
  mid : ∀ t, W.st t = 1#5 → F.mP (t + 1) = (if (E t).mLd then inc40 (F.mP t) else F.mP t) ∧
    F.mM (t + 1) = (if (E t).mLd then wr (F.mM t) (0#1 ++ F.mP t) (E t).mB else F.mM t)
  msw : ∀ t, W.st t = 0#5 → F.mP (t + 1) = F.mP t ∧ F.mM (t + 1) = wr (F.mM t) ((M.sw t).extractLsb' 0 7) 0#8
  moth : ∀ t, W.st t ≠ 0#5 → W.st t ≠ 1#5 → F.mM (t + 1) = F.mM t ∧
    F.mP (t + 1) = (if (W.st t == 5#5 && F.seg t == 3#3) then inc40 (F.mP t) else F.mP t)
  sw0 : M.sw 0 = 0#13
  swe : ∀ t, W.sw t = (M.sw t == 8191#13)
  sws : ∀ t, W.st (t + 1) = 0#5 → M.sw (t + 1) = (if W.st t = 0#5 then M.sw t + 1#13 else 0#13)

/-! ## 2. Pointers -/

theorem inc20_toNat : ∀ q : BitVec 5, q.toNat < 20 → (inc20 q).toNat = (q.toNat + 1) % 20 := by decide +kernel
theorem inc40_toNat : ∀ m : BitVec 6, m.toNat < 40 → (inc40 m).toNat = (m.toNat + 1) % 40 := by decide +kernel

theorem itn20_toNat (p : BitVec 5) (hp : p.toNat < 20) : ∀ i, (itn inc20 i p).toNat = (p.toNat + i) % 20
  | 0 => by simp [itn]; omega
  | i + 1 => by
    show (inc20 (itn inc20 i p)).toNat = _
    have ih := itn20_toNat p hp i
    rw [inc20_toNat _ (by omega), ih]; omega

theorem itn40_toNat (m : BitVec 6) (hm : m.toNat < 40) : ∀ i, (itn inc40 i m).toNat = (m.toNat + i) % 40
  | 0 => by simp [itn]; omega
  | i + 1 => by
    show (inc40 (itn inc40 i m)).toNat = _
    have ih := itn40_toNat m hm i
    rw [inc40_toNat _ (by omega), ih]; omega

theorem itn20_20 (p : BitVec 5) (hp : p.toNat < 20) : itn inc20 20 p = p := by
  apply BitVec.eq_of_toNat_eq; rw [itn20_toNat p hp]; omega
theorem itn40_40 (m : BitVec 6) (hm : m.toNat < 40) : itn inc40 40 m = m := by
  apply BitVec.eq_of_toNat_eq; rw [itn40_toNat m hm]; omega

theorem itn_succ {α : Type} (f : α → α) (n : Nat) (a : α) : f (itn f n a) = itn f (n + 1) a := rfl

theorem itn_shift {α : Type} (f : α → α) (a : α) : ∀ j, itn f j (f a) = itn f (j + 1) a
  | 0 => rfl
  | j + 1 => by show f (itn f j (f a)) = f (itn f (j + 1) a); rw [itn_shift f a j]

theorem ext7 : ∀ a : BitVec 7, (BitVec.ofNat 13 a.toNat).extractLsb' 0 7 = a := by decide +kernel

section G

variable {W : SeqW} {kx : Nat → KInV} {lx : Nat → LInV} {E : Nat → EIn} {x : Nat → DInV} {F : FdS} {M : MS}

/-- THE POINTERS STAY IN RANGE. -/
theorem ptr_lt (hW : SeqOK W kx lx) (hm : MFeed W E kx F M) :
    ∀ t, (F.pP t).toNat < 20 ∧ (F.tP t).toNat < 20 ∧ (F.mP t).toNat < 40
  | 0 => by rw [hm.p0, hm.t0, hm.m0]; decide
  | t + 1 => by
    obtain ⟨a, b, c⟩ := ptr_lt hW hm t
    refine ⟨?_, ?_, ?_⟩
    · rcases hm.ps t with e | e <;> rw [e]
      · exact a
      · rw [inc20_toNat _ a]; omega
    · rcases hm.ts t with e | e <;> rw [e]
      · exact b
      · rw [inc20_toNat _ b]; omega
    · have hi : ∀ m : BitVec 6, m.toNat < 40 → (inc40 m).toNat < 40 := fun m h => by rw [inc40_toNat _ h]; omega
      by_cases h0 : W.st t = 0#5
      · rw [(hm.msw t h0).1]; exact c
      by_cases h1 : W.st t = 1#5
      · rw [(hm.mid t h1).1]; split
        · exact hi _ c
        · exact c
      · rw [(hm.moth t h0 h1).2]; split
        · exact hi _ c
        · exact c

/-! ## 3. The sweep -/

theorem stNext0 (sw kd se df dfl fd cp ld lf l2 : Bool) :
    stNext 0#5 sw false false false false false kd se df dfl fd cp ld lf l2 false = (if sw then 1#5 else 0#5) := by
  cases sw <;> rfl

theorem w_st0 (hW : SeqOK W kx lx) (t : Nat) (h : W.st t = 0#5) : W.st (t + 1) = (if W.sw t then 1#5 else 0#5) := by
  rw [g_st_step hW t (by rw [h]; decide) (by rw [h]; decide), h, stNext0]

/-- The sweep invariant: in `SWP`, every address below the sweep counter holds 0. -/
theorem sweep_inv (hW : SeqOK W kx lx) (hm : MFeed W E kx F M) :
    ∀ t, W.st t = 0#5 → ∀ a : BitVec 7, a.toNat < (M.sw t).toNat → F.mM t a = 0#8
  | 0 => fun _ a ha => by rw [hm.sw0] at ha; simp at ha
  | t + 1 => fun h a ha => by
    rw [hm.sws t h] at ha
    by_cases h0 : W.st t = 0#5
    · simp only [h0, ↓reduceIte] at ha
      have hsw : W.sw t = false := by
        cases c : W.sw t
        · rfl
        · rw [w_st0 hW t h0, c] at h; exact absurd h (by decide)
      have hne : M.sw t ≠ 8191#13 := by
        intro e; rw [hm.swe, e] at hsw; exact absurd hsw (by decide)
      have hlt : (M.sw t).toNat < 8191 := by
        have := (M.sw t).isLt
        have h2 : (M.sw t).toNat ≠ 8191 := fun e => hne (BitVec.eq_of_toNat_eq (by simpa using e))
        omega
      have e1 : (M.sw t + 1#13).toNat = (M.sw t).toNat + 1 := by
        rw [BitVec.toNat_add]; simp; omega
      rw [e1] at ha
      rw [(hm.msw t h0).2]
      unfold wr
      split
      · rfl
      · rename_i hb
        by_cases hl : a.toNat < (M.sw t).toNat
        · exact sweep_inv hW hm t h0 a hl
        · exfalso; apply hb
          have ea : a.toNat = (M.sw t).toNat := by omega
          simp only [beq_iff_eq]
          have es : M.sw t = BitVec.ofNat 13 a.toNat := BitVec.eq_of_toNat_eq (by simp; have := a.isLt; omega)
          rw [es]; exact (ext7 a).symm
    · simp only [h0, ↓reduceIte] at ha; simp at ha

/-- AT THE STEP `SWP -> IDLE` THE MESSAGE MEMORY IS CLEAR. -/
theorem sweep_end (hW : SeqOK W kx lx) (hm : MFeed W E kx F M) (t : Nat) (h0 : W.st t = 0#5)
    (h1 : W.st (t + 1) = 1#5) (a : BitVec 7) : F.mM (t + 1) a = 0#8 := by
  have hsw : W.sw t = true := by
    cases c : W.sw t
    · rw [w_st0 hW t h0, c] at h1; exact absurd h1 (by decide)
    · rfl
  rw [hm.swe] at hsw
  have e : M.sw t = 8191#13 := by simpa using hsw
  rw [(hm.msw t h0).2]
  unfold wr
  split
  · rfl
  · exact sweep_inv hW hm t h0 a (by rw [e]; have := a.isLt; simp; omega)

end G

/-! ## 4. The message window from the external offers -/

/-- The cleared window and one message byte shifted in. -/
def zw : Nat → BitVec 8 := fun _ => 0#8
def push (w : Nat → BitVec 8) (b : BitVec 8) : Nat → BitVec 8 := fun j => if j = 39 then b else w (j + 1)

/-- The message machine's state: the idle machine (`sgS`), the window of the 40 last message bytes, and whether a
    sweep is pending (the last offer left `IDLE` for `SWP`, `ERR` or a sign, all of which return through `SWP`). -/
structure MSt where
  nu : Bool × BitVec 6
  w : Nat → BitVec 8
  pd : Bool

/-- The state an `IDLE` step with the offer `e` goes to. -/
def tgtOf (nu : Bool × BitVec 6) (e : EIn) : BitVec 5 :=
  idleTgt (aClr 1#5 e) (aKg 1#5 nu.2 e) (aSOk 1#5 nu.1 e) (aSNo 1#5 nu.1 e) (aKNo 1#5 nu.2 e)

/-- One offer: a pending sweep clears the window, an offered message byte is shifted in (whatever command comes with
    it), and the sweep becomes pending unless the target is `IDLE` or `KG_S`. -/
def mStep (s : MSt) (e : EIn) : MSt :=
  ⟨sgS s.nu e, if e.mLd then push (if s.pd then zw else s.w) e.mB else (if s.pd then zw else s.w),
   !(tgtOf s.nu e == 1#5 || tgtOf s.nu e == 2#5)⟩

def mS0 : MSt := ⟨(false, 0#6), zw, true⟩
def mfold (L : List EIn) : MSt := L.foldl mStep mS0
/-- THE MESSAGE WINDOW of an offer history. -/
def mwin (L : List EIn) : Nat → BitVec 8 := (mfold L).w

theorem foldl_nu : ∀ (L : List EIn) (s : MSt), (L.foldl mStep s).nu = L.foldl sgS s.nu
  | [], s => rfl
  | e :: L, s => foldl_nu L (mStep s e)

theorem tgt_mask (nu : Bool × BitVec 6) (e : EIn) : tgtOf nu (mask e) = tgtOf nu e := rfl

theorem idleTgt_cases (c k so sn kn : Bool) :
    idleTgt c k so sn kn = 0#5 ∨ idleTgt c k so sn kn = 2#5 ∨ idleTgt c k so sn kn = 4#5 ∨
    idleTgt c k so sn kn = 19#5 ∨ idleTgt c k so sn kn = 1#5 := by
  cases c <;> cases k <;> cases so <;> cases sn <;> cases kn <;> decide

/-- `IDLE` (1) is entered only from `SWP`, `KG_W` or `IDLE`. -/
theorem into1 (s : BitVec 5) (a b c d e f g h i j k l m n o p : Bool)
    (hx : stNext s a b c d e f g h i j k l m n o p = 1#5) : s = 0#5 ∨ s = 3#5 ∨ s = 1#5 := by
  unfold stNext at hx
  iterate 27 (rcases Sparkle.IP.PQC.Proof.Bpre8.ite_split hx with ⟨hc, hx⟩ | ⟨-, hx⟩ <;>
    try (first | exact absurd hx (by decide) | (left; simp at hc; exact hc.1) |
      (right; left; simp at hc; exact hc.1)))
  exact Or.inr (Or.inr hx)

theorem stNext2 (sw kd se df dfl fd cp ld lf l2 : Bool) :
    stNext 2#5 sw false false false false false kd se df dfl fd cp ld lf l2 false = 3#5 := rfl

theorem app1_ne (m : BitVec 6) (hm : m.toNat < 40) (j : Nat) (hj : j < 39) :
    (0#1 ++ itn inc40 (j + 1) m) ≠ (0#1 ++ m) := by
  intro e
  have e2 := congrArg BitVec.toNat e
  have a1 : ∀ v : BitVec 6, (0#1 ++ v).toNat = v.toNat := by decide +kernel
  rw [a1, a1, itn40_toNat m hm] at e2
  omega

/-- The 40 bytes of `mM` from `mP` on are `w`. -/
def mwOk (F : FdS) (t : Nat) (w : Nat → BitVec 8) : Prop :=
  ∀ j, j < 40 → F.mM t (0#1 ++ itn inc40 j (F.mP t)) = w j

/-- The message invariant at a cycle outside `LD_D`. -/
def MP (W : SeqW) (E : Nat → EIn) (F : FdS) (t : Nat) : Prop :=
  ((W.st t = 2#5 ∨ W.st t = 3#5) → (mfold (eoff W E t)).pd = false) ∧
  (W.st t ≠ 1#5 → W.st t ≠ 2#5 → W.st t ≠ 3#5 → (mfold (eoff W E t)).pd = true) ∧
  (W.st t ≠ 0#5 → W.st t ≠ 5#5 →
    mwOk F t (if (W.st t = 1#5 ∧ (mfold (eoff W E t)).pd = true) then zw else (mfold (eoff W E t)).w))

/-- The message invariant at every cycle (inside `LD_D`: at the entry step of the phase). -/
def MQ (W : SeqW) (E : Nat → EIn) (F : FdS) (t : Nat) : Prop :=
  (W.st t ≠ 5#5 → MP W E F t) ∧
  (W.st t = 5#5 → ∃ t0, W.st t0 = 4#5 ∧ W.st (t0 + 1) = 5#5 ∧ t0 < t ∧ t ≤ t0 + 112 ∧ MP W E F t0)

section G

variable {W : SeqW} {kx : Nat → KInV} {lx : Nat → LInV} {D : Sparkle.IP.PQC.Proof.CmdHist.SeqD} {E : Nat → EIn}
  {sc : Nat → BitVec 6} {x : Nat → DInV} {F : FdS} {M : MS}

theorem eoff_const (W : SeqW) (E : Nat → EIn) (a : Nat) :
    ∀ n, (∀ v, a ≤ v → v < a + n → W.st v ≠ 1#5) → eoff W E (a + n) = eoff W E a
  | 0, _ => rfl
  | n + 1, h => by
    rw [show a + (n + 1) = a + n + 1 by omega, eoff_step, eoff_const W E a n (fun v h1 h2 => h v h1 (by omega))]
    have : aIdle (W.st (a + n)) = false := by simpa [aIdle] using h (a + n) (by omega) (by omega)
    simp [this]

theorem eoff_off (W : SeqW) (E : Nat → EIn) (t : Nat) (h : W.st t ≠ 1#5) : eoff W E (t + 1) = eoff W E t :=
  eoff_const W E t 1 (fun v h1 h2 => by rw [show v = t by omega]; exact h)

/-- The `IDLE` step goes to the target of the offer. -/
theorem idle_step (hW : SeqOK W kx lx) (he : SeqE W D E sc) (t : Nat) (h1 : W.st t = 1#5) :
    W.st (t + 1) = idleTgt (aClr 1#5 (E t)) (aKg 1#5 (sc t) (E t)) (aSOk 1#5 (W.kv t) (E t))
      (aSNo 1#5 (W.kv t) (E t)) (aKNo 1#5 (sc t) (E t)) := by
  have hst := hW.step t
  rw [he.clr, he.kg, he.sok, he.sno, he.kno, hW.dlo t (by rw [h1]; decide), h1, stNext_idle] at hst
  exact hst

theorem mp_idle (hW : SeqOK W kx lx) (he : SeqE W D E sc) (hm : MFeed W E kx F M) (t : Nat) (h1 : W.st t = 1#5)
    (hP : MP W E F t) : MP W E F (t + 1) := by
  obtain ⟨-, -, hP3⟩ := hP
  have hw := hP3 (by rw [h1]; decide) (by rw [h1]; decide)
  simp only [h1, true_and] at hw
  have hlt := (ptr_lt hW hm t).2.2
  have hnu : (mfold (eoff W E t)).nu = (W.kv t, sc t) := by
    rw [mfold, foldl_nu]; show List.foldl sgS (false, 0#6) _ = _
    rw [← nu_eoff hW he t]; simp [nuOf, h1]
  have hst := idle_step hW he t h1
  obtain ⟨hmp, hmm⟩ := hm.mid t h1
  cases hp : presented (E t)
  · -- nothing offered
    obtain ⟨a, b, c, d, f⟩ := not_presented hp
    have he' : eoff W E (t + 1) = eoff W E t := by rw [eoff_step]; simp [hp]
    have hs1 : W.st (t + 1) = 1#5 := by
      rw [hst]; simp [aClr, aKg, aKgAny, aSOk, aSNo, aKNo, aSign, aIdle, idleTgt, a, b, c, d]
    rw [f] at hmp hmm
    simp only [Bool.false_eq_true, ite_false] at hmp hmm
    refine ⟨fun h => by rw [hs1] at h; rcases h with h | h <;> exact absurd h (by decide),
      fun h => absurd hs1 h, fun _ _ => ?_⟩
    simp only [hs1, true_and, he']
    intro j hj; rw [hmp, hmm]; exact hw j hj
  · -- an offer
    have he' : eoff W E (t + 1) = eoff W E t ++ [mask (E t)] := by rw [eoff_step]; simp [hp, aIdle, h1]
    have hf : mfold (eoff W E (t + 1)) = mStep (mfold (eoff W E t)) (mask (E t)) := by
      rw [he', mfold, List.foldl_append]; rfl
    have htg : W.st (t + 1) = tgtOf (mfold (eoff W E t)).nu (mask (E t)) := by
      rw [tgt_mask, hnu, hst]; rfl
    rw [MP, hf]
    generalize hs : mfold (eoff W E t) = s at hw htg hnu
    have hwin : mwOk F (t + 1) (mStep s (mask (E t))).w := by
      show mwOk F (t + 1) (if (mask (E t)).mLd then push (if s.pd then zw else s.w) (mask (E t)).mB
        else (if s.pd then zw else s.w))
      generalize hb : (if s.pd = true then zw else s.w) = b at hw
      cases hl : (E t).mLd
      · have : (mask (E t)).mLd = false := hl
        rw [this]; simp only [Bool.false_eq_true, ite_false]
        rw [hl] at hmp hmm; simp only [Bool.false_eq_true, ite_false] at hmp hmm
        intro j hj; rw [hmp, hmm]; exact hw j hj
      · have e1 : (mask (E t)).mLd = true := hl
        have e2 : (mask (E t)).mB = (E t).mB := by simp [mask, hl]
        rw [e1, e2]; simp only [ite_true]
        rw [hl] at hmp hmm; simp only [ite_true] at hmp hmm
        intro j hj
        rw [hmp, hmm, itn_shift]
        unfold push wr
        by_cases h39 : j = 39
        · subst h39
          rw [itn40_40 _ hlt]; simp
        · have hne := app1_ne (F.mP t) hlt j (by omega)
          simp only [h39, ite_false, beq_iff_eq, hne]
          exact hw (j + 1) (by omega)
    have hpd : (mStep s (mask (E t))).pd = !(tgtOf s.nu (mask (E t)) == 1#5 || tgtOf s.nu (mask (E t)) == 2#5) := rfl
    rw [← htg] at hpd
    have hc := idleTgt_cases (aClr 1#5 (E t)) (aKg 1#5 (sc t) (E t)) (aSOk 1#5 (W.kv t) (E t))
      (aSNo 1#5 (W.kv t) (E t)) (aKNo 1#5 (sc t) (E t))
    rw [← hst] at hc
    refine ⟨fun h => ?_, fun a b c => ?_, fun a b => ?_⟩
    · rcases h with h | h
      · rw [hpd, h]; rfl
      · rw [h] at hc; rcases hc with c | c | c | c | c <;> exact absurd c (by decide)
    · rw [hpd]
      simp only [beq_eq_false_iff_ne.mpr a, beq_eq_false_iff_ne.mpr b, Bool.or_false, Bool.not_false]
    · by_cases h1' : W.st (t + 1) = 1#5
      · have : (mStep s (mask (E t))).pd = false := by rw [hpd, h1']; rfl
        simp only [this, Bool.false_eq_true, and_false, ite_false]; exact hwin
      · simp only [h1', false_and, ite_false]; exact hwin

theorem mp_swp (hW : SeqOK W kx lx) (hm : MFeed W E kx F M) (t : Nat) (h0 : W.st t = 0#5)
    (hP : MP W E F t) : MP W E F (t + 1) := by
  have hpd := hP.2.1 (by rw [h0]; decide) (by rw [h0]; decide) (by rw [h0]; decide)
  have he' := eoff_off W E t (by rw [h0]; decide)
  rw [MP, he']
  have hs := w_st0 hW t h0
  cases c : W.sw t
  · rw [c] at hs; simp only [Bool.false_eq_true, ite_false] at hs
    refine ⟨fun h => by rw [hs] at h; rcases h with h | h <;> exact absurd h (by decide), fun _ _ _ => hpd,
      fun h => absurd hs h⟩
  · rw [c] at hs; simp only [ite_true] at hs
    refine ⟨fun h => by rw [hs] at h; rcases h with h | h <;> exact absurd h (by decide),
      fun h => absurd hs h, fun _ _ => ?_⟩
    simp only [hs, hpd, and_self, ite_true]
    intro j hj; exact sweep_end hW hm t h0 hs _

theorem mp_oth (hW : SeqOK W kx lx) (hm : MFeed W E kx F M) (t : Nat) (h0 : W.st t ≠ 0#5) (h1 : W.st t ≠ 1#5)
    (h5 : W.st t ≠ 5#5) (hP : MP W E F t) (h5' : W.st (t + 1) ≠ 5#5) : MP W E F (t + 1) := by
  obtain ⟨hP1, hP2, hP3⟩ := hP
  have he' := eoff_off W E t h1
  obtain ⟨hmm, hmp⟩ := hm.moth t h0 h1
  have hmp' : F.mP (t + 1) = F.mP t := by
    rw [hmp]; have : (W.st t == 5#5) = false := by simpa using h5
    simp [this]
  have hw := hP3 h0 h5
  simp only [h1, false_and, ite_false] at hw
  have hw' : mwOk F (t + 1) (mfold (eoff W E t)).w := by intro j hj; rw [hmm, hmp']; exact hw j hj
  -- where the next state can come from
  have n23 : W.st t = 2#5 ∨ W.st t = 3#5 → W.st (t + 1) = 1#5 ∨ W.st (t + 1) = 3#5 := by
    rintro (e | e)
    · right; rw [g_st_step hW t h1 (by rw [e]; decide), e, stNext2]
    · rw [g_st_step hW t h1 (by rw [e]; decide), e, stNext3]
      cases kr_doneR (KR kx t)
      · right; rfl
      · left; rfl
  have b1 : W.st (t + 1) = 1#5 → W.st t = 3#5 := by
    intro e; have hs := hW.step t; rw [e] at hs
    rcases into1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hs.symm with c | c | c
    · exact absurd c h0
    · exact c
    · exact absurd c h1
  have b2 : W.st (t + 1) ≠ 2#5 := by
    intro e; have hs := hW.step t; rw [e] at hs
    rcases into2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hs.symm with c | c
    · rw [(hW.off t h1).2.1] at c; exact absurd c (by decide)
    · rcases n23 (Or.inl c) with d | d <;> rw [e] at d <;> exact absurd d (by decide)
  have b3 : W.st (t + 1) = 3#5 → W.st t = 2#5 ∨ W.st t = 3#5 := by
    intro e; have hs := hW.step t; rw [e] at hs
    exact into3 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hs.symm
  rw [MP, he']
  refine ⟨fun h => ?_, fun a b c => ?_, fun _ _ => ?_⟩
  · rcases h with h | h
    · exact absurd h b2
    · exact hP1 (b3 h)
  · apply hP2 h1
    · intro e; rcases n23 (Or.inl e) with d | d
      · exact a d
      · exact c d
    · intro e; rcases n23 (Or.inr e) with d | d
      · exact a d
      · exact c d
  · by_cases e : W.st (t + 1) = 1#5
    · have : (mfold (eoff W E t)).pd = false := hP1 (Or.inr (b1 e))
      simp only [this, Bool.false_eq_true, and_false, ite_false]; exact hw'
    · simp only [e, false_and, ite_false]; exact hw'

theorem mp_ld (hW : SeqOK W kx lx) (hf : DFeed W E x F) (hm : MFeed W E kx F M) (t0 : Nat) (h4 : W.st t0 = 4#5)
    (h5 : W.st (t0 + 1) = 5#5) (hP : MP W E F t0) : MP W E F (t0 + 113) := by
  obtain ⟨H, h6⟩ := ld_run hW hf t0 h4 h5
  have h6' : W.st (t0 + 113) = 6#5 := by rw [← h6]
  have he' : eoff W E (t0 + 113) = eoff W E t0 := by
    apply eoff_const W E t0 113
    intro v a b
    by_cases e : v = t0
    · rw [e, h4]; decide
    · have := (H (v - (t0 + 1)) (by omega)).st
      rw [show t0 + 1 + (v - (t0 + 1)) = v by omega] at this
      rw [this]; decide
  obtain ⟨-, hP2, hP3⟩ := hP
  have hpd := hP2 (by rw [h4]; decide) (by rw [h4]; decide) (by rw [h4]; decide)
  have hw := hP3 (by rw [h4]; decide) (by rw [h4]; decide)
  simp only [h4, show ¬ ((4#5 : BitVec 5) = 1#5) by decide, false_and, ite_false] at hw
  rw [MP, he', h6']
  refine ⟨fun h => by rcases h with h | h <;> exact absurd h (by decide), fun _ _ _ => hpd, fun _ _ => ?_⟩
  simp only [show ¬ ((6#5 : BitVec 5) = 1#5) by decide, false_and, ite_false]
  have H1 := H 111 (by omega)
  have hlt := (ptr_lt hW hm (t0 + 1)).2.2
  obtain ⟨m4, p4⟩ := hm.moth t0 (by rw [h4]; decide) (by rw [h4]; decide)
  have p4' : F.mP (t0 + 1) = F.mP t0 := by rw [p4]; simp [h4]
  obtain ⟨m5, p5⟩ := hm.moth (t0 + 1 + 111) (by rw [H1.st]; decide) (by rw [H1.st]; decide)
  rw [H1.st, H1.seg, show segOf 111 = 3#3 by decide] at p5
  simp only [beq_self_eq_true, Bool.and_self, ite_true] at p5
  rw [H1.m] at p5
  have hm' : F.mM (t0 + 113) = F.mM t0 := by
    rw [show t0 + 113 = t0 + 1 + 111 + 1 by omega, m5, H1.mm, m4]
  have hp' : F.mP (t0 + 113) = F.mP t0 := by
    rw [show t0 + 113 = t0 + 1 + 111 + 1 by omega, p5]
    unfold mPOf
    rw [show 111 - 72 = 39 by omega, itn_succ inc40 39 (F.mP (t0 + 1))]
    exact (itn40_40 _ hlt).trans p4'
  intro j hj; rw [hm', hp']; exact hw j hj

/-- THE MESSAGE INVARIANT AT EVERY CYCLE. -/
theorem mq (hW : SeqOK W kx lx) (he : SeqE W D E sc) (hf : DFeed W E x F) (hm : MFeed W E kx F M) :
    ∀ t, MQ W E F t
  | 0 => by
    refine ⟨fun _ => ⟨fun h => by rw [hW.st0] at h; rcases h with h | h <;> exact absurd h (by decide),
      fun _ _ _ => rfl, fun h => absurd hW.st0 h⟩, fun h => by rw [hW.st0] at h; exact absurd h (by decide)⟩
  | t + 1 => by
    obtain ⟨q1, q2⟩ := mq hW he hf hm t
    by_cases a : W.st t = 5#5
    · obtain ⟨t0, h4, h5, hlt, hle, hP⟩ := q2 a
      obtain ⟨H, h6⟩ := ld_run hW hf t0 h4 h5
      by_cases b : W.st (t + 1) = 5#5
      · refine ⟨fun c => absurd b c, fun _ => ⟨t0, h4, h5, by omega, ?_, hP⟩⟩
        apply Classical.byContradiction; intro c
        rw [show t0 + 1 + 112 = t + 1 by omega, b] at h6; exact absurd h6 (by decide)
      · have ht : t = t0 + 112 := by
          apply Classical.byContradiction; intro c
          have := (H (t + 1 - (t0 + 1)) (by omega)).st
          rw [show t0 + 1 + (t + 1 - (t0 + 1)) = t + 1 by omega] at this
          exact b this
        refine ⟨fun _ => ?_, fun c => absurd c b⟩
        rw [ht]; exact mp_ld hW hf hm t0 h4 h5 hP
    · have hP := q1 a
      by_cases b : W.st (t + 1) = 5#5
      · rcases w_into5 hW t b with c | c
        · exact ⟨fun d => absurd b d, fun _ => ⟨t, c, b, by omega, by omega, hP⟩⟩
        · exact absurd c a
      · refine ⟨fun _ => ?_, fun c => absurd c b⟩
        by_cases h1 : W.st t = 1#5
        · exact mp_idle hW he hm t h1 hP
        by_cases h0 : W.st t = 0#5
        · exact mp_swp hW hm t h0 hP
        · exact mp_oth hW hm t h0 h1 a hP b

/-- THE MESSAGE WINDOW AT AN `LD_D` ENTRY: the 40 bytes of `mM` from `mP` on are the window of the external offers
    up to the entry. -/
theorem mem_entry (hW : SeqOK W kx lx) (he : SeqE W D E sc) (hf : DFeed W E x F) (hm : MFeed W E kx F M)
    (t0 : Nat) (h4 : W.st t0 = 4#5) (h5 : W.st (t0 + 1) = 5#5) : mwOk F (t0 + 1) (mwin (eoff W E (t0 + 1))) := by
  have hP := (mq hW he hf hm t0).1 (by rw [h4]; decide)
  have hw := hP.2.2 (by rw [h4]; decide) (by rw [h4]; decide)
  simp only [h4, show ¬ ((4#5 : BitVec 5) = 1#5) by decide, false_and, ite_false] at hw
  obtain ⟨m4, p4⟩ := hm.moth t0 (by rw [h4]; decide) (by rw [h4]; decide)
  have p4' : F.mP (t0 + 1) = F.mP t0 := by rw [p4]; simp [h4]
  rw [eoff_off W E t0 (by rw [h4]; decide)]
  intro j hj; rw [m4, p4']; exact hw j hj

end G

/-! ## 5. The `RD` phase in closed form -/

/-- The segment / byte counter of `RD` byte `i` (20 + 20 + 32 bytes). -/
def sR (i : Nat) : BitVec 3 := if i < 20 then 0#3 else if i < 40 then 1#3 else 2#3
def cRd (i : Nat) : BitVec 8 := BitVec.ofNat 8 (if i < 20 then i else if i < 40 then i - 20 else i - 40)

/-- The pointers at `RD` byte `i` of the phase entered at `s`. -/
def fRd (F : FdS) (s i : Nat) : BitVec 5 := F.fP s + BitVec.ofNat 5 (i - 40)
def pRd (F : FdS) (s i : Nat) : BitVec 5 := itn inc20 (min i 20) (F.pP s)
def tRd (F : FdS) (s i : Nat) : BitVec 5 := itn inc20 (min (i - 20) 20) (F.tP s)
/-- The address `RD` byte `i` is written at. -/
def addrR (F : FdS) (s i : Nat) : BitVec 7 := addrRD (sR i) (fRd F s i) (pRd F s i) (tRd F s i)

/-- The chain of writes. -/
def bC (B : BitVec 7 → BitVec 8) (A : Nat → BitVec 7) (V : Nat → BitVec 8) : Nat → BitVec 7 → BitVec 8
  | 0 => B
  | i + 1 => wr (bC B A V i) (A i) (V i)

theorem bC_look (B : BitVec 7 → BitVec 8) (A : Nat → BitVec 7) (V : Nat → BitVec 8) :
    ∀ n i, i < n → (∀ j, j < n → j ≠ i → A j ≠ A i) → bC B A V n (A i) = V i
  | 0, i, h, _ => absurd h (by omega)
  | n + 1, i, h, hd => by
    simp only [bC, wr]
    by_cases e : i = n
    · subst e; simp
    · have hne : (A i == A n) = false := by
        simpa using (hd n (by omega) (fun c => e c.symm)).symm
      rw [hne]; simp only [Bool.false_eq_true, ite_false]
      exact bC_look B A V n i (by omega) (fun j hj hji => hd j (by omega) hji)

/-- The run invariant of an `RD` phase entered at `s`, at cycle `s + n`. -/
structure RInv (W : SeqW) (F : FdS) (M : MS) (s n : Nat) : Prop where
  st : W.st (s + n) = 4#5
  kph : M.kph (s + n) = BitVec.ofNat 2 (n % 4)
  seg : F.seg (s + n) = sR (n / 4)
  c : F.c (s + n) = cRd (n / 4)
  f : F.fP (s + n) = fRd F s (n / 4)
  p : F.pP (s + n) = pRd F s (n / 4)
  q : F.tP (s + n) = tRd F s (n / 4)
  bm : F.bM (s + n) = bC (F.bM s) (addrR F s) (fun j => M.kd (s + 4 * j + 3)) (n / 4)

theorem rd_cnt : ∀ n : Fin 287,
    BitVec.ofNat 2 (n.1 % 4) + 1#2 = BitVec.ofNat 2 ((n.1 + 1) % 4) ∧
    (if BitVec.ofNat 2 (n.1 % 4) == 3#2 then (if cRd (n.1 / 4) == lvR (sR (n.1 / 4)) then 0#8 else cRd (n.1 / 4) + 1#8)
      else cRd (n.1 / 4)) = cRd ((n.1 + 1) / 4) ∧
    (if BitVec.ofNat 2 (n.1 % 4) == 3#2 then
      (if cRd (n.1 / 4) == lvR (sR (n.1 / 4)) then sR (n.1 / 4) + 1#3 else sR (n.1 / 4)) else sR (n.1 / 4)) =
      sR ((n.1 + 1) / 4) ∧
    (((BitVec.ofNat 2 (n.1 % 4) == 3#2) && (cRd (n.1 / 4) == lvR (sR (n.1 / 4)))) && (sR (n.1 / 4) == 2#3)) = false := by
  decide +kernel

theorem rd_end : (((BitVec.ofNat 2 (287 % 4) == 3#2) && (cRd (287 / 4) == lvR (sR (287 / 4)))) &&
    (sR (287 / 4) == 2#3)) = true := by decide +kernel

theorem kph3_eq (n : Nat) : (BitVec.ofNat 2 (n % 4) == 3#2) = decide (n % 4 = 3) := by
  have : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
  rcases this with h | h | h | h <;> rw [h] <;> decide

theorem sR_0 (i : Nat) : (sR i == 0#3) = decide (i < 20) := by
  unfold sR; by_cases h1 : i < 20 <;> by_cases h2 : i < 40 <;> simp [h1, h2]
theorem sR_1 (i : Nat) : (sR i == 1#3) = decide (20 ≤ i ∧ i < 40) := by
  unfold sR; by_cases h1 : i < 20 <;> by_cases h2 : i < 40 <;> simp [h1, h2] <;> omega
theorem sR_2 (i : Nat) : (sR i == 2#3) = decide (40 ≤ i) := by
  unfold sR; by_cases h1 : i < 20 <;> by_cases h2 : i < 40 <;> simp [h1, h2] <;> omega

section G

variable {W : SeqW} {kx : Nat → KInV} {lx : Nat → LInV} {D : Sparkle.IP.PQC.Proof.CmdHist.SeqD} {E : Nat → EIn}
  {sc : Nat → BitVec 6} {x : Nat → DInV} {F : FdS} {M : MS}

theorem rd_run0 (hm : MFeed W E kx F M) (t0 : Nat) (h : W.st t0 ≠ 4#5) (h4 : W.st (t0 + 1) = 4#5) :
    RInv W F M (t0 + 1) 0 := by
  obtain ⟨a, b, c⟩ := hm.rden t0 h h4
  refine ⟨h4, c, a, b, ?_, rfl, rfl, rfl⟩
  simp [fRd]

theorem rd_step (hW : SeqOK W kx lx) (hm : MFeed W E kx F M) (s n : Nat) (hn : n < 287) (H : RInv W F M s n) :
    RInv W F M s (n + 1) := by
  have hc := rd_cnt ⟨n, hn⟩
  have hse : W.se (s + n) = false := by
    rw [hm.rdse _ H.st, H.kph, H.c, H.seg]; exact hc.2.2.2
  have hs1 : W.st (s + n + 1) = 4#5 := by rw [w_st4 hW _ H.st, hse]; rfl
  have hk3 : (M.kph (s + n) == 3#2) = decide (n % 4 = 3) := by rw [H.kph]; exact kph3_eq n
  obtain ⟨ek, ec, es⟩ := hm.rdst _ H.st hs1
  obtain ⟨ep, eq, ef, eb⟩ := hm.rdw _ H.st
  have e : s + (n + 1) = s + n + 1 := by omega
  refine ⟨by rw [e]; exact hs1, by rw [e, ek, H.kph]; exact hc.1, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [e, es, H.kph, H.c, H.seg]; exact hc.2.2.1
  · rw [e, ec, H.kph, H.c, H.seg]; exact hc.2.1
  · rw [e, ef, hk3, H.seg, H.f, sR_2]
    by_cases h3 : n % 4 = 3
    · rw [show (n + 1) / 4 = n / 4 + 1 by omega]
      by_cases h40 : 40 ≤ n / 4
      · simp only [h3, h40, decide_true, Bool.and_self, ite_true, fRd]
        rw [show n / 4 + 1 - 40 = n / 4 - 40 + 1 by omega, BitVec.ofNat_add, BitVec.add_assoc]
      · simp only [h3, h40, decide_true, decide_false, Bool.and_false, Bool.false_eq_true, ite_false, fRd]
        rw [show n / 4 + 1 - 40 = n / 4 - 40 by omega]
    · rw [show (n + 1) / 4 = n / 4 by omega]
      simp [h3]
  · rw [e, ep, hk3, H.seg, H.p, sR_0]
    by_cases h3 : n % 4 = 3
    · rw [show (n + 1) / 4 = n / 4 + 1 by omega]
      by_cases h20 : n / 4 < 20
      · simp only [h3, h20, decide_true, Bool.and_self, ite_true, pRd]
        rw [show min (n / 4 + 1) 20 = min (n / 4) 20 + 1 by omega]; rfl
      · simp only [h3, h20, decide_true, decide_false, Bool.and_false, Bool.false_eq_true, ite_false, pRd]
        rw [show min (n / 4 + 1) 20 = min (n / 4) 20 by omega]
    · rw [show (n + 1) / 4 = n / 4 by omega]
      simp [h3]
  · rw [e, eq, hk3, H.seg, H.q, sR_1]
    by_cases h3 : n % 4 = 3
    · rw [show (n + 1) / 4 = n / 4 + 1 by omega]
      by_cases h20 : 20 ≤ n / 4 ∧ n / 4 < 40
      · simp only [h3, h20, decide_true, Bool.and_self, ite_true, tRd]
        rw [show min (n / 4 + 1 - 20) 20 = min (n / 4 - 20) 20 + 1 by omega]; rfl
      · simp only [h3, h20, decide_true, decide_false, Bool.and_false, Bool.false_eq_true, ite_false, tRd]
        rw [show min (n / 4 + 1 - 20) 20 = min (n / 4 - 20) 20 by omega]
    · rw [show (n + 1) / 4 = n / 4 by omega]
      simp [h3]
  · rw [e, eb, hk3]
    by_cases h3 : n % 4 = 3
    · rw [show (n + 1) / 4 = n / 4 + 1 by omega]
      simp only [h3, decide_true, ite_true]
      rw [H.bm, H.seg, H.f, H.p, H.q]
      rw [show s + n = s + 4 * (n / 4) + 3 by omega]; rfl
    · rw [show (n + 1) / 4 = n / 4 by omega]
      simp only [h3, decide_false, Bool.false_eq_true, ite_false]
      exact H.bm

/-- ONE `RD` PHASE: from the entry `t0 + 1`, 288 cycles in `RD` with counters / pointers in closed form; at the
    `LD_D` entry `t0 + 1 + 288` the pointers are back at their `RD`-entry values (all 32 / 20 / 20 positions advanced)
    and `bM` is the chain of the 72 writes, the last one made at the `RD -> LD_D` step itself. -/
theorem rd_run (hW : SeqOK W kx lx) (hm : MFeed W E kx F M) (t0 : Nat) (h : W.st t0 ≠ 4#5)
    (h4 : W.st (t0 + 1) = 4#5) :
    (∀ n, n ≤ 287 → RInv W F M (t0 + 1) n) ∧ W.st (t0 + 1 + 288) = 5#5 ∧
    F.bM (t0 + 1 + 288) = bC (F.bM (t0 + 1)) (addrR F (t0 + 1)) (fun j => M.kd (t0 + 1 + 4 * j + 3)) 72 ∧
    F.pP (t0 + 1 + 288) = F.pP (t0 + 1) ∧ F.tP (t0 + 1 + 288) = F.tP (t0 + 1) ∧
    F.fP (t0 + 1 + 288) = F.fP (t0 + 1) := by
  have H : ∀ n, n ≤ 287 → RInv W F M (t0 + 1) n := by
    intro n
    induction n with
    | zero => intro _; exact rd_run0 hm t0 h h4
    | succ n ih => intro hn; exact rd_step hW hm _ n (by omega) (ih (by omega))
  have H1 := H 287 (by omega)
  have hse : W.se (t0 + 1 + 287) = true := by
    rw [hm.rdse _ H1.st, H1.kph, H1.c, H1.seg]; exact rd_end
  have hst : W.st (t0 + 1 + 288) = 5#5 := by
    rw [show t0 + 1 + 288 = t0 + 1 + 287 + 1 by omega, w_st4 hW _ H1.st, hse]; rfl
  obtain ⟨ep, eq, ef, eb⟩ := hm.rdw _ H1.st
  rw [H1.kph, H1.seg, show BitVec.ofNat 2 (287 % 4) = 3#2 by decide, show sR (287 / 4) = 2#3 by decide] at ep eq ef eb
  simp only [beq_self_eq_true, Bool.true_and, ite_true, show (2#3 == 0#3) = false by decide,
    show (2#3 == 1#3) = false by decide, Bool.false_eq_true, ite_false] at ep eq ef eb
  have hlt := ptr_lt hW hm (t0 + 1)
  refine ⟨H, hst, ?_, ?_, ?_, ?_⟩ <;> rw [show t0 + 1 + 288 = t0 + 1 + 287 + 1 by omega]
  · rw [eb, H1.bm, H1.f, H1.p, H1.q]; rfl
  · rw [ep, H1.p]; show itn inc20 20 _ = _; exact itn20_20 _ hlt.1
  · rw [eq, H1.q]; show itn inc20 20 _ = _; exact itn20_20 _ hlt.2.1
  · rw [ef, H1.f]; unfold fRd
    rw [BitVec.add_assoc, show BitVec.ofNat 5 (287 / 4 - 40) + 1#5 = 0#5 by decide]
    exact BitVec.add_zero _

/-! ## 6. The 72 addresses are distinct; the written bytes are key words -/

theorem app_toNat : ∀ v : BitVec 5, (0#2 ++ v).toNat = v.toNat ∧ ((0#2 ++ v) + 32#7).toNat = v.toNat + 32 ∧
    ((0#2 ++ v) + 64#7).toNat = v.toNat + 64 := by decide +kernel

theorem addrR_toNat (F : FdS) (s : Nat) (hp : (F.pP s).toNat < 20) (hq : (F.tP s).toNat < 20) (i : Nat) :
    (addrR F s i).toNat = if i < 20 then ((F.pP s).toNat + i) % 20 + 32 else
      if i < 40 then ((F.tP s).toNat + (i - 20)) % 20 + 64 else ((F.fP s).toNat + (i - 40)) % 32 := by
  unfold addrR addrRD
  by_cases h1 : i < 20
  · simp only [sR, h1, ite_true, beq_self_eq_true]
    rw [(app_toNat _).2.1, pRd, itn20_toNat _ hp, Nat.min_eq_left (by omega)]
  · by_cases h2 : i < 40
    · simp only [sR, h1, h2, ite_true, ite_false, show (1#3 == 0#3) = false by decide, beq_self_eq_true,
        Bool.false_eq_true]
      rw [(app_toNat _).2.2, tRd, itn20_toNat _ hq, Nat.min_eq_left (by omega)]
    · simp only [sR, h1, h2, ite_false, show (2#3 == 0#3) = false by decide, show (2#3 == 1#3) = false by decide,
        Bool.false_eq_true]
      rw [(app_toNat _).1, fRd, BitVec.toNat_add, BitVec.toNat_ofNat]
      omega

theorem addrR_ne (F : FdS) (s : Nat) (hp : (F.pP s).toNat < 20) (hq : (F.tP s).toNat < 20) (i j : Nat)
    (hi : i < 72) (hj : j < 72) (hij : j ≠ i) : addrR F s j ≠ addrR F s i := by
  intro e
  have e2 := congrArg BitVec.toNat e
  rw [addrR_toNat F s hp hq, addrR_toNat F s hp hq] at e2
  by_cases a1 : i < 20 <;> by_cases a2 : i < 40 <;> by_cases b1 : j < 20 <;> by_cases b2 : j < 40 <;>
    simp only [a1, a2, b1, b2, ite_true, ite_false] at e2 <;> omega

/-- THE KEY WORD A READ IN THE SIGN RETURNS: with keygen idle at `d` and held (up to `nrm`) through `U + 1`, a read
    address presented at `u` (`d <= u`, `u + 1 <= U`) returns at `u + 2` the kept word of keygen's state at `d`. -/
theorem g_rd_word (hW : SeqOK W kx lx) (hq : ∀ t, kReq (KR kx t) = false → (kx t).dn = false) (d U : Nat)
    (hd0 : kr_stR (KR kx d) = 0#6) (hn : ∀ m, d + m ≤ U + 1 → nrm (KR kx (d + m)) = nrm (KR kx d))
    (u : Nat) (hdu : d ≤ u) (hu : u + 1 ≤ U) :
    kl_memByte2 (KR kx (u + 2)) = kWord (KR kx d) ((kx u).rdLevel, (kx u).rdIdx, (kx u).rdByte) := by
  have r0 := hn (u - d) (by omega)
  have r1 := hn (u + 1 - d) (by omega)
  rw [show d + (u - d) = u by omega] at r0
  rw [show d + (u + 1 - d) = u + 1 by omega] at r1
  have hst : kr_stR (KR kx u) = 0#6 := by
    have := congrArg kr_stR r0
    change kr_stR (KR kx u) = kr_stR (KR kx d) at this
    rw [this]; exact hd0
  obtain ⟨hla, hop, -⟩ := idle_ctl _ hq _ hst
  rw [Sparkle.IP.PQC.Proof.KeygenSplit.k_rd_port _ u hst hla hop, ← keptRdAt_nrm, ← rdAddr_nrm, r0, r1,
    keptRdAt_nrm, rdAddr_nrm]
  unfold kWord
  congr 1

theorem rd_back (hW : SeqOK W kx lx) : ∀ t, W.st t = 4#5 →
    ∃ a, a < t ∧ W.st a ≠ 4#5 ∧ W.st (a + 1) = 4#5 ∧ ∀ v, a < v → v ≤ t → W.st v = 4#5
  | 0, h => by rw [hW.st0] at h; exact absurd h (by decide)
  | t + 1, h => by
    by_cases c : W.st t = 4#5
    · obtain ⟨a, h1, h2, h3, h4⟩ := rd_back hW t c
      exact ⟨a, by omega, h2, h3, fun v a1 a2 => by
        rcases Nat.lt_or_ge v (t + 1) with e | e
        · exact h4 v a1 (by omega)
        · rw [show v = t + 1 by omega]; exact h⟩
    · exact ⟨t, by omega, c, h, fun v a1 a2 => by rw [show v = t + 1 by omega]; exact h⟩

end G

/-! ## 7. The window at an `LD_D` entry -/

/-- Keygen's read address of `RD` byte `j`. -/
def rdA (j : Nat) : BitVec 5 × BitVec 10 × BitVec 5 := (lvlR (sR j), 0#10, (cRd j).extractLsb' 0 5)
/-- The key / PRF byte at window offset `r < 72` for keygen state `k` (offsets 0..31: `RD` bytes 40..71, level 13;
    32..51: bytes 0..19, level 12; 52..71: bytes 20..39, level 14). -/
def keyB (k : KSt) (r : Nat) : BitVec 8 := kWord k (rdA (if r < 32 then r + 40 else r - 32))
/-- THE WINDOW as a function of a key state and a message window. -/
def winSpec (k : KSt) (w : Nat → BitVec 8) : List (BitVec 8) :=
  (List.range 112).map (fun r => if r < 72 then keyB k r else w (r - 72))

theorem winSpec_nrm (k : KSt) (w : Nat → BitVec 8) : winSpec (nrm k) w = winSpec k w := rfl

section G

variable {W : SeqW} {kx : Nat → KInV} {lx : Nat → LInV} {D : Sparkle.IP.PQC.Proof.CmdHist.SeqD} {E : Nat → EIn}
  {sc : Nat → BitVec 6} {x : Nat → DInV} {F : FdS} {M : MS}

/-- THE WINDOW AT AN `LD_D` ENTRY, FROM THE HISTORY UP TO THE ENTRY: the 72 key / PRF bytes are the kept words of
    keygen's state at `d` (the last keygen completion before the sign start `s0`), the 40 message bytes are the
    window of the external offers up to the entry. -/
theorem win_entry (hW : SeqOK W kx lx) (he : SeqE W D E sc) (hf : DFeed W E x F) (hm : MFeed W E kx F M)
    (hq : ∀ t, kReq (KR kx t) = false → (kx t).dn = false) (t0 : Nat) (h4 : W.st t0 = 4#5)
    (h5 : W.st (t0 + 1) = 5#5) :
    ∃ s0 d, GKey W kx (t0 + 1) s0 d ∧ winL F (t0 + 1) = winSpec (KR kx d) (mwin (eoff W E (t0 + 1))) := by
  obtain ⟨a, hat, ha4, ha1, hall⟩ := rd_back hW t0 h4
  obtain ⟨HR, hst5, hbm, hpp, htp, hfp⟩ := rd_run hW hm a ha4 ha1
  have ht0 : t0 = a + 288 := by
    rcases Nat.lt_or_ge (t0 - (a + 1)) 287 with c | c
    · have := (HR (t0 + 1 - (a + 1)) (by omega)).st
      rw [show a + 1 + (t0 + 1 - (a + 1)) = t0 + 1 by omega, h5] at this; exact absurd this (by decide)
    · apply Classical.byContradiction; intro c'
      have := hall (a + 1 + 288) (by omega) (by omega)
      rw [hst5] at this; exact absurd this (by decide)
  subst ht0
  have hsig : inSign (W.st (a + 288 + 1)) := by rw [h5]; unfold inSign; decide
  obtain ⟨s0, d, hk, -, hn⟩ := g_sign_key hW hq (a + 288 + 1) hsig
  have hs0 : s0 < a + 1 := by
    apply Classical.byContradiction; intro c
    have e := hall s0 (by omega) (by have := hk.2.1; omega)
    rw [hk.2.2.1] at e; exact absurd e (by decide)
  have hd : d < a + 1 := by have := hk.1; omega
  have hlt := ptr_lt hW hm (a + 1)
  have hw := mem_entry hW he hf hm (a + 288) h4 h5
  refine ⟨s0, d, hk, ?_⟩
  -- the key bytes
  have hV : ∀ j, j < 72 → M.kd (a + 1 + 4 * j + 3) = kWord (KR kx d) (rdA j) := by
    intro j hj
    rw [show a + 1 + 4 * j + 3 = (a + 1 + 4 * j + 2) + 1 by omega, hm.kdl,
      g_rd_word hW hq d (a + 288 + 1) hk.2.2.2.2.2.2.2.1 hn (a + 1 + 4 * j) (by omega) (by omega)]
    have Hj := HR (4 * j) (by omega)
    obtain ⟨r1, r2, r3⟩ := hm.rda _ Hj.st
    rw [r1, r2, r3, Hj.seg, Hj.c, show 4 * j / 4 = j by omega]; rfl
  have hlook : ∀ j, j < 72 → F.bM (a + 1 + 288) (addrR F (a + 1) j) = kWord (KR kx d) (rdA j) := by
    intro j hj
    rw [hbm, bC_look _ _ _ 72 j hj (fun i hi hij => addrR_ne F (a + 1) hlt.1 hlt.2.1 j i hj hi hij)]
    exact hV j hj
  have eu : a + 288 + 1 = a + 1 + 288 := by omega
  unfold winL winSpec
  apply List.map_congr_left
  intro r hr
  rw [List.mem_range] at hr
  unfold winAt byteOf
  rw [eu]
  by_cases r32 : r < 32
  · have h0 : (segOf r == 0#3) = true := by rw [segOf_0]; simpa using r32
    simp only [h0, ite_true, show r < 72 by omega, keyB, r32]
    have := hlook (r + 40) (by omega)
    unfold addrR addrRD at this
    simp only [sR, show ¬ (r + 40 < 20) by omega, show ¬ (r + 40 < 40) by omega, ite_false,
      show (2#3 == 0#3) = false by decide, show (2#3 == 1#3) = false by decide, Bool.false_eq_true, fRd,
      show r + 40 - 40 = r by omega] at this
    rw [← this]; unfold fPOf; rw [hfp, Nat.min_eq_left (by omega)]
  · have h0 : (segOf r == 0#3) = false := by rw [segOf_0]; simpa using r32
    simp only [h0, Bool.false_eq_true, ite_false]
    by_cases r52 : r < 52
    · have h1 : (segOf r == 1#3) = true := by rw [segOf_1]; simp; omega
      simp only [h1, ite_true, show r < 72 by omega, keyB, r32, ite_false]
      have := hlook (r - 32) (by omega)
      unfold addrR addrRD at this
      simp only [sR, show r - 32 < 20 by omega, ite_true, beq_self_eq_true, pRd,
        Nat.min_eq_left (show r - 32 ≤ 20 by omega)] at this
      rw [← this]; unfold pPOf; rw [hpp, Nat.min_eq_left (by omega)]
    · have h1 : (segOf r == 1#3) = false := by rw [segOf_1]; simp; omega
      simp only [h1, Bool.false_eq_true, ite_false]
      by_cases r72 : r < 72
      · have h2 : (segOf r == 2#3) = true := by rw [segOf_2]; simp; omega
        simp only [h2, ite_true, r72, keyB, r32, ite_false]
        have := hlook (r - 32) (by omega)
        unfold addrR addrRD at this
        simp only [sR, show ¬ (r - 32 < 20) by omega, show r - 32 < 40 by omega, ite_true, ite_false,
          show (1#3 == 0#3) = false by decide, beq_self_eq_true, Bool.false_eq_true, tRd,
          show r - 32 - 20 = r - 52 by omega, Nat.min_eq_left (show r - 52 ≤ 20 by omega)] at this
        rw [← this]; unfold tPOf; rw [htp, Nat.min_eq_left (by omega)]
      · have h2 : (segOf r == 2#3) = false := by rw [segOf_2]; simp; omega
        simp only [h2, Bool.false_eq_true, ite_false, r72]
        have := hw (r - 72) (by omega)
        rw [eu] at this
        exact this

end G

/-! ## 8. Two configurations: `WinPre` and `DCmdPre` -/

/-- The keys at the load phases with the same index agree up to `nrm` (keygen's kept banks, `bR`, idle). -/
def KeyEq (W1 : SeqW) (kx1 : Nat → KInV) (W2 : SeqW) (kx2 : Nat → KInV) (B1 B2 : Nat) : Prop :=
  ∀ (k u1 u2 s1 d1 s2 d2 : Nat), (ent W1 B1)[k]? = some u1 → (ent W2 B2)[k]? = some u2 →
    GKey W1 kx1 (u1 + 1) s1 d1 → GKey W2 kx2 (u2 + 1) s2 d2 → nrm (KR kx1 d1) = nrm (KR kx2 d2)

theorem acc_mem (p : Nat → Bool) : ∀ T k u, (acc p id 0 T)[k]? = some u →
    p u = true ∧ u < T ∧ (acc p id 0 (u + 1)).length = k + 1
  | 0, k, u, h => by simp [acc] at h
  | T + 1, k, u, h => by
    rw [acc_step] at h
    by_cases hk : k < (acc p id 0 T).length
    · rw [List.getElem?_append_left hk] at h
      obtain ⟨a, b, c⟩ := acc_mem p T k u h
      exact ⟨a, by omega, c⟩
    · rw [List.getElem?_append_right (by omega)] at h
      cases hp : p T
      · simp [hp] at h
      · simp only [hp, ite_true, id] at h
        have hk0 : k - (acc p id 0 T).length = 0 := by
          apply Classical.byContradiction; intro c
          rw [List.getElem?_eq_none (by simp; omega)] at h; exact absurd h (by simp)
        rw [hk0] at h; simp at h; subst h
        refine ⟨hp, by omega, ?_⟩
        rw [acc_step]; simp [hp]; omega

theorem compat_last (s : Bool × BitVec 6) (L1 L2 P2 : List EIn) (e2 : EIn) (k : Nat) (h : L1 <+: L2)
    (h2 : L2 = P2 ++ [e2]) (b1 : (sAccL s L1).length = k + 1) (a2 : (sAccL s P2).length = k) : L1 = L2 := by
  obtain ⟨r, rfl⟩ := h
  rcases List.eq_nil_or_concat r with rfl | ⟨r', b, rfl⟩
  · simp
  · exfalso
    rw [List.concat_eq_append, ← List.append_assoc] at h2
    have := List.append_inj_left' h2 (by simp)
    rw [← this, sAccL_append, List.length_append] at a2
    omega

theorem eq_of_last (s : Bool × BitVec 6) (L1 L2 P1 P2 : List EIn) (e1 e2 : EIn) (k : Nat) (hc : Compat L1 L2)
    (h1 : L1 = P1 ++ [e1]) (h2 : L2 = P2 ++ [e2]) (a1 : (sAccL s P1).length = k) (b1 : (sAccL s L1).length = k + 1)
    (a2 : (sAccL s P2).length = k) (b2 : (sAccL s L2).length = k + 1) : L1 = L2 := by
  rcases hc with h | h
  · exact compat_last s L1 L2 P2 e2 k h h2 b1 a2
  · exact (compat_last s L2 L1 P1 e1 k h h1 b2 a1).symm

section G

variable {W : SeqW} {kx : Nat → KInV} {lx : Nat → LInV} {D : Sparkle.IP.PQC.Proof.CmdHist.SeqD} {E : Nat → EIn}
  {sc : Nat → BitVec 6} {x : Nat → DInV} {F : FdS} {M : MS}

/-- The offer history up to a load phase ends with its sign-OK offer, which is the `k + 1`-th accepted one. -/
theorem eoff_entry (hW : SeqOK W kx lx) (he : SeqE W D E sc) (hf : DFeed W E x F) (B k u : Nat)
    (hu : (ent W B)[k]? = some u) :
    W.st u = 4#5 ∧ W.st (u + 1) = 5#5 ∧ u < B ∧ ∃ P e, eoff W E (u + 1) = P ++ [e] ∧
      (sAccL (false, 0#6) P).length = k ∧ (sAccL (false, 0#6) (eoff W E (u + 1))).length = k + 1 := by
  obtain ⟨hi, huB, hlen⟩ := acc_mem (isEnt W) B k u hu
  simp only [isEnt, Bool.and_eq_true, beq_iff_eq] at hi
  obtain ⟨h4, h5⟩ := hi
  refine ⟨h4, h5, huB, ?_⟩
  have hsacc : (sAccL (false, 0#6) (eoff W E (u + 1))).length = k + 1 := by
    rw [← sacc_eoff hW he]
    rcases setl_sacc hW he hf (u + 1) with ⟨c, -⟩ | ⟨-, c⟩
    · rw [h5] at c; exact absurd c (by decide)
    · rw [← c, List.length_map]; exact hlen
  obtain ⟨s0, hs0, hok, hrange⟩ := g_sign_back hW (u + 1) (by rw [h5]; unfold inSign; decide)
  have hs1 : W.st s0 = 1#5 := Classical.byContradiction fun c => by
    rw [(hW.off s0 c).2.2.1] at hok; exact absurd hok (by decide)
  have hsok := he.sok s0
  rw [hok] at hsok
  have hsg : (E s0).sign = true := by
    have h' := hsok.symm; simp only [aSOk, aSign, Bool.and_eq_true] at h'; exact h'.1.1.2
  have hc : eoff W E (u + 1) = eoff W E (s0 + 1) := by
    rw [show u + 1 = s0 + 1 + (u - s0) by omega]
    exact eoff_const W E (s0 + 1) (u - s0) (fun v a b => (inSign_ne (hrange v (by omega) (by omega))).1)
  have hs : eoff W E (s0 + 1) = eoff W E s0 ++ [mask (E s0)] := by
    rw [eoff_step]; simp [aIdle, hs1, presented, hsg]
  refine ⟨eoff W E s0, mask (E s0), by rw [hc, hs], ?_, hsacc⟩
  rw [hc, hs, sAccL_append] at hsacc
  have hn := nu_eoff hW he s0
  simp only [nuOf, hs1] at hn
  have : sAccL (List.foldl sgS (false, 0#6) (eoff W E s0)) [mask (E s0)] = [((mask (E s0)).bD, (mask (E s0)).cap)] := by
    rw [← hn]
    show sOut _ _ ++ [] = _
    simp only [sOut, List.append_nil]
    have : aSOk 1#5 (W.kv s0) (mask (E s0)) = true := by rw [hs1] at hsok; exact hsok.symm
    simp [this]
  rw [this, List.length_append] at hsacc
  simp at hsacc; omega

end G

section G2

variable {W1 W2 : SeqW} {kx1 kx2 : Nat → KInV} {lx1 lx2 : Nat → LInV} {D1 D2 : Sparkle.IP.PQC.Proof.CmdHist.SeqD}
  {E1 E2 : Nat → EIn} {sc1 sc2 : Nat → BitVec 6} {x1 x2 : Nat → DInV} {F1 F2 : FdS} {M1 M2 : MS}

/-- `WINPRE` DERIVED: equal external offers (`EPre`) and keys equal at the load phases with the same index
    (`KeyEq`) give equal windows, for two configurations with the feeder and memory-wiring conditions. -/
theorem winpre_of (h1 : SeqOK W1 kx1 lx1) (h2 : SeqOK W2 kx2 lx2) (e1 : SeqE W1 D1 E1 sc1)
    (e2 : SeqE W2 D2 E2 sc2) (f1 : DFeed W1 E1 x1 F1) (f2 : DFeed W2 E2 x2 F2) (m1 : MFeed W1 E1 kx1 F1 M1)
    (m2 : MFeed W2 E2 kx2 F2 M2) (q1 : ∀ t, kReq (KR kx1 t) = false → (kx1 t).dn = false)
    (q2 : ∀ t, kReq (KR kx2 t) = false → (kx2 t).dn = false) (B1 B2 : Nat) (hep : EPre W1 E1 W2 E2 B1 B2)
    (hk : KeyEq W1 kx1 W2 kx2 B1 B2) : WinPre W1 F1 W2 F2 B1 B2 := by
  intro k u1 u2 hu1 hu2
  obtain ⟨a4, a5, aB, P1, c1, hP1, ha1, hb1⟩ := eoff_entry h1 e1 f1 B1 k u1 hu1
  obtain ⟨b4, b5, bB, P2, c2, hP2, ha2, hb2⟩ := eoff_entry h2 e2 f2 B2 k u2 hu2
  obtain ⟨s1, d1, g1, w1⟩ := win_entry h1 e1 f1 m1 q1 u1 a4 a5
  obtain ⟨s2, d2, g2, w2⟩ := win_entry h2 e2 f2 m2 q2 u2 b4 b5
  have hL := eq_of_last (false, 0#6) _ _ P1 P2 c1 c2 k (hep (u1 + 1) (u2 + 1) (by omega) (by omega)) hP1 hP2
    ha1 hb1 ha2 hb2
  rw [w1, w2, ← winSpec_nrm, hk k u1 u2 s1 d1 s2 d2 hu1 hu2 g1 g2, winSpec_nrm, hL]

/-- `DCMDPRE` FROM THE EXTERNAL OFFERS AND THE KEYS: `dcmdpre_feed` with `WinPre` derived (`winpre_of`). -/
theorem dcmdpre_mem (h1 : SeqOK W1 kx1 lx1) (h2 : SeqOK W2 kx2 lx2) (e1 : SeqE W1 D1 E1 sc1)
    (e2 : SeqE W2 D2 E2 sc2) (hd1 : DigOK W1 x1) (hd2 : DigOK W2 x2) (f1 : DFeed W1 E1 x1 F1)
    (f2 : DFeed W2 E2 x2 F2) (m1 : MFeed W1 E1 kx1 F1 M1) (m2 : MFeed W2 E2 kx2 F2 M2)
    (q1 : ∀ t, kReq (KR kx1 t) = false → (kx1 t).dn = false)
    (q2 : ∀ t, kReq (KR kx2 t) = false → (kx2 t).dn = false) (B1 B2 : Nat) (hep : EPre W1 E1 W2 E2 B1 B2)
    (hk : KeyEq W1 kx1 W2 kx2 B1 B2) : DCmdPre x1 x2 B1 B2 :=
  dcmdpre_feed h1 h2 e1 e2 hd1 hd2 f1 f2 B1 B2 hep (winpre_of h1 h2 e1 e2 f1 f2 m1 m2 q1 q2 B1 B2 hep hk)

end G2

end Sparkle.IP.PQC.Proof.MemWin

#print axioms Sparkle.IP.PQC.Proof.MemWin.ptr_lt
#print axioms Sparkle.IP.PQC.Proof.MemWin.sweep_end
#print axioms Sparkle.IP.PQC.Proof.MemWin.into1
#print axioms Sparkle.IP.PQC.Proof.MemWin.mq
#print axioms Sparkle.IP.PQC.Proof.MemWin.mem_entry
#print axioms Sparkle.IP.PQC.Proof.MemWin.rd_cnt
#print axioms Sparkle.IP.PQC.Proof.MemWin.rd_run
#print axioms Sparkle.IP.PQC.Proof.MemWin.addrR_ne
#print axioms Sparkle.IP.PQC.Proof.MemWin.g_rd_word
#print axioms Sparkle.IP.PQC.Proof.MemWin.win_entry
#print axioms Sparkle.IP.PQC.Proof.MemWin.eoff_entry
#print axioms Sparkle.IP.PQC.Proof.MemWin.winpre_of
#print axioms Sparkle.IP.PQC.Proof.MemWin.dcmdpre_mem
