/-
  IP.PQC.Proof.TopMemFeed — the generated top satisfies the memory-wiring condition `MFeed` (MemWin), so its digest
  windows are derived (notes/pqc/shared-sponge.md, section 15.22).

  `topM x`: the top's `kphR`, `kdR`, `swR` (TopMemView, TopFdView). `top_mem_run`: the `kphR` / `swR` lines along the
  top's run. `top_mfeed`: `MFeed (topW x) (topE x) (kInAt (kI0 x)) (topF x) (topM x)`, from the generated lines of
  the eighth and ninth views: the pointer reset values and increments, the `RD` byte phase (`kph3` = `kphR == 3`, the
  segment ends 19 / 19 / 31, the step end at segment 2), the `bMem` write port in `RD` (`kdR` at `pP + 32` / `tP + 64`
  / `fP`), keygen's read address in `RD` (level 12 / 14 / 13, index 0, byte `cR[4:0]`), `kdR <~ kg.rdData`, the
  `mMem` write port (`IDLE` with `mLoadEn`: `loadData` at `mP`; `SWP`: 0 at `swR[6:0]`), `mP`'s line, `swR`'s line and
  `sweepEnd = (swR == 8191)`. `top_win_entry`: the top's window at an `LD_D` entry from its history up to the entry.
-/
import IP.PQC.Proof.TopMemView
import IP.PQC.Proof.TopDigFeed
import IP.PQC.Proof.MemWin

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Sparkle.IP.PQC.Proof.TopMemFeed

open Sparkle.Core Sparkle.Core.Domain Sparkle.Core.Signal
open Sparkle.IP.PQC.Proof.SpArbiterTopArb Sparkle.IP.PQC.Proof.SpArbiterTop
open Sparkle.IP.PQC.Proof.SpArbiterBridge (nextOf viewOf)
open Sparkle.IP.PQC.Proof.TopSeqView (sV tSeq loop_fixS seq_run sq_comb kI0)
open Sparkle.IP.PQC.Proof.TopSeqInv (st top_kdR)
open Sparkle.IP.PQC.Proof.TopFdView
open Sparkle.IP.PQC.Proof.TopMemView
open Sparkle.IP.PQC.Proof.TopDigFeed
open Sparkle.IP.PQC.Proof.SeqGen Sparkle.IP.PQC.Proof.ExtHist
open Sparkle.IP.PQC.Proof.DigFeed
open Sparkle.IP.PQC.Proof.MemWin
open Sparkle.IP.PQC.Proof.KeygenLink (KIn kU kState kInAt)
open Sparkle.IP.PQC.Proof.KeygenModel Sparkle.IP.PQC.Proof.KeygenSplit

noncomputable section

variable {dom : DomainConfig}

/-- The top's other memory-side signals. -/
def topM (x : TIn dom) : MS :=
  ⟨fun t => (tMv x).kphR.val t, fun t => (tFd x).kdR.val t, fun t => (tMv x).swR.val t⟩

/-- The `kphR` / `swR` lines along the top's run. -/
theorem top_mem_run (x : TIn dom) (t : Nat) :
    let V := tMv x
    V.kphR.val (t + 1) = (if V.changed.val t then 0#2 else
      if ((V.isRD.val t || V.isCP_F.val t) || V.isCP_L.val t) then V.kphR.val t + 1#2 else
      if V.isOUT.val t then (if V.outAcc.val t then 0#2 else if V.kph3.val t then V.kphR.val t else V.kphR.val t + 1#2)
      else V.kphR.val t) ∧
    V.swR.val (t + 1) = (if V.changed.val t then 0#13 else if V.isSWP.val t then V.swR.val t + 1#13 else V.swR.val t) := by
  intro V
  have l := loop_fixS x (t + 1)
  obtain ⟨r1, r2⟩ := mv_regs x (Signal.loop (nextOf (tI x) (tB x))) (t + 1)
  obtain ⟨n1, n2⟩ := mv_next x (Signal.loop (nextOf (tI x) (tB x))) t
  exact ⟨r1.trans ((congrArg slKph l).trans n1), r2.trans ((congrArg slSw l).trans n2)⟩

theorem mv_st (x : TIn dom) (t : Nat) : (tMv x).stR.val t = (topW x).st t := by
  rw [(mv_same x (Signal.loop (nextOf (tI x) (tB x)))).1, fd_st]

/-- The memory view's decode at a known state. -/
theorem mv_dec_at (x : TIn dom) (t : Nat) (s : BitVec 5) (h : (topW x).st t = s) :
    (tMv x).isSWP.val t = (s == 0#5) ∧ (tMv x).isRD.val t = (s == 4#5) ∧ (tMv x).isCP_F.val t = (s == 13#5) ∧
    (tMv x).isCP_L.val t = (s == 17#5) ∧ (tMv x).isOUT.val t = (s == 18#5) ∧
    (tMv x).kph3.val t = ((tMv x).kphR.val t == 3#2) ∧ (tMv x).sweepEnd.val t = ((tMv x).swR.val t == 8191#13) := by
  have d := mv_dec x (Signal.loop (nextOf (tI x) (tB x))) t
  simp only at d
  rw [mv_st x t, h] at d
  exact d

theorem mv_changed (x : TIn dom) (t : Nat) :
    (tMv x).changed.val t = !((topW x).st (t + 1) == (topW x).st t) := by
  rw [(mv_same x (Signal.loop (nextOf (tI x) (tB x)))).2.2.2.2.2.2.2.2.2.2.2.2.1, fd_changed]

theorem fd_kph3 (x : TIn dom) (t : Nat) : (tFd x).kph3.val t = ((topM x).kph t == 3#2) := by
  rw [← (mv_same x (Signal.loop (nextOf (tI x) (tB x)))).2.2.2.2.2.2.2.2.2.2.2.1]
  exact (mv_dec_at x t _ rfl).2.2.2.2.2.1

set_option maxHeartbeats 8000000 in
/-- THE GENERATED TOP SATISFIES THE MEMORY-WIRING CONDITION. -/
theorem top_mfeed (x : TIn dom) :
    MFeed (topW x) (Sparkle.IP.PQC.Proof.ExtChain.topE x) (kInAt (kI0 x)) (topF x) (topM x) := by
  have S := mv_same x (Signal.loop (nextOf (tI x) (tB x)))
  have l0 := loop_fixS x 0
  obtain ⟨-, -, -, -, f0, p0, t0, m0⟩ := fd_regs x (Signal.loop (nextOf (tI x) (tB x))) 0
  obtain ⟨-, sw0⟩ := mv_regs x (Signal.loop (nextOf (tI x) (tB x))) 0
  obtain ⟨i1, i2, i3, i4, i5⟩ := mv_init x (Signal.loop (nextOf (tI x) (tB x)))
  have hsw : ∀ t, (tFd x).swR.val t = (tMv x).swR.val t := fun t => by rw [S.2.2.2.1]
  -- the `RD` bookkeeping at a cycle in `RD`
  have rd : ∀ t, (topW x).st t = 4#5 →
      (tFd x).byteStep.val t = ((topM x).kph t == 3#2) ∧
      (tFd x).segLast.val t = ((tFd x).cR.val t == lvR ((tFd x).segR.val t)) ∧
      (tFd x).stEnd.val t = ((((topM x).kph t == 3#2) && ((tFd x).cR.val t == lvR ((tFd x).segR.val t))) &&
        ((tFd x).segR.val t == 2#3)) := by
    intro t h4
    obtain ⟨a0, a1, a4, a5, a6, a9, a12, a14⟩ := fd_dec_at x t _ h4
    obtain ⟨g1, g2, g3, g4, g5, -⟩ := fd_seg x (Signal.loop (nextOf (tI x) (tB x))) t
    have hbs : (tFd x).byteStep.val t = ((topM x).kph t == 3#2) := by
      rw [g3, a4, a5, a6, a9, a12, a14, fd_kph3]; simp
    have hsl : (tFd x).segLast.val t = ((tFd x).cR.val t == lvR ((tFd x).segR.val t)) := by
      rw [g1, g2, a4, a5, a6, a9, a12, a14]
      simp only [show (4#5 == 4#5) = true by decide, show (4#5 == 5#5) = false by decide,
        show (4#5 == 6#5) = false by decide, show (4#5 == 9#5) = false by decide,
        show (4#5 == 12#5) = false by decide, show (4#5 == 14#5) = false by decide,
        Bool.false_and, Bool.true_and, Bool.false_eq_true, ite_false]
      unfold lvR
      generalize (tFd x).segR.val t = s
      by_cases e0 : s = 0#3 <;> by_cases e1 : s = 1#3 <;> by_cases e2 : s = 2#3 <;> simp_all
    refine ⟨hbs, hsl, ?_⟩
    rw [g5, hbs, hsl, g4, a4, a5, a6, a9, a12, a14]
    simp only [show (4#5 == 4#5) = true by decide, show (4#5 == 5#5) = false by decide,
      show (4#5 == 6#5) = false by decide, show (4#5 == 9#5) = false by decide,
      show (4#5 == 12#5) = false by decide, show (4#5 == 14#5) = false by decide,
      Bool.false_and, Bool.true_and, Bool.or_false, Bool.false_or]
  refine ⟨?_, ?_, ?_, fun t => ?_, fun t => ?_, fun t h h4 => ?_, fun t h4 => ?_, fun t h4 h4' => ?_,
    fun t h4 => ?_, fun t h4 => ?_, fun t => ?_, fun t h1 => ?_, fun t h0 => ?_, fun t h0 h1 => ?_, ?_,
    fun t => ?_, fun t h0' => ?_⟩
  · show (tFd x).pP.val 0 = _; rw [p0, l0, i2]
  · show (tFd x).tP.val 0 = _; rw [t0, l0, i3]
  · show (tFd x).mP.val 0 = _; rw [m0, l0, i4]
  · -- `pP` steps by `inc20` or holds
    show (tFd x).pP.val (t + 1) = _ ∨ (tFd x).pP.val (t + 1) = _
    obtain ⟨-, -, -, -, -, p6, -, -⟩ := top_fd_run x t
    obtain ⟨-, -, -, -, -, n2, -, -⟩ := fd_ptr x (Signal.loop (nextOf (tI x) (tB x))) t
    rw [p6, n2]; unfold inc20
    cases (tFd x).pInc.val t
    · left; rfl
    · right; rfl
  · show (tFd x).tP.val (t + 1) = _ ∨ (tFd x).tP.val (t + 1) = _
    obtain ⟨-, -, -, -, -, -, p7, -⟩ := top_fd_run x t
    obtain ⟨-, -, -, -, -, -, n3, -⟩ := fd_ptr x (Signal.loop (nextOf (tI x) (tB x))) t
    rw [p7, n3]; unfold inc20
    cases (tFd x).tInc.val t
    · left; rfl
    · right; rfl
  · -- entering `RD`
    have hch : (tFd x).changed.val t = true := by
      rw [fd_changed, h4]
      have : ((4#5 : BitVec 5) == (topW x).st t) = false := beq_eq_false_iff_ne.mpr (Ne.symm h)
      rw [this]; rfl
    have hch' : (tMv x).changed.val t = true := by rw [S.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact hch
    obtain ⟨p1, p2, -⟩ := top_fd_run x t
    refine ⟨?_, ?_, ?_⟩
    · show (tFd x).segR.val (t + 1) = _; rw [p1, hch]; rfl
    · show (tFd x).cR.val (t + 1) = _; rw [p2, hch]; rfl
    · show (tMv x).kphR.val (t + 1) = _; rw [(top_mem_run x t).1, hch']; rfl
  · -- the step end in `RD`
    rw [top_se, (rd t h4).2.2]; rfl
  · -- staying in `RD`
    have hch : (tFd x).changed.val t = false := by rw [fd_changed, h4, h4']; decide
    have hch' : (tMv x).changed.val t = false := by rw [S.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact hch
    obtain ⟨b0, b4, -⟩ := mv_dec_at x t _ h4
    obtain ⟨hbs, hsl, -⟩ := rd t h4
    obtain ⟨p1, p2, -⟩ := top_fd_run x t
    refine ⟨?_, ?_, ?_⟩
    · show (tMv x).kphR.val (t + 1) = _
      rw [(top_mem_run x t).1, hch', b4]; simp; rfl
    · show (tFd x).cR.val (t + 1) = _
      rw [p2, hch, hbs, hsl]; simp only [Bool.false_eq_true, ite_false]; rfl
    · show (tFd x).segR.val (t + 1) = _
      rw [p1, hch, hbs, hsl]; simp only [Bool.false_eq_true, ite_false]
      cases ((topM x).kph t == 3#2) <;> simp <;> rfl
  · -- the `RD` writes and pointers
    obtain ⟨a0, a1, a4, a5, a6, a9, a12, a14⟩ := fd_dec_at x t _ h4
    obtain ⟨-, -, -, -, p5, p6, p7, -⟩ := top_fd_run x t
    obtain ⟨i1', i2', i3', -, n1, n2, n3, -⟩ := fd_ptr x (Signal.loop (nextOf (tI x) (tB x))) t
    obtain ⟨m1, m2, -⟩ := fd_mem x (Signal.loop (nextOf (tI x) (tB x))) t
    try simp only at i1' i2' i3' m1 m2
    rw [a4, a5, fd_kph3] at i1' i3'
    rw [a4, a5, a6, a14, fd_kph3] at i2'
    rw [a0, a4, a5, fd_kph3] at m1
    rw [a0, a5] at m2
    simp only [beq_self_eq_true, Bool.true_and, show (4#5 == 5#5) = false by decide,
      show (4#5 == 6#5) = false by decide, show (4#5 == 14#5) = false by decide, Bool.false_and,
      Bool.or_false, Bool.false_or, show (4#5 == 0#5) = false by decide, Bool.false_eq_true, ite_false] at i1' i2' i3' m1 m2
    refine ⟨?_, ?_, ?_, ?_⟩
    · show (tFd x).pP.val (t + 1) = _; rw [p6, n2, i2']; rfl
    · show (tFd x).tP.val (t + 1) = _; rw [p7, n3, i3']; rfl
    · show (tFd x).fP.val (t + 1) = _; rw [p5, n1, i1', inc32]; rfl
    · show (fun a => Signal.memState _ _ _ _ (t + 1) a) = _
      funext a
      rw [Signal.memState_succ]
      have hwa : bWAv (tFd x) t = addrRD ((tFd x).segR.val t) ((tFd x).fP.val t) ((tFd x).pP.val t)
          ((tFd x).tP.val t) := by
        unfold bWAv addrRD; rw [a0, a4]; rfl
      show (if (tFd x).bWE.val t && a == bWAv (tFd x) t then (tFd x).bWD.val t else _) =
        (if ((topM x).kph t == 3#2) = true then wr _ _ _ else _) a
      rw [hwa, m1, m2]
      cases ((topM x).kph t == 3#2) <;> simp [wr] <;> rfl
  · -- keygen's read address in `RD`
    have hrd : (tSeq x).isRD.val t = true := by
      rw [(sq_comb x (Signal.loop (nextOf (tI x) (tB x))) t).2.2.2.1]; show (st x t == 4#5) = true
      show ((topW x).st t == 4#5) = true; rw [h4]; rfl
    have es : (tFd x).segR.val t = (tSeq x).segR.val t := by rw [S.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
    have ec : (tFd x).cR.val t = (tSeq x).cR.val t := by rw [S.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2]
    refine ⟨?_, ?_, ?_⟩
    · show (if (tSeq x).isRD.val t = true then _ else _) = lvlR ((tFd x).segR.val t)
      simp only [hrd, ↓reduceIte]; rw [es]; rfl
    · show (if (tSeq x).isRD.val t = true then _ else _) = _
      simp only [hrd, ↓reduceIte]; rfl
    · show (if (tSeq x).isRD.val t = true then _ else _) = BitVec.extractLsb' 0 5 ((tFd x).cR.val t)
      simp only [hrd, ↓reduceIte]; rw [ec]; rfl
  · -- `kdR <~ kg.rdData`
    show (tFd x).kdR.val (t + 1) = _
    rw [S.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, (top_kdR x t).2, (Sparkle.IP.PQC.Proof.KeygenResult.k_outs (kI0 x) t).2,
      kR_top]
  · -- `IDLE`: the message byte
    obtain ⟨a0, a1, a4, a5, -⟩ := fd_dec_at x t _ h1
    obtain ⟨-, -, -, -, -, -, -, p8⟩ := top_fd_run x t
    obtain ⟨-, -, -, i4', -, -, -, n4⟩ := fd_ptr x (Signal.loop (nextOf (tI x) (tB x))) t
    try simp only at i4'
    rw [a1, a5] at i4'
    simp only [beq_self_eq_true, Bool.true_and, show (1#5 == 5#5) = false by decide, Bool.false_and,
      Bool.or_false] at i4'
    refine ⟨?_, ?_⟩
    · show (tFd x).mP.val (t + 1) = _; rw [p8, n4, i4']; rfl
    · show (fun a => Signal.memState _ _ _ _ (t + 1) a) = _
      funext a
      rw [Signal.memState_succ]
      have hwe : mWEv x (tFd x) t = x.mLoadEn.val t := by unfold mWEv; rw [a1, a0]; simp
      have hwa : mWAv (tFd x) t = 0#1 ++ (tFd x).mP.val t := by unfold mWAv; rw [a0]; rfl
      have hwd : mWDv x (tFd x) t = x.loadData.val t := by unfold mWDv; rw [a0]; rfl
      show (if mWEv x (tFd x) t && a == mWAv (tFd x) t then mWDv x (tFd x) t else _) =
        (if x.mLoadEn.val t = true then wr _ _ _ else _) a
      rw [hwe, hwa, hwd]
      cases x.mLoadEn.val t <;> simp [wr] <;> rfl
  · -- `SWP`: the clear
    obtain ⟨a0, a1, a4, a5, -⟩ := fd_dec_at x t _ h0
    obtain ⟨-, -, -, -, -, -, -, p8⟩ := top_fd_run x t
    obtain ⟨-, -, -, i4', -, -, -, n4⟩ := fd_ptr x (Signal.loop (nextOf (tI x) (tB x))) t
    try simp only at i4'
    rw [a1, a5] at i4'
    simp only [show (0#5 == 1#5) = false by decide, show (0#5 == 5#5) = false by decide, Bool.false_and,
      Bool.or_false] at i4'
    refine ⟨?_, ?_⟩
    · show (tFd x).mP.val (t + 1) = _; rw [p8, n4, i4']; rfl
    · show (fun a => Signal.memState _ _ _ _ (t + 1) a) = _
      funext a
      rw [Signal.memState_succ]
      have hwe : mWEv x (tFd x) t = true := by unfold mWEv; rw [a0]; simp
      have hwa : mWAv (tFd x) t = BitVec.extractLsb' 0 7 ((topM x).sw t) := by
        unfold mWAv; rw [a0, hsw]; rfl
      have hwd : mWDv x (tFd x) t = 0#8 := by unfold mWDv; rw [a0]; rfl
      show (if mWEv x (tFd x) t && a == mWAv (tFd x) t then mWDv x (tFd x) t else _) = wr _ _ _ a
      rw [hwe, hwa, hwd]
      simp [wr] <;> rfl
  · -- elsewhere
    obtain ⟨a0, a1, a4, a5, -⟩ := fd_dec_at x t _ rfl
    have b0 : ((topW x).st t == 0#5) = false := by simpa using h0
    have b1 : ((topW x).st t == 1#5) = false := by simpa using h1
    obtain ⟨-, -, -, -, -, -, -, p8⟩ := top_fd_run x t
    obtain ⟨-, -, -, i4', -, -, -, n4⟩ := fd_ptr x (Signal.loop (nextOf (tI x) (tB x))) t
    try simp only at i4'
    rw [a1, a5, b1] at i4'
    simp only [Bool.false_and, Bool.false_or] at i4'
    refine ⟨?_, ?_⟩
    · show (fun a => Signal.memState _ _ _ _ (t + 1) a) = _
      funext a
      rw [Signal.memState_succ]
      have hwe : mWEv x (tFd x) t = false := by unfold mWEv; rw [a1, a0, b0, b1]; simp
      show (if mWEv x (tFd x) t && _ then _ else _) = _
      rw [hwe]; rfl
    · show (tFd x).mP.val (t + 1) = _; rw [p8, n4, i4']; rfl
  · show (tMv x).swR.val 0 = _; rw [sw0, l0, i5]
  · show (tSeq x).sweepEnd.val t = ((tMv x).swR.val t == 8191#13)
    rw [← S.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact (mv_dec_at x t _ rfl).2.2.2.2.2.2
  · show (tMv x).swR.val (t + 1) = _
    rw [(top_mem_run x t).2, mv_changed]
    by_cases h0 : (topW x).st t = 0#5
    · rw [h0', h0]
      have := (mv_dec_at x t _ h0).1
      simp [this] <;> rfl
    · rw [h0']
      have : ((0#5 : BitVec 5) == (topW x).st t) = false := by
        cases e : ((0#5 : BitVec 5) == (topW x).st t)
        · rfl
        · exact absurd (by simpa using e) (Ne.symm h0)
      simp [this, h0]

/-- The abstract key history of the top is its `SignKey`. -/
theorem signkey_of_gkey (x : TIn dom) {u s0 d : Nat} (h : GKey (topW x) (kInAt (kI0 x)) u s0 d) :
    Sparkle.IP.PQC.Proof.TopSeqInv.SignKey x u s0 d := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := h
  exact ⟨a1, a2, a3, a4, a5, a6, by rw [Sparkle.IP.PQC.Proof.TopSeqInv.kg_done, ← kR_top]; exact a7,
    by rw [← kR_top]; exact a8, a9⟩

/-- THE TOP'S WINDOW AT AN `LD_D` ENTRY, from its history up to the entry: the key / PRF bytes are the kept words of
    keygen's state at `d` (`SignKey`: the last keygen completion before the sign start `s0`; `top_rd_read`), the
    message bytes the window of the external offers. Hypothesis: the sponge contract (keygen's port quiet,
    `top_kq`). -/
theorem top_win_entry (x : TIn dom) (busy : Nat → Bool)
    (F : BitVec 8 → BitVec 16 → List (BitVec 8 × Bool) → List (BitVec 8))
    (hS : (tArb (tInt x) busy F).S.OK)
    (hO : Sparkle.IP.PQC.Proof.ClientContract.SvcOrdered (tArb (tInt x) busy F).S)
    (t0 : Nat) (h4 : (topW x).st t0 = 4#5) (h5 : (topW x).st (t0 + 1) = 5#5) :
    ∃ s0 d, Sparkle.IP.PQC.Proof.TopSeqInv.SignKey x (t0 + 1) s0 d ∧
      winL (topF x) (t0 + 1) =
        winSpec (kState (kI0 x) d) (mwin (eoff (topW x) (Sparkle.IP.PQC.Proof.ExtChain.topE x) (t0 + 1))) := by
  obtain ⟨s0, d, hk, hw⟩ := win_entry (top_seqOK x) (Sparkle.IP.PQC.Proof.ExtChain.top_seqE x) (top_dfeed x)
    (top_mfeed x) (Sparkle.IP.PQC.Proof.TopSeqInv.top_kq x busy F hS hO) t0 h4 h5
  exact ⟨s0, d, signkey_of_gkey x hk, by rw [hw, kR_top]⟩

end

end Sparkle.IP.PQC.Proof.TopMemFeed

#print axioms Sparkle.IP.PQC.Proof.TopMemFeed.top_mem_run
#print axioms Sparkle.IP.PQC.Proof.TopMemFeed.top_mfeed
#print axioms Sparkle.IP.PQC.Proof.TopMemFeed.signkey_of_gkey
#print axioms Sparkle.IP.PQC.Proof.TopMemFeed.top_win_entry
