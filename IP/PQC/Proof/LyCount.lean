/-
  IP.PQC.Proof.LyCount — the last-layer flag at `CP_L` as a COUNT of layer copy ends since the sign command
  (notes/pqc/shared-sponge.md, section 15.19, item 2).

  In the generated top the flag that chooses the transition out of `CP_L` (17) at a copy end is `lyR == 2`, with
  `lyR <~ cmdSign ? 0 : (isCP_L & cpEnd) ? lyR + 1 : lyR` (TopLyView). For ANY sequencer `W`:
  * `sgn W t` (a sign command accepted: `cSOk || cSNo`, i.e. the generated `cmdSign`), `cpl W t` (a copy end at
    `CP_L`: `st = 17 && cp`), and `lyc W t`: the NUMBER of copy ends at `CP_L` since the last accepted sign command
    (0 at reset and just after a sign command);
  * `LyOK W`: at every copy end at `CP_L`, `W.ly2 t = decide (lyc W t % 4 = 2)` — the condition a dedicated model's
    flag must satisfy (the count, read through the top's two-bit register: `lyc % 4 = 2` IS `lyR == 2`).
  PROVED:
  * `lyR_top`: in the top `lyR = BitVec.ofNat 2 (lyc (topW x) t)` at every cycle (the top-side counter invariant,
    from the kernel-`rfl` register line); `top_lyOK`: `LyOK (topW x)`;
  * `lyc_hist`: for any configuration with `SeqOK` + `SeqE`, `lyc W T` is a function `lyH` of the sequencer history
    `shist W D E T` (a sign command is an accepted event of the history; a copy end at `CP_L` is its transition out
    of 17);
  * `shist_eq17`: two configurations in `CP_L` at `c1` / `c2` with compatible histories and the same number of
    transitions out of `CP_L` before them have EQUAL histories (the abstract sequencer is in `CP_L` after the shorter
    history, so any further event is a transition out of `CP_L`);
  * THE CLOSED MODEL: `extC sp ext` feeds the dedicated model (DedModel) its own two-bit counter as `ly2` (the top's
    register line, run alongside the model by `clR`); `ded_lyOK`: `LyOK (WD sp (extC sp ext))`, for any `sp`, `ext`.
-/
import IP.PQC.Proof.BoutSplit
import IP.PQC.Proof.ExtChain
import IP.PQC.Proof.TopLyView

set_option linter.unusedVariables false

namespace Sparkle.IP.PQC.Proof.LyCount

open Sparkle.Core Sparkle.Core.Domain
open Sparkle.IP.PQC.Proof.SeqGen Sparkle.IP.PQC.Proof.CmdHist Sparkle.IP.PQC.Proof.ExtHist
open Sparkle.IP.PQC.Proof.BoutSplit
open Sparkle.IP.PQC.Proof.TopSeqView (stNext)
open Sparkle.IP.PQC.Proof.KeygenModel Sparkle.IP.PQC.Proof.KeygenSplit
open Sparkle.IP.PQC.Proof.LayerLink (LSt LInV)

/-! ## 1. The count -/

/-- A sign command accepted at `t` (the generated `cmdSign` = `cmdSignOk || cmdSignNo`). -/
def sgn (W : SeqW) (t : Nat) : Bool := W.cSOk t || W.cSNo t

/-- A copy end at `CP_L` at `t`. -/
def cpl (W : SeqW) (t : Nat) : Bool := (W.st t == 17#5) && W.cp t

/-- THE NUMBER OF COPY ENDS AT `CP_L` SINCE THE LAST ACCEPTED SIGN COMMAND (before `t`). -/
def lyc (W : SeqW) : Nat → Nat
  | 0 => 0
  | t + 1 => if sgn W t then 0 else if cpl W t then lyc W t + 1 else lyc W t

/-- THE CONDITION ON A SEQUENCER'S LAST-LAYER FLAG: at every copy end at `CP_L`, the flag is "the count since the
    sign command is 2", read through a two-bit register (`lyc % 4 = 2`, exactly the top's `lyR == 2`). -/
def LyOK (W : SeqW) : Prop := ∀ t, W.st t = 17#5 → W.cp t = true → W.ly2 t = decide (lyc W t % 4 = 2)

theorem ofNat2_succ (n : Nat) : BitVec.ofNat 2 (n + 1) = BitVec.ofNat 2 n + 1#2 := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_add, Nat.add_mod]

theorem ofNat2_beq (n : Nat) : (BitVec.ofNat 2 n == 2#2) = decide (n % 4 = 2) := by
  by_cases h : n % 4 = 2
  · have : BitVec.ofNat 2 n = 2#2 := BitVec.eq_of_toNat_eq (by simp [h])
    simp [this, h]
  · have : BitVec.ofNat 2 n ≠ 2#2 := fun e => h (by have := congrArg BitVec.toNat e; simpa using this)
    simp [this, h]

/-! ## 2. The top: `lyR` is the count -/

section Top
open Sparkle.Core.Signal
open Sparkle.IP.PQC.Proof.SpArbiterTop Sparkle.IP.PQC.Proof.SpArbiterTopArb
open Sparkle.IP.PQC.Proof.SpArbiterBridge (nextOf)
open Sparkle.IP.PQC.Proof.TopSeqView (tSeq sq_comb)
open Sparkle.IP.PQC.Proof.TopLyView (ly_run)

variable {dom : DomainConfig}

theorem top_sgn (x : TIn dom) (t : Nat) : sgn (topW x) t = (tSeq x).cmdSign.val t := by
  have c := sq_comb x (Signal.loop (nextOf (tI x) (tB x))) t
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hok, hno, -⟩ := c
  show ((tSeq x).cmdSignOk.val t || (tSeq x).cmdSignNo.val t) = _
  rw [hno, hok]
  cases (tSeq x).cmdSign.val t <;> cases (tSeq x).keyValidR.val t <;> cases x.loadEn.val t <;> rfl

/-- THE TOP-SIDE COUNTER INVARIANT: the top's `lyR` is the number, mod 4, of the copy ends at `CP_L` since the last
    accepted sign command. -/
theorem lyR_top (x : TIn dom) : ∀ t, (tSeq x).lyR.val t = BitVec.ofNat 2 (lyc (topW x) t)
  | 0 => (ly_run x 0).1
  | t + 1 => by
    rw [(ly_run x t).2, ← top_sgn, lyR_top x t]
    show _ = BitVec.ofNat 2 (if sgn (topW x) t then 0 else if cpl (topW x) t then lyc (topW x) t + 1 else
      lyc (topW x) t)
    cases sgn (topW x) t
    · show (if (((tSeq x).stR.val t == 17#5) && (tSeq x).cpEnd.val t) = true then _ else _) =
        BitVec.ofNat 2 (if cpl (topW x) t = true then _ else _)
      change (if cpl (topW x) t = true then _ else _) = _
      cases cpl (topW x) t
      · rfl
      · simp only [↓reduceIte]; exact (ofNat2_succ _).symm
    · rfl

/-- The top satisfies `LyOK` (at every cycle, not only at copy ends). -/
theorem top_lyOK (x : TIn dom) : LyOK (topW x) := fun t _ _ => by
  show ((tSeq x).lyR.val t == 2#2) = _
  rw [lyR_top, ofNat2_beq]

end Top

/-! ## 3. The count is a function of the sequencer's history -/

/-- The count after one event: reset by an accepted sign command, plus one at a transition out of `CP_L`. -/
def lyE (n : Nat) (ev : SEv) : Nat :=
  if (match ev.cmd with | some c => c.sign || c.signNo | none => false) then 0 else
  if (match ev.tr with | some p => p.1 == 17#5 | none => false) then n + 1 else n

/-- The count read off a history. -/
def lyH (L : List SEv) : Nat := L.foldl lyE 0

theorem stNext17 (sw kd se df dfl fd cp ld lf l2 : Bool) :
    stNext 17#5 sw false false false false false kd se df dfl fd cp ld lf l2 false =
      (if cp && l2 then 18#5 else if cp then 14#5 else 17#5) := by
  cases cp <;> cases l2 <;> rfl

section G

variable {W : SeqW} {kx : Nat → KInV} {lx : Nat → LInV} {D : SeqD} {E : Nat → EIn} {sc : Nat → BitVec 6}

/-- In `CP_L` the state changes exactly at a copy end; the next state is `18` with the flag, `14` without. -/
theorem cp17 (h : SeqOK W kx lx) (t : Nat) (h17 : W.st t = 17#5) :
    W.st (t + 1) = (if W.cp t && W.ly2 t then 18#5 else if W.cp t then 14#5 else 17#5) := by
  rw [g_st_step h t (by rw [h17]; decide) (by rw [h17]; decide), h17, stNext17]

theorem cp17_iff (h : SeqOK W kx lx) (t : Nat) (h17 : W.st t = 17#5) : (W.st (t + 1) != W.st t) = W.cp t := by
  rw [cp17 h t h17, h17]
  cases W.cp t <;> cases W.ly2 t <;> decide

theorem sgn_idle (h : SeqOK W kx lx) (he : SeqE W D E sc) (t : Nat) (hs : sgn W t = true) :
    (aIdle (W.st t) && presented (E t)) = true := by
  have hi : W.st t = 1#5 := Classical.byContradiction fun c => by
    obtain ⟨-, -, o3, o4, -, -⟩ := h.off t c
    simp [sgn, o3, o4] at hs
  simp only [sgn, he.sok, he.sno, hi] at hs
  have hp : presented (E t) = true := by
    revert hs
    simp only [aSOk, aSNo, aSign, presented]
    cases (E t).clr <;> cases (E t).kg <;> cases (E t).sign <;> cases (E t).ld <;> cases (E t).mLd <;> simp
  simp [aIdle, hi, hp]

/-- THE COUNT IS A FUNCTION OF THE HISTORY: `lyc W T = lyH (shist W D E T)`. -/
theorem lyc_hist (h : SeqOK W kx lx) (he : SeqE W D E sc) : ∀ T, lyc W T = lyH (shist W D E T)
  | 0 => rfl
  | T + 1 => by
    unfold lyH
    rw [shist_succ, List.foldl_append, ← lyH, ← lyc_hist h he T]
    show (if sgn W T then 0 else if cpl W T then lyc W T + 1 else lyc W T) = _
    -- the event's two fields
    have hcmd : (match (sev W D E T).cmd with | some c => c.sign || c.signNo | none => false) = sgn W T := by
      simp only [sev]
      cases ha : accepted W T
      · have : sgn W T = false := by
          simp only [accepted, Bool.or_eq_false_iff] at ha; simp [sgn, ha.1.1.2, ha.1.2]
        simp [this]
      · simp [cmdAt, sgn]
    have htr : sgn W T = false →
        (match (sev W D E T).tr with | some p => p.1 == 17#5 | none => false) = cpl W T := by
      intro _
      have key : ∀ b : Bool, (match (if b then some (W.st T, W.st (T + 1)) else none) with
          | some p => p.1 == 17#5 | none => false) = (b && (W.st T == 17#5)) := by intro b; cases b <;> rfl
      simp only [sev]
      rw [key]
      by_cases h17 : W.st T = 17#5
      · rw [cp17_iff h T h17]; simp [cpl, h17]
      · have e : (W.st T == 17#5) = false := by simpa using h17
        simp [cpl, e]
    cases hs : sact W E T
    · -- no event: no sign command, no copy end at `CP_L`
      have s0 : sgn W T = false := by
        cases q : sgn W T
        · rfl
        · have := sgn_idle h he T q; simp [sact, this] at hs
      have c0 : cpl W T = false := by
        cases q : cpl W T
        · rfl
        · simp only [cpl, Bool.and_eq_true, beq_iff_eq] at q
          have := cp17_iff h T q.1; rw [q.2] at this
          simp [sact, this] at hs
      simp [s0, c0]
    · simp only [↓reduceIte, List.foldl_cons, List.foldl_nil]
      unfold lyE
      rw [hcmd]
      cases q : sgn W T
      · rw [htr q]
      · rfl

end G

/-! ## 4. Equal histories in `CP_L` -/

theorem vstep_det {a b1 b2 : AS} {ev : SEv} (s1 : VStep a ev b1) (s2 : VStep a ev b2) : b1 = b2 := by
  rcases s1 with ⟨h1, e1, p1, r1, rfl⟩ | ⟨h1, t1, n1, f1, r1, rfl⟩ <;>
    rcases s2 with ⟨h2, e2, p2, r2, rfl⟩ | ⟨h2, t2, n2, f2, r2, rfl⟩
  · have : some e1 = some e2 := by
      have := congrArg SEv.off (r1.symm.trans r2); simpa [idleEv] using this
    cases this; rfl
  · exact absurd h1 h2
  · exact absurd h2 h1
  · have := congrArg SEv.tr (r1.symm.trans r2)
    simp only [trEv, Option.some.injEq, Prod.mk.injEq, true_and] at this
    subst this; rfl

theorem vrun_det : ∀ {a : AS} {L : List SEv} {b1 b2 : AS}, VRun a L b1 → VRun a L b2 → b1 = b2 := by
  intro a L b1 b2 r1
  induction r1 generalizing b2 with
  | nil a => intro r2; cases r2; rfl
  | cons s1 _ ih =>
    intro r2
    cases r2 with
    | cons s2 r2' => cases vstep_det s1 s2; exact ih r2'

theorem vrun_split : ∀ {a : AS} {L M : List SEv} {c : AS}, VRun a (L ++ M) c → ∃ b, VRun a L b ∧ VRun b M c := by
  intro a L
  induction L generalizing a with
  | nil => intro M c r; exact ⟨a, VRun.nil a, r⟩
  | cons ev L ih =>
    intro M c r
    cases r with
    | cons s r' =>
      obtain ⟨b, h1, h2⟩ := ih r'
      exact ⟨b, VRun.cons s h1, h2⟩

theorem step17 {a b : AS} {ev : SEv} (s : VStep a ev b) (h : a.st = 17#5) : (outOfS 17#5 ev).isSome = true := by
  rcases s with ⟨h1, -⟩ | ⟨-, t, -, -, rfl, -⟩
  · rw [h] at h1; exact absurd h1 (by decide)
  · simp [outOfS, trEv, h]

section G2

variable {W1 W2 : SeqW} {kx1 kx2 : Nat → KInV} {lx1 lx2 : Nat → LInV} {D1 D2 : SeqD} {E1 E2 : Nat → EIn}
  {sc1 sc2 : Nat → BitVec 6}

theorem eq_of_pre17 {L1 L2 : List SEv} {b1 b2 : AS} (r1 : VRun as0 L1 b1) (r2 : VRun as0 L2 b2) (hb : b1.st = 17#5)
    (hp : L1 <+: L2) (hn : (L1.filterMap (outOfS 17#5)).length = (L2.filterMap (outOfS 17#5)).length) : L1 = L2 := by
  obtain ⟨M, rfl⟩ := hp
  cases M with
  | nil => simp
  | cons ev M =>
    exfalso
    obtain ⟨b, h1, h2⟩ := vrun_split r2
    cases vrun_det r1 h1
    cases h2 with
    | cons s _ =>
      have := step17 s hb
      cases e : outOfS 17#5 ev with
      | none => rw [e] at this; exact absurd this (by decide)
      | some p =>
        rw [List.filterMap_append, List.length_append, List.filterMap_cons_some e, List.length_cons] at hn
        omega

/-- EQUAL HISTORIES IN `CP_L`: two configurations in `CP_L` at `c1` / `c2` with compatible histories there and the same
    number of transitions out of `CP_L` before `c1` / `c2` have EQUAL histories at `c1` / `c2`. -/
theorem shist_eq17 (h1 : SeqOK W1 kx1 lx1) (he1 : SeqE W1 D1 E1 sc1) (h2 : SeqOK W2 kx2 lx2)
    (he2 : SeqE W2 D2 E2 sc2) {c1 c2 : Nat} (s1 : W1.st c1 = 17#5) (s2 : W2.st c2 = 17#5)
    (hc : Compat (shist W1 D1 E1 c1) (shist W2 D2 E2 c2))
    (hn : (boutS 17#5 W1 c1).length = (boutS 17#5 W2 c2).length) :
    shist W1 D1 E1 c1 = shist W2 D2 E2 c2 := by
  rw [← boutS_of_shist 17#5 W1 D1 E1, ← boutS_of_shist 17#5 W2 D2 E2] at hn
  rcases hc with p | p
  · exact eq_of_pre17 (shist_vrun h1 he1 c1) (shist_vrun h2 he2 c2) s1 p hn
  · exact (eq_of_pre17 (shist_vrun h2 he2 c2) (shist_vrun h1 he1 c1) s2 p hn.symm).symm

end G2

/-! ## 5. The closed dedicated model: `ly2` from the model's own counter -/

section Closed
open Sparkle.IP.PQC.Proof.DedModel

variable {σ : Type}

/-- The top's `lyR` line, on the model's state and inputs. -/
def lyStepD (s : DSt σ) (i : DIn) (c : BitVec 2) : BitVec 2 :=
  if cSignD s i then 0#2 else if (s.st == 17#5 && i.cp) then c + 1#2 else c

/-- The model's inputs with the flag replaced. -/
def setLy (i : DIn) (b : Bool) : DIn := { i with ly2 := b }

/-- THE CLOSED RUN: the model and the two-bit counter side by side, the flag fed back as `counter == 2`. -/
def clR (sp : Sponge σ) (ext : Nat → DIn) : Nat → DSt σ × BitVec 2
  | 0 => (dS0 sp, 0#2)
  | t + 1 =>
    let p := clR sp ext t
    let i := setLy (ext t) (p.2 == 2#2)
    (dStep sp p.1 i, lyStepD p.1 i p.2)

/-- The model's external inputs with the flag from its own counter. -/
def extC (sp : Sponge σ) (ext : Nat → DIn) (t : Nat) : DIn := setLy (ext t) ((clR sp ext t).2 == 2#2)

theorem dR_extC (sp : Sponge σ) (ext : Nat → DIn) : ∀ t, dR sp (extC sp ext) t = (clR sp ext t).1
  | 0 => rfl
  | t + 1 => by
    rw [dR_succ, dR_extC sp ext t]; rfl

theorem lyc_extC (sp : Sponge σ) (ext : Nat → DIn) :
    ∀ t, BitVec.ofNat 2 (lyc (WD sp (extC sp ext)) t) = (clR sp ext t).2
  | 0 => rfl
  | t + 1 => by
    have hs : sgn (WD sp (extC sp ext)) t = cSignD (clR sp ext t).1 (extC sp ext t) := by
      show (cSOkD (dR sp (extC sp ext) t) (extC sp ext t) || cSNoD (dR sp (extC sp ext) t) (extC sp ext t)) = _
      rw [dR_extC]
      simp only [cSOkD, cSNoD]
      cases cSignD (clR sp ext t).1 (extC sp ext t) <;> cases (clR sp ext t).1.kv <;>
        cases (extC sp ext t).loadEn <;> rfl
    have hc : cpl (WD sp (extC sp ext)) t = ((clR sp ext t).1.st == 17#5 && (extC sp ext t).cp) := by
      show ((dR sp (extC sp ext) t).st == 17#5 && (extC sp ext t).cp) = _
      rw [dR_extC]
    show BitVec.ofNat 2 (if sgn (WD sp (extC sp ext)) t then 0 else if cpl (WD sp (extC sp ext)) t then
      lyc (WD sp (extC sp ext)) t + 1 else lyc (WD sp (extC sp ext)) t) = lyStepD (clR sp ext t).1 (extC sp ext t)
      (clR sp ext t).2
    rw [hs, hc, ← lyc_extC sp ext t]
    unfold lyStepD
    cases cSignD (clR sp ext t).1 (extC sp ext t)
    · cases ((clR sp ext t).1.st == 17#5 && (extC sp ext t).cp)
      · rfl
      · simp only [Bool.false_eq_true, ↓reduceIte]; exact ofNat2_succ _
    · rfl

/-- THE CLOSED MODEL SATISFIES `LyOK` (at every cycle): its flag is its own count since the sign command, read through
    the top's two-bit register line. -/
theorem ded_lyOK (sp : Sponge σ) (ext : Nat → DIn) : LyOK (WD sp (extC sp ext)) := fun t _ _ => by
  show ((clR sp ext t).2 == 2#2) = _
  rw [← lyc_extC, ofNat2_beq]

end Closed

end Sparkle.IP.PQC.Proof.LyCount

#print axioms Sparkle.IP.PQC.Proof.LyCount.lyR_top
#print axioms Sparkle.IP.PQC.Proof.LyCount.top_lyOK
#print axioms Sparkle.IP.PQC.Proof.LyCount.cp17
#print axioms Sparkle.IP.PQC.Proof.LyCount.lyc_hist
#print axioms Sparkle.IP.PQC.Proof.LyCount.vrun_det
#print axioms Sparkle.IP.PQC.Proof.LyCount.shist_eq17
#print axioms Sparkle.IP.PQC.Proof.LyCount.dR_extC
#print axioms Sparkle.IP.PQC.Proof.LyCount.lyc_extC
#print axioms Sparkle.IP.PQC.Proof.LyCount.ded_lyOK
