/-
  IP.PQC.Proof.ExtHist — the sequencer's internal history DERIVED from the agreement of EXTERNAL inputs
  (notes/pqc/shared-sponge.md, section 15.15).

  `SignHist.XHistPre` ASSUMED the agreement of a history containing internal events (accepted commands decided by the
  key / seed state, the sequencer's branches, the layer's commands and captures). Here:
  1. EXTERNAL INPUTS (`EIn`): the top-level command inputs with their data (`clr`, `kgStart`, `signStart`, `loadEn`
     with the seed byte, `bIn`), the message load (`mLoadEn` with its byte) and the sign settings (`bDig`, `hIn`,
     `nTIn`, `attemptCap`). Every one of them is read by the sequencer only while it is `IDLE` (the command lets, the
     seed / message loads and the settings latched at `cmdSign` are all gated by `idle`), so the EXTERNAL OFFER
     HISTORY `eoff W E T` is the list of the offers presented (`presented`) at the `IDLE` cycles before `T`, data
     masked by their own enables (`mask`; external fields only). `SeqE` is the wiring of the command lets, the seed
     counter `seedCntR` and the command data to those inputs (the generated lets: `top_seqE` from `sq_comb` and the
     kernel-`rfl` view TopExtView; `ded_seqE` for the concrete dedicated model, whose command inputs ARE its `DIn`).
  2. THE SEQUENCER'S HISTORY `shist` (per cycle with an offer or a state change: the offer, the ACCEPTED command with
     its data — decided by `keyValidR` and `seedCntR` —, the transition (from, to)) is a run of an abstract machine
     (`VRun`) over the state (`st`, `keyValidR`, `seedCntR`): at `IDLE` the step consumes the next offer; in the
     branch states `D_W` (8), `L_W` (16), `CP_L` (17) it consumes the next BRANCH OUTCOME (digest found / fail, layer
     done / fail, last layer or not); every other state has ONE successor (`fsucc`; `stNext_nidle`). `vrun_compat`:
     two runs from the same state whose offer lists and outcome lists are prefix-compatible are prefix-compatible
     (induction over the run, one stage per step). `shist_pre`: for two configurations with `SeqOK` + `SeqE`,
     prefix-compatible external offers (`EPre`) and branch outcomes (`BPre`) up to the bounds give prefix-compatible
     sequencer histories (`SHistPre`): keygen phase, sign starts, digest / FORS / copy / layer phases, retries and
     failures. `histpre_of_ext`: `HistPre` (the accepted command history of CmdHist) follows.
  3. STAGE ORDER. The history up to `T` uses only the outcomes before `T` (`bout W T`). For a layer run:
     `l16_hold`: while the layer is busy the sequencer stays in `L_W` up to and including the layer's first idle cycle
     `e`, so the history up to `e` does NOT contain the run's outcome; `layer_outcome_ext`: the result theorem
     (`top_layer_result_hist`, history up to the result cycles only) gives the same `done` / `fail`, hence the SAME
     TRANSITION out of `L_W`; `stage_append`: equal histories before the outcome extend to equal histories after it.
  4. `signpair_of_ext`: `SignPair` from `SHistPre` and `RunPair` (paired captures lie in layer runs with the same
     index: a statement about the layer's captures per run, not about the sequencer). `top_layer_chain_ext`,
     `top_layer_result_ext`: the top's layer against the dedicated configuration with `HistPre` + `SignPair` replaced
     by `EPre` + `BPre` + `RunPair`; `top_layer_chain_elive`: the same for the concrete model on the live sponge,
     driven by its external inputs.
  ASSUMED (unit level, stated precisely): `BPre` — the k-th branch outcomes agree: the digest's found / fail (the
  model leaves the digest free), the layer's done / fail (derived per run by `layer_outcome_ext`, the induction over
  all runs not closed here), the last-layer flag at a layer copy's end (`lyR == 2` in the top, free in the model);
  `RunPair`; the layer's command data `LCmdPre` (from the message / digest / FORS data path, free in the model).
-/
import IP.PQC.Proof.SignHist
import IP.PQC.Proof.TopExtView

set_option linter.unusedVariables false

namespace Sparkle.IP.PQC.Proof.ExtHist

open Sparkle.Core Sparkle.Core.Domain Sparkle.Core.Signal
open Sparkle.IP.PQC.Proof.SeqGen
open Sparkle.IP.PQC.Proof.CmdHist
open Sparkle.IP.PQC.Proof.TopSeqView (stNext)
open Sparkle.IP.PQC.Proof.KeygenModel Sparkle.IP.PQC.Proof.KeygenSplit
open Sparkle.IP.PQC.Proof.LayerLink (LSt LInV)
open Sparkle.IP.PQC.Proof.SpArbiter (acc acc_succ)
open Sparkle.IP.PQC.Proof.SignHist (filterMap_acc prefix_filterMap eq_of_pre_last' nsign_succ nsign_key)

/-! ## 1. External inputs and their wiring -/

/-- The external inputs of one cycle (see the header). -/
structure EIn where
  clr : Bool
  kg : Bool
  sign : Bool
  ld : Bool
  ldD : BitVec 8
  bI : BitVec 4
  mLd : Bool
  mB : BitVec 8
  bD : BitVec 5
  h : BitVec 5
  nT : BitVec 5
  cap : BitVec 33

/-- Something is presented. -/
def presented (e : EIn) : Bool := e.clr || e.kg || e.sign || e.ld || e.mLd

/-- The offer as recorded: each datum masked by its own enable (external fields only). -/
def mask (e : EIn) : EIn :=
  ⟨e.clr, e.kg, e.sign, e.ld, if e.ld then e.ldD else 0#8, if e.kg then e.bI else 0#4, e.mLd,
   if e.mLd then e.mB else 0#8, if e.sign then e.bD else 0#5, if e.sign then e.h else 0#5,
   if e.sign then e.nT else 0#5, if e.sign then e.cap else 0#33⟩

/-- The generated command lets as functions of the state, `keyValidR`, `seedCntR` and the external inputs. -/
def aIdle (st : BitVec 5) : Bool := st == 1#5
def aClr (st : BitVec 5) (e : EIn) : Bool := aIdle st && e.clr
def aKgAny (st : BitVec 5) (e : EIn) : Bool := (aIdle st && !aClr st e) && e.kg
def aKg (st : BitVec 5) (sc : BitVec 6) (e : EIn) : Bool := (aKgAny st e && (sc == 32#6)) && !e.ld
def aKNo (st : BitVec 5) (sc : BitVec 6) (e : EIn) : Bool := aKgAny st e && !aKg st sc e
def aSign (st : BitVec 5) (e : EIn) : Bool := ((aIdle st && !aClr st e) && !aKgAny st e) && e.sign
def aSOk (st : BitVec 5) (kv : Bool) (e : EIn) : Bool := (aSign st e && kv) && !e.ld
def aSNo (st : BitVec 5) (kv : Bool) (e : EIn) : Bool := aSign st e && !aSOk st kv e
def aLd (st : BitVec 5) (e : EIn) : Bool := aIdle st && e.ld
/-- The generated `seedCntR` line. -/
def scNext (st : BitVec 5) (sc : BitVec 6) (e : EIn) : BitVec 6 :=
  if (aClr st e || aKgAny st e) then 0#6 else if (aLd st e && !(sc == 32#6)) then sc + 1#6 else sc

/-- THE EXTERNAL WIRING of a sequencer `W` (command data `D`, seed counter `sc`) to its external inputs `E`. -/
structure SeqE (W : SeqW) (D : SeqD) (E : Nat → EIn) (sc : Nat → BitVec 6) : Prop where
  clr : ∀ t, W.cClr t = aClr (W.st t) (E t)
  kg : ∀ t, W.cKg t = aKg (W.st t) (sc t) (E t)
  kno : ∀ t, W.cKNo t = aKNo (W.st t) (sc t) (E t)
  sok : ∀ t, W.cSOk t = aSOk (W.st t) (W.kv t) (E t)
  sno : ∀ t, W.cSNo t = aSNo (W.st t) (W.kv t) (E t)
  ld : ∀ t, W.ld t = aLd (W.st t) (E t)
  sc0 : sc 0 = 0#6
  scs : ∀ t, sc (t + 1) = scNext (W.st t) (sc t) (E t)
  dld : ∀ t, D.ldD t = (E t).ldD
  dbi : ∀ t, D.bI t = (E t).bI

/-- THE EXTERNAL OFFER HISTORY before `T`: the masked offers presented at the `IDLE` cycles. -/
def eoff (W : SeqW) (E : Nat → EIn) (T : Nat) : List EIn :=
  acc (fun t => aIdle (W.st t) && presented (E t)) (fun t => mask (E t)) 0 T

/-! ## 2. The sequencer's history and the abstract machine -/

/-- One event of the sequencer's history. -/
structure SEv where
  off : Option EIn
  cmd : Option Cmd
  tr : Option (BitVec 5 × BitVec 5)

/-- Something happens at `t`: an offer at `IDLE` or a state change. -/
def sact (W : SeqW) (E : Nat → EIn) (t : Nat) : Bool :=
  (aIdle (W.st t) && presented (E t)) || (W.st (t + 1) != W.st t)

/-- The event at `t`. -/
def sev (W : SeqW) (D : SeqD) (E : Nat → EIn) (t : Nat) : SEv :=
  ⟨if (aIdle (W.st t) && presented (E t)) then some (mask (E t)) else none,
   if accepted W t then some (cmdAt W D t) else none,
   if (W.st (t + 1) != W.st t) then some (W.st t, W.st (t + 1)) else none⟩

/-- THE SEQUENCER'S HISTORY before `T`. -/
def shist (W : SeqW) (D : SeqD) (E : Nat → EIn) (T : Nat) : List SEv := acc (sact W E) (sev W D E) 0 T

/-- The branch states: `D_W` (digest found / fail), `L_W` (layer done / fail), `CP_L` (last layer or not). -/
def branch (s : BitVec 5) : Bool := s == 8#5 || s == 16#5 || s == 17#5

/-- The one successor of every other state (`stNext_nidle`). -/
def fsucc (s : BitVec 5) : BitVec 5 :=
  if s == 0#5 then 1#5 else if s == 2#5 then 3#5 else if s == 3#5 then 1#5 else if s == 4#5 then 5#5 else
  if s == 5#5 then 6#5 else if s == 6#5 then 7#5 else if s == 7#5 then 8#5 else if s == 9#5 then 10#5 else
  if s == 10#5 then 11#5 else if s == 11#5 then 12#5 else if s == 12#5 then 13#5 else if s == 13#5 then 14#5 else
  if s == 14#5 then 15#5 else if s == 15#5 then 16#5 else if s == 18#5 then 0#5 else if s == 19#5 then 0#5 else s

/-- The branch outcomes before `T`: the transitions out of a branch state. -/
def bout (W : SeqW) (T : Nat) : List (BitVec 5 × BitVec 5) :=
  acc (fun t => branch (W.st t) && (W.st (t + 1) != W.st t)) (fun t => (W.st t, W.st (t + 1))) 0 T

/-- The outcome recorded by an event. -/
def outOf (ev : SEv) : Option (BitVec 5 × BitVec 5) :=
  match ev.tr with
  | some p => if branch p.1 then some p else none
  | none => none

/-- The abstract state: sequencer state, `keyValidR`, `seedCntR`. -/
structure AS where
  st : BitVec 5
  kv : Bool
  sc : BitVec 6

def as0 : AS := ⟨0#5, false, 0#6⟩

def aAcc (a : AS) (e : EIn) : Bool :=
  aClr a.st e || aLd a.st e || aKg a.st a.sc e || aSOk a.st a.kv e || aSNo a.st a.kv e || aKNo a.st a.sc e

def aCmd (a : AS) (e : EIn) : Cmd :=
  ⟨aClr a.st e, aLd a.st e, (if aLd a.st e then e.ldD else 0#8), aKg a.st a.sc e,
   (if aKg a.st a.sc e then e.bI else 0#4), aSOk a.st a.kv e, aSNo a.st a.kv e, aKNo a.st a.sc e⟩

/-- `stNext` at `IDLE` (`stNext_idle`). -/
def idleTgt (c k so sn kn : Bool) : BitVec 5 :=
  if c then 0#5 else if k then 2#5 else if so then 4#5 else if sn then 19#5 else if kn then 19#5 else 1#5

def aTgt (a : AS) (e : EIn) : BitVec 5 :=
  idleTgt (aClr a.st e) (aKg a.st a.sc e) (aSOk a.st a.kv e) (aSNo a.st a.kv e) (aKNo a.st a.sc e)

/-- The event of an `IDLE` step consuming the offer `e`. -/
def idleEv (a : AS) (e : EIn) : SEv :=
  ⟨some e, if aAcc a e then some (aCmd a e) else none, if (aTgt a e != a.st) then some (a.st, aTgt a e) else none⟩

def idleNext (a : AS) (e : EIn) : AS :=
  ⟨aTgt a e, (if aClr a.st e then false else if aLd a.st e then false else if aKg a.st a.sc e then false else a.kv),
   scNext a.st a.sc e⟩

def trEv (s t : BitVec 5) : SEv := ⟨none, none, some (s, t)⟩

def trNext (a : AS) (t : BitVec 5) : AS := ⟨t, (if a.st == 3#5 then true else a.kv), a.sc⟩

/-- ONE STEP OF THE ABSTRACT SEQUENCER: at `IDLE` an offer is consumed; elsewhere a transition, to the one successor
    unless the state is a branch state. -/
def VStep (a : AS) (ev : SEv) (b : AS) : Prop :=
  (a.st = 1#5 ∧ ∃ e, presented e = true ∧ ev = idleEv a e ∧ b = idleNext a e) ∨
  (a.st ≠ 1#5 ∧ ∃ t, t ≠ a.st ∧ (branch a.st = false → t = fsucc a.st) ∧ ev = trEv a.st t ∧ b = trNext a t)

/-- A run of the abstract sequencer. -/
inductive VRun : AS → List SEv → AS → Prop
  | nil (a : AS) : VRun a [] a
  | cons {a b c : AS} {ev : SEv} {L : List SEv} : VStep a ev b → VRun b L c → VRun a (ev :: L) c

theorem vrun_snoc : ∀ {a : AS} {L : List SEv} {b : AS}, VRun a L b → ∀ {ev : SEv} {c : AS}, VStep b ev c →
    VRun a (L ++ [ev]) c := by
  intro a L b h
  induction h with
  | nil a => intro ev c s; exact VRun.cons s (VRun.nil c)
  | cons s r ih => intro ev c s'; exact VRun.cons s (ih s')

/-- Prefix-compatible lists. -/
def Compat {α : Type} (l1 l2 : List α) : Prop := l1 <+: l2 ∨ l2 <+: l1

theorem compat_cons {α : Type} {a b : α} {l1 l2 : List α} (h : Compat (a :: l1) (b :: l2)) : a = b ∧ Compat l1 l2 := by
  rcases h with ⟨r, hr⟩ | ⟨r, hr⟩
  · simp only [List.cons_append, List.cons.injEq] at hr; exact ⟨hr.1, Or.inl ⟨r, hr.2⟩⟩
  · simp only [List.cons_append, List.cons.injEq] at hr; exact ⟨hr.1.symm, Or.inr ⟨r, hr.2⟩⟩

theorem compat_cons' {α : Type} (a : α) {l1 l2 : List α} (h : Compat l1 l2) : Compat (a :: l1) (a :: l2) := by
  rcases h with ⟨r, hr⟩ | ⟨r, hr⟩
  · exact Or.inl ⟨r, by rw [List.cons_append, hr]⟩
  · exact Or.inr ⟨r, by rw [List.cons_append, hr]⟩

theorem branch_one : branch 1#5 = false := by decide

theorem fm_some {α β : Type} (g : α → Option β) (x : α) (L : List α) (b : β) (h : g x = some b) :
    (x :: L).filterMap g = b :: L.filterMap g := by simp [h]

theorem fm_none {α β : Type} (g : α → Option β) (x : α) (L : List α) (h : g x = none) :
    (x :: L).filterMap g = L.filterMap g := by simp [h]

theorem outOf_idle (a : AS) (e : EIn) (h : a.st = 1#5) : outOf (idleEv a e) = none := by
  unfold outOf idleEv
  cases (aTgt a e != a.st) <;> simp [h, branch_one]

theorem outOf_tr (s t : BitVec 5) : outOf (trEv s t) = if branch s then some (s, t) else none := rfl

/-- ONE STAGE: two steps from the same state with compatible offer and outcome lists are the same step. -/
theorem step_det {a b1 b2 : AS} {ev1 ev2 : SEv} {L1 L2 : List SEv} (s1 : VStep a ev1 b1) (s2 : VStep a ev2 b2)
    (ho : Compat ((ev1 :: L1).filterMap SEv.off) ((ev2 :: L2).filterMap SEv.off))
    (hb : Compat ((ev1 :: L1).filterMap outOf) ((ev2 :: L2).filterMap outOf)) :
    ev1 = ev2 ∧ b1 = b2 ∧ Compat (L1.filterMap SEv.off) (L2.filterMap SEv.off) ∧
      Compat (L1.filterMap outOf) (L2.filterMap outOf) := by
  rcases s1 with ⟨h1, e1, p1, rfl, rfl⟩ | ⟨h1, t1, n1, f1, rfl, rfl⟩ <;>
    rcases s2 with ⟨h2, e2, p2, rfl, rfl⟩ | ⟨h2, t2, n2, f2, rfl, rfl⟩
  · rw [fm_some SEv.off (idleEv a e1) L1 e1 rfl, fm_some SEv.off (idleEv a e2) L2 e2 rfl] at ho
    rw [fm_none outOf _ L1 (outOf_idle a e1 h1), fm_none outOf _ L2 (outOf_idle a e2 h2)] at hb
    obtain ⟨rfl, ho'⟩ := compat_cons ho
    exact ⟨rfl, rfl, ho', hb⟩
  · exact absurd h1 h2
  · exact absurd h2 h1
  · rw [fm_none SEv.off (trEv a.st t1) L1 rfl, fm_none SEv.off (trEv a.st t2) L2 rfl] at ho
    cases hbr : branch a.st
    · rw [fm_none outOf (trEv a.st t1) L1 (by rw [outOf_tr, hbr]; rfl),
        fm_none outOf (trEv a.st t2) L2 (by rw [outOf_tr, hbr]; rfl)] at hb
      rw [f1 hbr, f2 hbr]
      exact ⟨rfl, rfl, ho, hb⟩
    · rw [List.filterMap_cons_some (h := by rw [outOf_tr, hbr]; rfl),
        List.filterMap_cons_some (h := by rw [outOf_tr, hbr]; rfl)] at hb
      obtain ⟨e, hb'⟩ := compat_cons hb
      have : t1 = t2 := (Prod.mk.inj e).2
      subst this
      exact ⟨rfl, rfl, ho, hb'⟩

/-- RUNS WITH COMPATIBLE INPUTS ARE COMPATIBLE: two runs of the abstract sequencer from the same state whose offer
    lists and branch outcome lists are prefix-compatible are prefix-compatible (induction over the stages). -/
theorem vrun_compat : ∀ {a : AS} {L1 : List SEv} {b1 : AS}, VRun a L1 b1 → ∀ {L2 : List SEv} {b2 : AS},
    VRun a L2 b2 → Compat (L1.filterMap SEv.off) (L2.filterMap SEv.off) →
    Compat (L1.filterMap outOf) (L2.filterMap outOf) → Compat L1 L2 := by
  intro a L1 b1 h1
  induction h1 with
  | nil a => intro L2 b2 _ _ _; exact Or.inl (List.nil_prefix)
  | cons s1 r1 ih =>
    intro L2 b2 h2 ho hb
    cases h2 with
    | nil => exact Or.inr List.nil_prefix
    | cons s2 r2 =>
      obtain ⟨rfl, rfl, ho', hb'⟩ := step_det s1 s2 ho hb
      exact compat_cons' _ (ih r2 ho' hb')

/-! ## `stNext` facts -/

theorem stNext_idle (sw c k so sn kn kd se df dfl fd cp ld lf l2 : Bool) :
    stNext 1#5 sw c k so sn kn kd se df dfl fd cp ld lf l2 false = idleTgt c k so sn kn := by
  cases c <;> cases k <;> cases so <;> cases sn <;> cases kn <;> rfl

theorem stNext3 (sw kd se df dfl fd cp ld lf l2 : Bool) :
    stNext 3#5 sw false false false false false kd se df dfl fd cp ld lf l2 false = (if kd then 1#5 else 3#5) := by
  cases kd <;> rfl

/-- The outcome of `L_W`. -/
def out16 (d f : Bool) : BitVec 5 := if d then 17#5 else if f then 19#5 else 16#5

theorem stNext16 (sw kd se df dfl fd cp l2 d f : Bool) :
    stNext 16#5 sw false false false false false kd se df dfl fd cp d f l2 false = out16 d f := by
  cases d <;> cases f <;> rfl

/-- The two facts about `stNext` outside the command lets, for every state (kernel evaluation over the 32 states and
    the eleven remaining inputs): outside `IDLE` and the branch states the state has ONE successor (`fsucc`); `L_W`
    is entered only from `L_S`. -/
theorem nidle_key : ∀ n : Fin 32, ∀ sw kd se df dfl fd cp ld lf l2 dl : Bool,
    ((BitVec.ofFin n ≠ 1#5 → (BitVec.ofFin n ≠ 18#5 → dl = false) → branch (BitVec.ofFin n) = false →
      (stNext (BitVec.ofFin n) sw false false false false false kd se df dfl fd cp ld lf l2 dl = BitVec.ofFin n ∨
       stNext (BitVec.ofFin n) sw false false false false false kd se df dfl fd cp ld lf l2 dl = fsucc (BitVec.ofFin n))) ∧
    (stNext (BitVec.ofFin n) sw false false false false false kd se df dfl fd cp ld lf l2 dl = 16#5 →
      BitVec.ofFin n = 15#5 ∨ BitVec.ofFin n = 16#5)) := by
  decide +kernel

/-- OUTSIDE `IDLE` AND THE BRANCH STATES A STATE HAS ONE SUCCESSOR. -/
theorem stNext_nidle (s : BitVec 5) (sw kd se df dfl fd cp ld lf l2 dl : Bool) (h1 : s ≠ 1#5)
    (hdl : s ≠ 18#5 → dl = false) (hb : branch s = false) :
    stNext s sw false false false false false kd se df dfl fd cp ld lf l2 dl = s ∨
    stNext s sw false false false false false kd se df dfl fd cp ld lf l2 dl = fsucc s :=
  (nidle_key s.toFin sw kd se df dfl fd cp ld lf l2 dl).1 h1 hdl hb

/-- `L_W` is entered only from `L_S` (no command let). -/
theorem stNext_16_in (s : BitVec 5) (sw kd se df dfl fd cp ld lf l2 dl : Bool)
    (h : stNext s sw false false false false false kd se df dfl fd cp ld lf l2 dl = 16#5) : s = 15#5 ∨ s = 16#5 :=
  (nidle_key s.toFin sw kd se df dfl fd cp ld lf l2 dl).2 h

theorem idleTgt_ne16 (c k so sn kn : Bool) : idleTgt c k so sn kn ≠ 16#5 := by
  cases c <;> cases k <;> cases so <;> cases sn <;> cases kn <;> decide

/-! ## Each configuration's history is a run of the abstract sequencer -/

section G

variable {W : SeqW} {kx : Nat → KInV} {lx : Nat → LInV} {D : SeqD} {E : Nat → EIn} {sc : Nat → BitVec 6}

/-- The abstract state of a configuration at `t`. -/
def aOf (W : SeqW) (sc : Nat → BitVec 6) (t : Nat) : AS := ⟨W.st t, W.kv t, sc t⟩

theorem not_presented {e : EIn} (h : presented e = false) :
    e.clr = false ∧ e.kg = false ∧ e.sign = false ∧ e.ld = false ∧ e.mLd = false := by
  simp only [presented, Bool.or_eq_false_iff] at h
  exact ⟨h.1.1.1.1, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩

theorem cmd_mask (st : BitVec 5) (kv : Bool) (sc : BitVec 6) (e : EIn) :
    aCmd ⟨st, kv, sc⟩ (mask e) =
      ⟨aClr st e, aLd st e, (if aLd st e then e.ldD else 0#8), aKg st sc e, (if aKg st sc e then e.bI else 0#4),
       aSOk st kv e, aSNo st kv e, aKNo st sc e⟩ := by
  simp only [aCmd, mask, aLd, aKg, aKgAny, aClr, aSOk, aSNo, aSign, aKNo]
  congr 1
  · by_cases hl : e.ld = true <;> simp [hl]
  · by_cases hk : e.kg = true <;> simp [hk]

/-- ONE CYCLE: an event is one step of the abstract sequencer; a cycle without event leaves its state. -/
theorem sstep (h : SeqOK W kx lx) (he : SeqE W D E sc) (t : Nat) :
    (sact W E t = true → VStep (aOf W sc t) (sev W D E t) (aOf W sc (t + 1))) ∧
    (sact W E t = false → aOf W sc (t + 1) = aOf W sc t) := by
  have hst := h.step t
  have hkv := h.kvs t
  have hsc := he.scs t
  rw [he.clr, he.kg, he.sok, he.sno, he.kno] at hst
  rw [he.clr, he.ld, he.kg] at hkv
  by_cases hs1 : W.st t = 1#5
  · -- IDLE
    rw [hs1, h.dlo t (by rw [hs1]; decide), stNext_idle] at hst
    have hkv' : W.kv (t + 1) = (if aClr 1#5 (E t) then false else if aLd 1#5 (E t) then false else
        if aKg 1#5 (sc t) (E t) then false else W.kv t) := by
      rw [hkv, hs1]; cases aClr 1#5 (E t) <;> cases aLd 1#5 (E t) <;> cases aKg 1#5 (sc t) (E t) <;> rfl
    rw [hs1] at hsc
    cases hp : presented (E t)
    · obtain ⟨c1, c2, c3, c4, c5⟩ := not_presented hp
      have a1 : aClr 1#5 (E t) = false := by simp [aClr, c1]
      have a2 : aKgAny 1#5 (E t) = false := by simp [aKgAny, c2]
      have a3 : aKg 1#5 (sc t) (E t) = false := by simp [aKg, a2]
      have a4 : aSOk 1#5 (W.kv t) (E t) = false := by simp [aSOk, aSign, c3]
      have a5 : aSNo 1#5 (W.kv t) (E t) = false := by simp [aSNo, aSign, c3]
      have a6 : aKNo 1#5 (sc t) (E t) = false := by simp [aKNo, a2]
      have a7 : aLd 1#5 (E t) = false := by simp [aLd, c4]
      have e1 : W.st (t + 1) = 1#5 := by rw [hst, a1, a3, a4, a5, a6]; rfl
      have e2 : W.kv (t + 1) = W.kv t := by rw [hkv', a1, a7, a3]; rfl
      have e3 : sc (t + 1) = sc t := by rw [hsc, scNext, a1, a2, a7]; rfl
      refine ⟨fun hs => ?_, fun _ => ?_⟩
      · simp [sact, hp, e1, hs1] at hs
      · simp only [aOf, e1, e2, e3, hs1]
    · refine ⟨fun _ => Or.inl ⟨by simp [aOf, hs1], mask (E t), hp, ?_, ?_⟩, fun hs => ?_⟩
      · have hi : (aIdle (W.st t) && presented (E t)) = true := by simp [aIdle, hs1, hp]
        have hacc : accepted W t = aAcc (aOf W sc t) (mask (E t)) := by
          simp only [accepted, aAcc, aOf, he.clr, he.ld, he.kg, he.sok, he.sno, he.kno, hs1]; rfl
        have hcmd : cmdAt W D t = aCmd (aOf W sc t) (mask (E t)) := by
          simp only [aOf, hs1]
          rw [cmd_mask]
          simp only [cmdAt, he.clr, he.ld, he.kg, he.sok, he.sno, he.kno, he.dld, he.dbi, hs1]
        have htg : W.st (t + 1) = aTgt (aOf W sc t) (mask (E t)) := by rw [hst]; simp only [aTgt, aOf, hs1]; rfl
        simp only [sev, idleEv, hi, ↓reduceIte, hacc, hcmd, htg]
        simp only [aOf, hs1]
      · simp only [aOf, idleNext, hst, hkv', hsc, hs1]
        try rfl
      · simp [sact, aIdle, hs1, hp] at hs
  · -- not IDLE
    obtain ⟨o1, o2, o3, o4, o5, o6⟩ := h.off t hs1
    have hi : aIdle (W.st t) = false := by simp [aIdle, hs1]
    have hsc' : sc (t + 1) = sc t := by rw [hsc, scNext]; simp [aClr, aKgAny, aLd, hi]
    have hst' := h.step t
    rw [o1, o2, o3, o4, o5] at hst'
    have hkv2 : W.kv (t + 1) = (if (W.st t == 3#5 && kr_doneR (KR kx t)) then true else W.kv t) := by
      rw [h.kvs t, o1, o6, o2]; rfl
    have hacc : accepted W t = false := by simp [accepted, o1, o2, o3, o4, o5, o6]
    by_cases hc : W.st (t + 1) = W.st t
    · refine ⟨fun hs => by simp [sact, hi, hc] at hs, fun _ => ?_⟩
      have : W.kv (t + 1) = W.kv t := by
        rw [hkv2]
        by_cases h3 : W.st t = 3#5
        · cases hd : kr_doneR (KR kx t)
          · simp
          · exfalso; rw [hst', h3, hd, h.dlo t (by rw [h3]; decide), stNext3] at hc
            exact absurd hc (by decide)
        · simp [h3]
      simp only [aOf, hc, this, hsc']
    · refine ⟨fun _ => Or.inr ⟨hs1, W.st (t + 1), hc, fun hb => ?_, ?_, ?_⟩, fun hs => ?_⟩
      · have hdl : W.st t ≠ 18#5 → W.dl t = false := h.dlo t
        rcases stNext_nidle (W.st t) _ _ _ _ _ _ _ _ _ _ _ hs1 hdl hb with e | e
        · exact absurd (hst'.trans e) hc
        · exact hst'.trans e
      · have hcb : (W.st (t + 1) != W.st t) = true := by simp [hc]
        simp only [sev, hi, Bool.false_and, hacc, hcb, ↓reduceIte, trEv, aOf]
        rfl
      · simp only [aOf, trNext, hsc']
        congr 1
        rw [hkv2]
        by_cases h3 : W.st t = 3#5
        · cases hd : kr_doneR (KR kx t)
          · exfalso; rw [hst', h3, hd, h.dlo t (by rw [h3]; decide), stNext3] at hc; exact hc rfl
          · simp [h3]
        · simp [h3]
      · simp [sact, hc] at hs

/-- EACH CONFIGURATION'S HISTORY IS A RUN OF THE ABSTRACT SEQUENCER, ending in its current state. -/
theorem shist_vrun (h : SeqOK W kx lx) (he : SeqE W D E sc) : ∀ T, VRun as0 (shist W D E T) (aOf W sc T)
  | 0 => by
    have : aOf W sc 0 = as0 := by simp only [aOf, as0, h.st0, h.kv0, he.sc0]
    rw [this]; exact VRun.nil _
  | T + 1 => by
    have ih := shist_vrun h he T
    unfold shist; rw [acc_succ, Nat.zero_add]
    cases hs : sact W E T
    · rw [(sstep h he T).2 hs]; simp only [Bool.false_eq_true, ↓reduceIte, List.append_nil]; exact ih
    · simp only [↓reduceIte]; exact vrun_snoc ih ((sstep h he T).1 hs)

end G

/-! ## Projections and the derivation -/

section P

variable {W : SeqW} {kx : Nat → KInV} {lx : Nat → LInV} {D : SeqD} {E : Nat → EIn} {sc : Nat → BitVec 6}

theorem shist_succ (W : SeqW) (D : SeqD) (E : Nat → EIn) (T : Nat) :
    shist W D E (T + 1) = shist W D E T ++ (if sact W E T then [sev W D E T] else []) := by
  unfold shist; rw [acc_succ, Nat.zero_add]

/-- The offers of the history are the external offer history. -/
theorem eoff_of_shist (W : SeqW) (D : SeqD) (E : Nat → EIn) (T : Nat) :
    (shist W D E T).filterMap SEv.off = eoff W E T :=
  filterMap_acc (sact W E) (fun t => aIdle (W.st t) && presented (E t)) (sev W D E) (fun t => mask (E t)) SEv.off 0
    (fun t h => by simp [sact, h]) (fun t _ => rfl) T

/-- The outcomes of the history are the branch outcomes. -/
theorem bout_of_shist (W : SeqW) (D : SeqD) (E : Nat → EIn) (T : Nat) :
    (shist W D E T).filterMap outOf = bout W T := by
  refine filterMap_acc (sact W E) (fun t => branch (W.st t) && (W.st (t + 1) != W.st t)) (sev W D E)
    (fun t => (W.st t, W.st (t + 1))) outOf 0 (fun t h => ?_) (fun t _ => ?_) T
  · simp only [Bool.and_eq_true] at h; simp [sact, h.2]
  · by_cases hc : W.st (t + 1) = W.st t
    · simp [sev, outOf, hc]
    · have : (W.st (t + 1) != W.st t) = true := by simp [hc]
      simp only [sev, outOf, this, ↓reduceIte, Bool.and_true]

/-- The accepted commands of the history are the accepted command history of CmdHist. -/
theorem hist_of_shist (h : SeqOK W kx lx) (he : SeqE W D E sc) (T : Nat) :
    hist W D T = (shist W D E T).filterMap SEv.cmd := by
  refine (filterMap_acc (sact W E) (accepted W) (sev W D E) (cmdAt W D) SEv.cmd 0 (fun t ha => ?_)
    (fun t _ => rfl) T).symm
  have hi : W.st t = 1#5 := Classical.byContradiction fun c => by
    obtain ⟨o1, o2, o3, o4, o5, o6⟩ := h.off t c
    simp [accepted, o1, o2, o3, o4, o5, o6] at ha
  simp only [accepted, he.clr, he.ld, he.kg, he.sok, he.sno, he.kno, hi] at ha
  have hp : presented (E t) = true := by
    revert ha
    simp only [aClr, aLd, aKg, aKgAny, aSOk, aSNo, aSign, aKNo, presented]
    cases (E t).clr <;> cases (E t).kg <;> cases (E t).sign <;> cases (E t).ld <;> cases (E t).mLd <;> simp
  simp [sact, aIdle, hi, hp]

/-- External offers agree up to the bounds: the lists of the (masked) offers presented at each configuration's OWN
    `IDLE` cycles are prefix-compatible (not a cycle-by-cycle equality of the inputs; inputs presented outside `IDLE`
    are ignored by both circuits). -/
def EPre (W1 : SeqW) (E1 : Nat → EIn) (W2 : SeqW) (E2 : Nat → EIn) (B1 B2 : Nat) : Prop :=
  ∀ T1 T2, T1 ≤ B1 → T2 ≤ B2 → Compat (eoff W1 E1 T1) (eoff W2 E2 T2)

/-- Branch outcomes agree up to the bounds. -/
def BPre (W1 W2 : SeqW) (B1 B2 : Nat) : Prop :=
  ∀ T1 T2, T1 ≤ B1 → T2 ≤ B2 → Compat (bout W1 T1) (bout W2 T2)

/-- The sequencer histories agree up to the bounds. -/
def SHistPre (W1 : SeqW) (D1 : SeqD) (E1 : Nat → EIn) (W2 : SeqW) (D2 : SeqD) (E2 : Nat → EIn) (B1 B2 : Nat) : Prop :=
  ∀ T1 T2, T1 ≤ B1 → T2 ≤ B2 → Compat (shist W1 D1 E1 T1) (shist W2 D2 E2 T2)

/-- THE SEQUENCER'S HISTORY FROM EXTERNAL INPUTS: two configurations with the sequencer wiring and the external wiring,
    with prefix-compatible external offers and branch outcomes up to the bounds, have prefix-compatible sequencer
    histories up to the bounds (accepted commands with their data, sign starts, every phase and branch). -/
theorem shist_pre {W1 W2 : SeqW} {kx1 kx2 : Nat → KInV} {lx1 lx2 : Nat → LInV} {D1 D2 : SeqD} {E1 E2 : Nat → EIn}
    {sc1 sc2 : Nat → BitVec 6} (h1 : SeqOK W1 kx1 lx1) (he1 : SeqE W1 D1 E1 sc1) (h2 : SeqOK W2 kx2 lx2)
    (he2 : SeqE W2 D2 E2 sc2) {B1 B2 : Nat} (hep : EPre W1 E1 W2 E2 B1 B2) (hbp : BPre W1 W2 B1 B2) :
    SHistPre W1 D1 E1 W2 D2 E2 B1 B2 := by
  intro T1 T2 a b
  refine vrun_compat (shist_vrun h1 he1 T1) (shist_vrun h2 he2 T2) ?_ ?_
  · rw [eoff_of_shist, eoff_of_shist]; exact hep T1 T2 a b
  · rw [bout_of_shist, bout_of_shist]; exact hbp T1 T2 a b

/-- `HistPre` (the accepted command history of CmdHist) FROM EXTERNAL INPUTS AND BRANCH OUTCOMES. -/
theorem histpre_of_ext {W1 W2 : SeqW} {kx1 kx2 : Nat → KInV} {lx1 lx2 : Nat → LInV} {D1 D2 : SeqD}
    {E1 E2 : Nat → EIn} {sc1 sc2 : Nat → BitVec 6} (h1 : SeqOK W1 kx1 lx1) (he1 : SeqE W1 D1 E1 sc1)
    (h2 : SeqOK W2 kx2 lx2) (he2 : SeqE W2 D2 E2 sc2) {B1 B2 : Nat} (hep : EPre W1 E1 W2 E2 B1 B2)
    (hbp : BPre W1 W2 B1 B2) : HistPre W1 D1 W2 D2 B1 B2 := by
  intro T1 T2 a b
  rw [hist_of_shist h1 he1, hist_of_shist h2 he2]
  rcases shist_pre h1 he1 h2 he2 hep hbp T1 T2 a b with e | e
  · exact Or.inl (prefix_filterMap _ e)
  · exact Or.inr (prefix_filterMap _ e)

theorem epre_mono {W1 W2 : SeqW} {E1 E2 : Nat → EIn} {B1 B2 C1 C2 : Nat} (h : EPre W1 E1 W2 E2 B1 B2) (a : C1 ≤ B1)
    (b : C2 ≤ B2) : EPre W1 E1 W2 E2 C1 C2 := fun T1 T2 x y => h T1 T2 (by omega) (by omega)

theorem bpre_mono {W1 W2 : SeqW} {B1 B2 C1 C2 : Nat} (h : BPre W1 W2 B1 B2) (a : C1 ≤ B1) (b : C2 ≤ B2) :
    BPre W1 W2 C1 C2 := fun T1 T2 x y => h T1 T2 (by omega) (by omega)

end P

/-! ## Stages -/

section S

variable {W : SeqW} {kx : Nat → KInV} {lx : Nat → LInV} {D : SeqD} {E : Nat → EIn} {sc : Nat → BitVec 6}

/-- WHILE THE LAYER IS BUSY THE SEQUENCER STAYS IN `L_W`, up to and including the layer's first idle cycle `e`: the
    history up to `e` (cycles before `e`) does not contain the layer run's outcome. -/
theorem l16_hold (h : SeqOK W kx lx) (hq : ∀ t, kReq (KR kx t) = false → (kx t).dn = false)
    (hl : ∀ t, Sparkle.IP.PQC.Proof.LayerHold.LInv2 (LR lx t)) (a e : Nat) (hae : a + 1 < e)
    (hb : ∀ u, a < u → u < e → Sparkle.IP.PQC.Proof.LayerSplit.lr_stR (LR lx u) ≠ 0#5) :
    ∀ u, a < u → u ≤ e → W.st u = 16#5 := by
  have hin : ∀ u, a < u → u < e → W.st u = 16#5 := fun u h1 h2 => (g_inv h hq hl u).2 (hb u h1 h2)
  intro u h1 h2
  rcases Nat.lt_or_ge u e with hu | hu
  · exact hin u h1 hu
  · obtain rfl : u = e := by omega
    obtain ⟨c, rfl⟩ : ∃ c, u = c + 1 := ⟨u - 1, by omega⟩
    have h16 := hin c (by omega) (by omega)
    have hnz := hb c (by omega) (by omega)
    have hd : Sparkle.IP.PQC.Proof.LayerSplit.lr_doneR (LR lx c) = false := by
      cases hd : Sparkle.IP.PQC.Proof.LayerSplit.lr_doneR (LR lx c)
      · rfl
      · exact absurd ((hl c).lD hd) hnz
    have hf : Sparkle.IP.PQC.Proof.LayerSplit.lr_failR (LR lx c) = false := by
      cases hf : Sparkle.IP.PQC.Proof.LayerSplit.lr_failR (LR lx c)
      · rfl
      · exact absurd (Sparkle.IP.PQC.Proof.TopSeqInv.l_fail_run lx c hf) hnz
    rw [g_st_step h c (by rw [h16]; decide) (by rw [h16]; decide), h16, hd, hf]
    exact Sparkle.IP.PQC.Proof.TopSeqInv.nx16 _ _ _ _ _ _ _ _

/-- THE TRANSITION OUT OF `L_W` IS DECIDED BY THE LAYER'S RESULT: at a cycle `e` in `L_W`, the next state is
    `out16` of the layer's `done` / `fail` registers. -/
theorem l16_out (h : SeqOK W kx lx) (e : Nat) (h16 : W.st e = 16#5) :
    W.st (e + 1) = out16 (Sparkle.IP.PQC.Proof.LayerSplit.lr_doneR (LR lx e))
      (Sparkle.IP.PQC.Proof.LayerSplit.lr_failR (LR lx e)) := by
  rw [g_st_step h e (by rw [h16]; decide) (by rw [h16]; decide), h16, stNext16]

/-- APPEND THE TRANSITION DECIDED BY A RESULT: equal histories before a non-`IDLE` cycle and the same next state give
    equal histories after it. -/
theorem stage_append {W1 W2 : SeqW} {kx1 kx2 : Nat → KInV} {lx1 lx2 : Nat → LInV} {D1 D2 : SeqD} {E1 E2 : Nat → EIn}
    (e1 e2 : Nat) (heq : shist W1 D1 E1 e1 = shist W2 D2 E2 e2) (hs : W1.st e1 = W2.st e2)
    (hn1 : W1.st e1 ≠ 1#5) (hn : W1.st (e1 + 1) = W2.st (e2 + 1)) (h1 : SeqOK W1 kx1 lx1) (h2 : SeqOK W2 kx2 lx2) :
    shist W1 D1 E1 (e1 + 1) = shist W2 D2 E2 (e2 + 1) := by
  have hn2 : W2.st e2 ≠ 1#5 := hs ▸ hn1
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := h1.off e1 hn1
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := h2.off e2 hn2
  have i1 : aIdle (W1.st e1) = false := by simp [aIdle, hn1]
  have i2 : aIdle (W2.st e2) = false := by simp [aIdle, hn2]
  rw [shist_succ, shist_succ, heq]
  congr 1
  simp only [sact, sev, i2, Bool.false_and, Bool.false_or, accepted, a1, a2, a3, a4, a5, a6, b1, b2, b3, b4, b5,
    b6, hs, hn, Bool.or_self]
  rfl

/-- The number of `L_S -> L_W` transitions (layer runs started) before `T`. -/
def is1516 (ev : SEv) : Bool :=
  match ev.tr with
  | some p => (p.1 == 15#5 && p.2 == 16#5)
  | none => false

def nrun (W : SeqW) (D : SeqD) (E : Nat → EIn) (T : Nat) : Nat := ((shist W D E T).filter is1516).length

theorem nrun_succ (W : SeqW) (D : SeqD) (E : Nat → EIn) (t : Nat) :
    nrun W D E (t + 1) = nrun W D E t + (if (W.st t == 15#5 && W.st (t + 1) == 16#5) then 1 else 0) := by
  unfold nrun
  rw [shist_succ, List.filter_append, List.length_append]
  congr 1
  by_cases hc : W.st (t + 1) = W.st t
  · have : (W.st t == 15#5 && W.st (t + 1) == 16#5) = false := by
      rw [hc]; cases h15 : (W.st t == 15#5)
      · rfl
      · simp only [beq_iff_eq] at h15; rw [h15]; decide
    rw [this]
    cases sact W E t <;> simp [sev, is1516, hc]
  · have hs : sact W E t = true := by simp [sact, hc]
    have hb : (W.st (t + 1) != W.st t) = true := by simp [hc]
    simp only [hs, ↓reduceIte, sev, hb, List.filter_cons, List.filter_nil, is1516]
    by_cases hq : (W.st t == 15#5 && W.st (t + 1) == 16#5) = true <;> simp [hq]

/-- The last entry into `L_W` before a cycle in `L_W`. -/
theorem enter16 (h : SeqOK W kx lx) : ∀ t, W.st t = 16#5 →
    ∃ u, u < t ∧ W.st u = 15#5 ∧ W.st (u + 1) = 16#5 ∧ ∀ v, u < v → v ≤ t → W.st v = 16#5 := by
  intro t
  induction t with
  | zero => intro c; rw [h.st0] at c; exact absurd c (by decide)
  | succ t ih =>
    intro c
    by_cases h16 : W.st t = 16#5
    · obtain ⟨u, a, b, d, e⟩ := ih h16
      exact ⟨u, by omega, b, d, fun v h1 h2 => if q : v = t + 1 then q ▸ c else e v h1 (by omega)⟩
    · have h15 : W.st t = 15#5 := by
        by_cases hi : W.st t = 1#5
        · exfalso
          have hst := h.step t
          rw [hi, h.dlo t (by rw [hi]; decide), stNext_idle] at hst
          exact idleTgt_ne16 _ _ _ _ _ (hst.symm.trans c)
        · have hst := h.step t
          obtain ⟨o1, o2, o3, o4, o5, -⟩ := h.off t hi
          rw [o1, o2, o3, o4, o5] at hst
          rcases stNext_16_in _ _ _ _ _ _ _ _ _ _ _ _ (hst.symm.trans c) with e | e
          · exact e
          · exact absurd e h16
      exact ⟨t, by omega, h15, c, fun v h1 h2 => by rw [show v = t + 1 by omega]; exact c⟩

theorem nrun_hold (W : SeqW) (D : SeqD) (E : Nat → EIn) (u t : Nat) (hut : u < t)
    (h16 : ∀ v, u < v → v ≤ t → W.st v = 16#5) : nrun W D E (t + 1) = nrun W D E (u + 1) := by
  have key : ∀ k, u + 1 + k ≤ t + 1 → nrun W D E (u + 1 + k) = nrun W D E (u + 1) := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro hk
      rw [← Nat.add_assoc, nrun_succ, ih (by omega), h16 (u + 1 + k) (by omega) (by omega)]
      simp
  have := key (t - u) (by omega)
  rwa [show u + 1 + (t - u) = t + 1 by omega] at this

theorem nsign_hold (W : SeqW) (D : SeqD) (h : SeqOK W kx lx) (u t : Nat) (hut : u < t)
    (h16 : ∀ v, u < v → v ≤ t → W.st v = 16#5) : nsign W D (t + 1) = nsign W D (u + 1) := by
  have key : ∀ k, u + 1 + k ≤ t + 1 → nsign W D (u + 1 + k) = nsign W D (u + 1) := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro hk
      have hs := h16 (u + 1 + k) (by omega) (by omega)
      rw [← Nat.add_assoc, nsign_succ, ih (by omega), (h.off _ (by rw [hs]; decide)).2.2.1]
      rfl
  have := key (t - u) (by omega)
  rwa [show u + 1 + (t - u) = t + 1 by omega] at this

/-- THE SIGN OF A CAPTURE FROM THE SEQUENCER HISTORY: two configurations in `L_W` at `t1` / `t2` below the bounds, with
    prefix-compatible sequencer histories and the same number of layer runs started, whose key histories start at
    `s1` / `s2`, had the same number of earlier accepted sign commands at `s1` / `s2`. -/
theorem nsign_of_run {W1 W2 : SeqW} {kx1 kx2 : Nat → KInV} {lx1 lx2 : Nat → LInV} {D1 D2 : SeqD}
    {E1 E2 : Nat → EIn} {sc1 sc2 : Nat → BitVec 6} (h1 : SeqOK W1 kx1 lx1) (he1 : SeqE W1 D1 E1 sc1)
    (h2 : SeqOK W2 kx2 lx2) (he2 : SeqE W2 D2 E2 sc2) {B1 B2 : Nat} (hp : SHistPre W1 D1 E1 W2 D2 E2 B1 B2)
    (t1 t2 s1 s2 d1 d2 : Nat) (hb1 : t1 < B1) (hb2 : t2 < B2) (c1 : W1.st t1 = 16#5) (c2 : W2.st t2 = 16#5)
    (hr : nrun W1 D1 E1 t1 = nrun W2 D2 E2 t2) (k1 : GKey W1 kx1 t1 s1 d1) (k2 : GKey W2 kx2 t2 s2 d2) :
    nsign W1 D1 s1 = nsign W2 D2 s2 := by
  obtain ⟨u1, hu1, a1, b1, r1⟩ := enter16 h1 t1 c1
  obtain ⟨u2, hu2, a2, b2, r2⟩ := enter16 h2 t2 c2
  have n1 : nrun W1 D1 E1 t1 = nrun W1 D1 E1 (u1 + 1) := by
    rcases Nat.lt_or_ge (u1 + 1) t1 with h | h
    · obtain ⟨c, rfl⟩ : ∃ c, t1 = c + 1 := ⟨t1 - 1, by omega⟩
      exact nrun_hold W1 D1 E1 u1 c (by omega) (fun v x y => r1 v x (by omega))
    · rw [show t1 = u1 + 1 by omega]
  have n2 : nrun W2 D2 E2 t2 = nrun W2 D2 E2 (u2 + 1) := by
    rcases Nat.lt_or_ge (u2 + 1) t2 with h | h
    · obtain ⟨c, rfl⟩ : ∃ c, t2 = c + 1 := ⟨t2 - 1, by omega⟩
      exact nrun_hold W2 D2 E2 u2 c (by omega) (fun v x y => r2 v x (by omega))
    · rw [show t2 = u2 + 1 by omega]
  have hc1 : (W1.st (u1 + 1) != W1.st u1) = true := by rw [a1, b1]; decide
  have hc2 : (W2.st (u2 + 1) != W2.st u2) = true := by rw [a2, b2]; decide
  have e1 : shist W1 D1 E1 (u1 + 1) = shist W1 D1 E1 u1 ++ [sev W1 D1 E1 u1] := by
    rw [shist_succ]; simp [sact, hc1]
  have e2 : shist W2 D2 E2 (u2 + 1) = shist W2 D2 E2 u2 ++ [sev W2 D2 E2 u2] := by
    rw [shist_succ]; simp [sact, hc2]
  have p1 : is1516 (sev W1 D1 E1 u1) = true := by simp only [sev, is1516, a1, b1]; decide
  have p2 : is1516 (sev W2 D2 E2 u2) = true := by simp only [sev, is1516, a2, b2]; decide
  have m1 := nrun_succ W1 D1 E1 u1
  have m2 := nrun_succ W2 D2 E2 u2
  rw [a1, b1] at m1
  rw [a2, b2] at m2
  have hcnt : ((shist W1 D1 E1 u1).filter is1516).length = ((shist W2 D2 E2 u2).filter is1516).length := by
    have : nrun W1 D1 E1 u1 = nrun W2 D2 E2 u2 := by simp at m1 m2; omega
    exact this
  have heq : shist W1 D1 E1 (u1 + 1) = shist W2 D2 E2 (u2 + 1) := by
    rcases hp (u1 + 1) (u2 + 1) (by omega) (by omega) with e | e
    · rw [e1, e2] at e ⊢; exact eq_of_pre_last' _ _ _ _ _ p1 hcnt e
    · rw [e1, e2] at e ⊢; exact (eq_of_pre_last' _ _ _ _ _ p2 hcnt.symm e).symm
  have hs : nsign W1 D1 (u1 + 1) = nsign W2 D2 (u2 + 1) := by
    unfold nsign; rw [hist_of_shist h1 he1, hist_of_shist h2 he2, heq]
  have q1 := nsign_key h1 D1 k1
  have q2 := nsign_key h2 D2 k2
  have g1 : nsign W1 D1 (t1 + 1) = nsign W1 D1 (u1 + 1) := nsign_hold W1 D1 h1 u1 t1 hu1 r1
  have g2 : nsign W2 D2 (t2 + 1) = nsign W2 D2 (u2 + 1) := nsign_hold W2 D2 h2 u2 t2 hu2 r2
  omega

end S

end Sparkle.IP.PQC.Proof.ExtHist

#print axioms Sparkle.IP.PQC.Proof.ExtHist.vrun_compat
#print axioms Sparkle.IP.PQC.Proof.ExtHist.nidle_key
#print axioms Sparkle.IP.PQC.Proof.ExtHist.stNext_nidle
#print axioms Sparkle.IP.PQC.Proof.ExtHist.stNext_16_in
#print axioms Sparkle.IP.PQC.Proof.ExtHist.sstep
#print axioms Sparkle.IP.PQC.Proof.ExtHist.shist_vrun
#print axioms Sparkle.IP.PQC.Proof.ExtHist.eoff_of_shist
#print axioms Sparkle.IP.PQC.Proof.ExtHist.bout_of_shist
#print axioms Sparkle.IP.PQC.Proof.ExtHist.hist_of_shist
#print axioms Sparkle.IP.PQC.Proof.ExtHist.shist_pre
#print axioms Sparkle.IP.PQC.Proof.ExtHist.histpre_of_ext
#print axioms Sparkle.IP.PQC.Proof.ExtHist.l16_hold
#print axioms Sparkle.IP.PQC.Proof.ExtHist.l16_out
#print axioms Sparkle.IP.PQC.Proof.ExtHist.stage_append
#print axioms Sparkle.IP.PQC.Proof.ExtHist.enter16
#print axioms Sparkle.IP.PQC.Proof.ExtHist.nsign_of_run
