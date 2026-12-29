/-
  IP.PQC.Proof.DedLive — a RESPONDING sponge definition satisfying `SpongeOK`, and a CONCRETE RUN of the dedicated
  model (DedModel) on it in which keygen's sponge request is issued, accepted, absorbed and completed
  (notes/pqc/shared-sponge.md, section 15.14, item 1).

  `liveSponge F` (a Moore machine over `LPh`): idle until an accepted `start`, which latches `ds` / `len`; then it
  takes every offered pair (`inReady` high) until the pair flagged last, computes `F ds len ins` of the pairs taken,
  and emits those bytes one per cycle, `done` with the last one; then idle. (If `F` returns no byte it stays busy and
  never answers: `done` must come with a byte, `SvcOrdered.doneByte`.)
  * `liveSponge_ok`: for EVERY `F`, `SpongeOK dom (liveSponge F) F` (every request stream gives a `Svc` with `Svc.OK`
    and `SvcOrdered`). So `ded_hyps` / `top_layer_chain_model` can be instantiated with a sponge that answers
    (`ded_hyps_live`, `top_layer_chain_live`), not only with DedModel's `deadSponge`.
  * A concrete run (`F0`: `len` bytes `0xA5`; inputs `ext0`: sweep end at 0, 32 seed bytes at 1 .. 32, keygen start
    at 33), every fact by KERNEL EVALUATION (`decide +kernel`, no `native_decide`): the sequencer reaches `KG_S` at 34
    and `KG_W` at 35; keygen's request (the rising edge of its adapter's request register) reaches its sponge at 37
    with the sponge idle (`run_req`); pairs are accepted from 38, the pair flagged last at 111 (`run_acc`); the first
    `done` after 37 is at 163 (`run_done`), seen by keygen as its port `done` (`run_kdone`), and keygen leaves its
    first wait state (`kr_stR` 2 -> 3 at 164, `run_kstep`). `run_window`: this request is a `ClientOK` window
    37 .. 163 of keygen's port (via `svc_clientOK` and `liveSponge_ok`): the bytes received are `F0 ds len ins` of
    the pairs accepted (for well-formed input), with the ordering clauses.
  NOT shown: a layer request or a layer `done` (`top_layer_chain_model`'s `hd1`): the layer is started in `L_S`,
  reached only through a sign start, which needs a valid key, i.e. a whole key generation (far too many cycles for
  kernel evaluation). No general liveness.
-/
import IP.PQC.Proof.DedModel

set_option linter.unusedVariables false

namespace Sparkle.IP.PQC.Proof.DedLive

open Sparkle.Core Sparkle.Core.Domain Sparkle.Core.Signal
open Sparkle.IP.PQC.Proof.DedModel
open Sparkle.IP.PQC.Proof.SpArbiter (acc acc_succ Svc)
open Sparkle.IP.PQC.Proof.ClientContract
open Sparkle.IP.PQC.Proof.Stutter (run)
open Sparkle.IP.PQC.Proof.KeygenModel Sparkle.IP.PQC.Proof.KeygenSplit

/-! ## The sponge definition -/

/-- The phases of the live sponge: idle; absorbing (latched `ds` / `len`, the pairs taken so far); squeezing (the
    bytes still to emit). -/
inductive LPh where
  | idle
  | absorb (ds : BitVec 8) (len : BitVec 16) (a : List (BitVec 8 × Bool))
  | squeeze (r : List (BitVec 8))

/-- One cycle of the live sponge. -/
def lsStep (F : BitVec 8 → BitVec 16 → List (BitVec 8 × Bool) → List (BitVec 8)) : LPh → SpIn → LPh
  | .idle, i => if i.start then .absorb i.ds i.len [] else .idle
  | .absorb ds len a, i =>
    if i.inV then (if i.inL then .squeeze (F ds len (a ++ [(i.inB, i.inL)])) else .absorb ds len (a ++ [(i.inB, i.inL)]))
    else .absorb ds len a
  | .squeeze [], _ => .squeeze []
  | .squeeze [_], _ => .idle
  | .squeeze (_ :: c :: r), _ => .squeeze (c :: r)

/-- The outputs (Moore: from the state only). -/
def lsOut : LPh → SpOut
  | .idle => ⟨false, false, 0#8, false⟩
  | .absorb .. => ⟨true, false, 0#8, false⟩
  | .squeeze [] => ⟨false, false, 0#8, false⟩
  | .squeeze (b :: r) => ⟨false, true, b, r.isEmpty⟩

def lsBusy : LPh → Bool
  | .idle => false
  | _ => true

/-- THE LIVE SPONGE (for any `F`). -/
def liveSponge (F : BitVec 8 → BitVec 16 → List (BitVec 8 × Bool) → List (BitVec 8)) : Sponge LPh :=
  ⟨.idle, lsStep F, lsOut, lsBusy⟩

/-! ## `SpongeOK` -/

section OK

variable (F : BitVec 8 → BitVec 16 → List (BitVec 8 × Bool) → List (BitVec 8)) (inp : Nat → SpIn)

/-- The state of the instance run on `inp`. -/
abbrev S (t : Nat) : LPh := run (lsStep F) .idle inp t

abbrev insL (a n : Nat) : List (BitVec 8 × Bool) :=
  acc (fun t => (inp t).inV && (lsOut (S F inp t)).rdy) (fun t => ((inp t).inB, (inp t).inL)) a n
abbrev outsL (a n : Nat) : List (BitVec 8) :=
  acc (fun t => (lsOut (S F inp t)).ov) (fun t => (lsOut (S F inp t)).ob) a n
abbrev accL (v : Nat) : Bool := (inp v).inV && (lsOut (S F inp v)).rdy && (inp v).inL

theorem S_succ (t : Nat) : S F inp (t + 1) = lsStep F (S F inp t) (inp t) := rfl

theorem ls_busy_step (s : LPh) (i : SpIn) :
    lsBusy (lsStep F s i) = (if lsBusy s = true then !(lsOut s).dn else i.start) := by
  match s with
  | .idle => cases h : i.start <;> simp [lsStep, lsBusy, h]
  | .absorb ds len a =>
    cases h1 : i.inV <;> cases h2 : i.inL <;> simp [lsStep, lsBusy, lsOut, h1, h2]
  | .squeeze [] => rfl
  | .squeeze [_] => rfl
  | .squeeze (_ :: _ :: _) => rfl

theorem ls_busy_iff (s : LPh) : lsBusy s = false ↔ s = .idle := by
  cases s <;> simp [lsBusy]

/-- THE WINDOW INVARIANT: `n >= 1` cycles after a start accepted while idle at `t0`, with no `done` before, the
    sponge is absorbing (the pairs taken so far, nothing emitted, no last pair taken) or squeezing (emitted ++ still
    to emit = `F ds len` of the pairs taken, a last pair taken). -/
def Win (t0 n : Nat) : Prop :=
  (S F inp (t0 + n) = .absorb (inp t0).ds (inp t0).len (insL F inp t0 n) ∧ outsL F inp t0 n = [] ∧
    ∀ v, t0 ≤ v → v < t0 + n → accL F inp v = false) ∨
  (∃ r, S F inp (t0 + n) = .squeeze r ∧ outsL F inp t0 n ++ r = F (inp t0).ds (inp t0).len (insL F inp t0 n) ∧
    (∃ v, t0 ≤ v ∧ v < t0 + n ∧ accL F inp v = true) ∧ ∃ p ∈ insL F inp t0 n, p.2 = true)

theorem win (t0 : Nat) (h0 : S F inp t0 = .idle) (hs : (inp t0).start = true) :
    ∀ m, (∀ t, t0 ≤ t → t < t0 + (m + 1) → (lsOut (S F inp t)).dn = false) → Win F inp t0 (m + 1) := by
  intro m
  induction m with
  | zero =>
    intro _
    left
    have e : S F inp (t0 + (0 + 1)) = lsStep F (S F inp t0) (inp t0) := rfl
    refine ⟨?_, ?_, ?_⟩
    · rw [e, h0]; simp [lsStep, hs, acc, h0, lsOut]
    · simp [acc, h0, lsOut]
    · intro v a b
      obtain rfl : v = t0 := by omega
      simp [h0, lsOut]
  | succ m ih =>
    intro hnd
    have ih' := ih (fun t a b => hnd t a (by omega))
    have hu : (lsOut (S F inp (t0 + (m + 1)))).dn = false := hnd _ (by omega) (by omega)
    have e : S F inp (t0 + (m + 1 + 1)) = lsStep F (S F inp (t0 + (m + 1))) (inp (t0 + (m + 1))) := rfl
    have ei : insL F inp t0 (m + 1 + 1) = insL F inp t0 (m + 1) ++
        (if ((inp (t0 + (m + 1))).inV && (lsOut (S F inp (t0 + (m + 1)))).rdy) then
          [((inp (t0 + (m + 1))).inB, (inp (t0 + (m + 1))).inL)] else []) := acc_succ _ _ _ _
    have eo : outsL F inp t0 (m + 1 + 1) = outsL F inp t0 (m + 1) ++
        (if (lsOut (S F inp (t0 + (m + 1)))).ov then [(lsOut (S F inp (t0 + (m + 1)))).ob] else []) := acc_succ _ _ _ _
    rcases ih' with ⟨hA, ho, hl⟩ | ⟨r, hB, hr, hv, hp⟩
    · rw [hA] at hu eo ei e
      have hv : ∀ v, t0 ≤ v → v < t0 + (m + 1) + 1 → v ≠ t0 + (m + 1) → accL F inp v = false :=
        fun v a b c => hl v a (by omega)
      have hacc : accL F inp (t0 + (m + 1)) = ((inp (t0 + (m + 1))).inV && (inp (t0 + (m + 1))).inL) := by
        simp only [accL, hA, lsOut, Bool.and_true]
      cases h1 : (inp (t0 + (m + 1))).inV <;> cases h2 : (inp (t0 + (m + 1))).inL
      · left
        refine ⟨by rw [e, ei]; simp [lsStep, h1], by rw [eo, ho]; simp [lsOut], fun v a b => ?_⟩
        by_cases c : v = t0 + (m + 1)
        · subst c; rw [hacc, h1]; rfl
        · exact hv v a (by omega) c
      · left
        refine ⟨by rw [e, ei]; simp [lsStep, h1], by rw [eo, ho]; simp [lsOut], fun v a b => ?_⟩
        by_cases c : v = t0 + (m + 1)
        · subst c; rw [hacc, h1]; rfl
        · exact hv v a (by omega) c
      · left
        refine ⟨by rw [e, ei]; simp [lsStep, lsOut, h1, h2], by rw [eo, ho]; simp [lsOut], fun v a b => ?_⟩
        by_cases c : v = t0 + (m + 1)
        · subst c; rw [hacc, h1, h2]; rfl
        · exact hv v a (by omega) c
      · right
        refine ⟨F (inp t0).ds (inp t0).len (insL F inp t0 (m + 1) ++ [((inp (t0 + (m + 1))).inB, (inp (t0 + (m + 1))).inL)]), ?_, ?_,
          ⟨t0 + (m + 1), by omega, by omega, by rw [hacc, h1, h2]; rfl⟩, ?_⟩
        · rw [e]; simp [lsStep, h1, h2]
        · rw [eo, ho, ei]; simp [lsOut, h1]
        · rw [ei]; simp [lsOut, h1, h2]
    · rw [hB] at hu eo ei e
      have hrdy : (lsOut (LPh.squeeze r)).rdy = false := by cases r with
        | nil => rfl
        | cons b r => rfl
      have ei' : insL F inp t0 (m + 1 + 1) = insL F inp t0 (m + 1) := by rw [ei, hrdy]; simp
      right
      match r, hu, hr, eo, e with
      | [], _, hr, eo, e =>
        exact ⟨[], by rw [e]; rfl, by rw [eo, ei']; simpa [lsOut] using hr,
          let ⟨v, a, b, c⟩ := hv; ⟨v, a, by omega, c⟩, by rw [ei']; exact hp⟩
      | [b], hu, _, _, _ => simp [lsOut] at hu
      | b :: c :: r', _, hr, eo, e =>
        refine ⟨c :: r', by rw [e]; rfl, ?_, let ⟨v, a, b, c⟩ := hv; ⟨v, a, by omega, c⟩, by rw [ei']; exact hp⟩
        rw [eo, ei']; simp only [lsOut, ite_true, List.append_assoc, List.singleton_append]; exact hr

/-- From a start accepted at `t0` (idle), a cycle `u` with no `done` over `t0 .. u - 1` and `u > t0`. -/
theorem win_at (t0 u : Nat) (h0 : S F inp t0 = .idle) (hs : (inp t0).start = true) (hlt : t0 < u)
    (hnd : ∀ t, t0 ≤ t → t < u → (lsOut (S F inp t)).dn = false) : Win F inp t0 (u - t0) := by
  obtain ⟨m, hm⟩ : ∃ m, u - t0 = m + 1 := ⟨u - t0 - 1, by omega⟩
  rw [hm]; exact win F inp t0 h0 hs m (fun t a b => hnd t a (by omega))

end OK

/-- THE LIVE SPONGE SATISFIES THE SPONGE CONTRACT, FOR EVERY `F`: on every request stream its `Svc` satisfies
    `Svc.OK` and `SvcOrdered`. -/
theorem liveSponge_ok (dom : DomainConfig) (F : BitVec 8 → BitVec 16 → List (BitVec 8 × Bool) → List (BitVec 8)) :
    SpongeOK dom (liveSponge F) F := by
  intro inp
  have hb : ∀ t, (svcOf dom (liveSponge F) F inp).busy t = lsBusy (S F inp t) := fun t => rfl
  have hidle : ∀ t, (svcOf dom (liveSponge F) F inp).busy t = false → S F inp t = .idle :=
    fun t h => (ls_busy_iff _).1 h
  -- the done-free prefix and the window at the first `done`
  have hfin : ∀ t0 d, (svcOf dom (liveSponge F) F inp).start.val t0 = true →
      (svcOf dom (liveSponge F) F inp).busy t0 = false → t0 ≤ d →
      (svcOf dom (liveSponge F) F inp).done.val d = true →
      (∀ t, t0 ≤ t → t < d → (svcOf dom (liveSponge F) F inp).done.val t = false) →
      ∃ b, S F inp d = .squeeze [b] ∧ outsL F inp t0 (d - t0) ++ [b] = F (inp t0).ds (inp t0).len (insL F inp t0 (d - t0)) ∧
        (∃ p ∈ insL F inp t0 (d - t0), p.2 = true) ∧
        insL F inp t0 (d + 1 - t0) = insL F inp t0 (d - t0) ∧ outsL F inp t0 (d + 1 - t0) = outsL F inp t0 (d - t0) ++ [b] := by
    intro t0 d hs hi hle hd hf
    have h0 := hidle t0 hi
    change (lsOut (S F inp d)).dn = true at hd
    have hlt : t0 < d := by
      rcases Nat.lt_or_ge t0 d with h | h
      · exact h
      · exfalso
        have e : d = t0 := by omega
        rw [e, h0] at hd; simp [lsOut] at hd
    have ed : t0 + (d - t0) = d := by omega
    rcases win_at F inp t0 d h0 hs hlt hf with ⟨hA, -, -⟩ | ⟨r, hB, hr, -, hp⟩
    · rw [ed] at hA; rw [hA] at hd; simp [lsOut] at hd
    · rw [ed] at hB
      rw [hB] at hd
      match r, hd, hr, hB with
      | [b], _, hr, hB =>
        have e1 : d + 1 - t0 = (d - t0) + 1 := by omega
        have ei0 := acc_succ (fun t => (inp t).inV && (lsOut (S F inp t)).rdy) (fun t => ((inp t).inB, (inp t).inL))
          t0 (d - t0)
        have eo0 := acc_succ (fun t => (lsOut (S F inp t)).ov) (fun t => (lsOut (S F inp t)).ob) t0 (d - t0)
        simp only [ed, hB, lsOut, Bool.and_false, Bool.false_eq_true, ite_false, ite_true, List.append_nil] at ei0 eo0
        refine ⟨b, hB, hr, hp, ?_, ?_⟩
        · show acc _ _ t0 (d + 1 - t0) = _; rw [e1]; exact ei0
        · show acc _ _ t0 (d + 1 - t0) = _; rw [e1]; exact eo0
      | [], hd, _, _ => simp [lsOut] at hd
      | _ :: _ :: _, hd, _, _ => simp [lsOut] at hd
  refine ⟨⟨rfl, fun t => ?_, fun t h => ?_, fun t h => ?_, fun t h => ?_, fun t0 d hs hi hle hd hf => ?_,
    fun t0 d hs hi hle hd hf _ => ?_⟩, ⟨fun t0 u hs hi hle hf hu => ?_, fun t h => ?_, fun t0 v u hs hi h1 h2 hf hv => ?_⟩⟩
  -- busyStep
  · rw [hb, hb]; exact ls_busy_step F _ _
  -- readyBusy, validBusy, doneBusy
  · change (lsOut (S F inp t)).rdy = true at h
    rw [hb]; revert h; generalize S F inp t = s; intro h
    match s with
    | .idle => simp [lsOut] at h
    | .absorb .. => rfl
    | .squeeze [] => rfl
    | .squeeze (_ :: _) => rfl
  · change (lsOut (S F inp t)).ov = true at h
    rw [hb]; revert h; generalize S F inp t = s; intro h
    match s with
    | .idle => simp [lsOut] at h
    | .absorb .. => rfl
    | .squeeze [] => rfl
    | .squeeze (_ :: _) => rfl
  · change (lsOut (S F inp t)).dn = true at h
    rw [hb]; revert h; generalize S F inp t = s; intro h
    match s with
    | .idle => simp [lsOut] at h
    | .absorb .. => rfl
    | .squeeze [] => rfl
    | .squeeze (_ :: _) => rfl
  -- doneAfterLast
  · obtain ⟨b, -, -, hp, ei, -⟩ := hfin t0 d hs hi hle hd hf
    show ∃ p ∈ insL F inp t0 (d + 1 - t0), p.2 = true
    rw [ei]; exact hp
  -- func
  · obtain ⟨b, -, hr, -, ei, eo⟩ := hfin t0 d hs hi hle hd hf
    show outsL F inp t0 (d + 1 - t0) = F (inp t0).ds (inp t0).len (insL F inp t0 (d + 1 - t0))
    rw [ei, eo]; exact hr
  -- ordered
  · have h0 := hidle t0 hi
    change (lsOut (S F inp u)).ov = true at hu
    have hlt : t0 < u := by
      rcases Nat.lt_or_ge t0 u with h | h
      · exact h
      · obtain rfl : u = t0 := by omega
        rw [h0] at hu; exact absurd hu (by decide)
    rcases win_at F inp t0 u h0 hs hlt hf with ⟨hA, -, -⟩ | ⟨r, -, -, ⟨v, a, b, c⟩, -⟩
    · rw [Nat.add_sub_cancel' (Nat.le_of_lt hlt)] at hA; rw [hA] at hu; simp [lsOut] at hu
    · exact ⟨v, a, by omega, c⟩
  -- doneByte
  · change (lsOut (S F inp t)).dn = true at h
    show (lsOut (S F inp t)).ov = true
    revert h; generalize S F inp t = s; intro h
    match s with
    | .idle => simp [lsOut] at h
    | .absorb .. => simp [lsOut] at h
    | .squeeze [] => simp [lsOut] at h
    | .squeeze (_ :: _) => rfl
  -- afterLast
  · have h0 := hidle t0 hi
    change accL F inp v = true at hv
    rcases win_at F inp t0 u h0 hs (by omega) hf with ⟨-, -, hl⟩ | ⟨r, hB, -⟩
    · rw [hl v h1 (by omega)] at hv; exact absurd hv (by decide)
    · rw [Nat.add_sub_cancel' (by omega)] at hB
      show ((inp u).inV && (lsOut (S F inp u)).rdy) = false
      rw [hB]; cases r <;> simp [lsOut]

/-- THE DEDICATED MODEL ON THE LIVE SPONGE satisfies every dedicated-side hypothesis (`ded_hyps` with `SpongeOK`
    discharged by `liveSponge_ok`), for every `F` and every input stream. -/
theorem ded_hyps_live (dom : DomainConfig) (F : BitVec 8 → BitVec 16 → List (BitVec 8 × Bool) → List (BitVec 8))
    (ext : Nat → DIn) :
    Sparkle.IP.PQC.Proof.TopLayerChain.LDedWired (lxD (liveSponge F) ext) (svcE dom (liveSponge F) F ext)
      (svcG dom (liveSponge F) F ext) (svcP dom (liveSponge F) F ext) (svcN dom (liveSponge F) F ext) ∧
    Sparkle.IP.PQC.Proof.KeygenSplit.KDedWired (kxD (liveSponge F) ext) (svcK dom (liveSponge F) F ext) ∧
    Sparkle.IP.PQC.Proof.SeqGen.SeqOK (WD (liveSponge F) ext) (kxD (liveSponge F) ext) (lxD (liveSponge F) ext) ∧
    Sparkle.IP.PQC.Proof.CmdHist.SeqDOK (WD (liveSponge F) ext) (DD (liveSponge F) ext) (kxD (liveSponge F) ext) ∧
    (∀ t, Sparkle.IP.PQC.Proof.LayerHold.LInv2 (Sparkle.IP.PQC.Proof.SeqGen.LR (lxD (liveSponge F) ext) t)) :=
  ded_hyps dom (liveSponge F) F (liveSponge_ok dom F) ext

section Top
open Sparkle.IP.PQC.Proof.SpArbiterTop Sparkle.IP.PQC.Proof.SpArbiterTopArb
open Sparkle.IP.PQC.Proof.TopSeqView (lI0)
open Sparkle.IP.PQC.Proof.LayerLink (lState lInAt)
open Sparkle.IP.PQC.Proof.LayerChain Sparkle.IP.PQC.Proof.LayerSim Sparkle.IP.PQC.Proof.TopLayerChain
open Sparkle.IP.PQC.Proof.CmdHist (HistPre SignPair topD)
open Sparkle.IP.PQC.Proof.LayerChain (R)

/-- THE TOP'S HT LAYER vs THE DEDICATED MODEL ON THE LIVE SPONGE: `top_layer_chain_model` with `SpongeOK`
    discharged (`liveSponge_ok`). -/
theorem top_layer_chain_live {dom : DomainConfig} (x : TIn dom) (busy : Nat → Bool)
    (F : BitVec 8 → BitVec 16 → List (BitVec 8 × Bool) → List (BitVec 8))
    (hS : (tArb (tInt x) busy F).S.OK) (hO : SvcOrdered (tArb (tInt x) busy F).S)
    (ext : Nat → DIn) (d1 d2 : Nat)
    (hext : LCmdPre (lxD (liveSponge F) ext) (lInAt (lI0 x)) (d1 + 1) (d2 + 1))
    (hd1 : lDn (lxD (liveSponge F) ext d1) = true) (hd2 : lDn (lInAt (lI0 x) d2) = true)
    (hn : lnd (lxD (liveSponge F) ext) d1 = lnd (lInAt (lI0 x)) d2)
    (hp : HistPre (WD (liveSponge F) ext) (DD (liveSponge F) ext) (Sparkle.IP.PQC.Proof.SeqGen.topW x) (topD x) d1 d2)
    (hsg : SignPair x (WD (liveSponge F) ext) (DD (liveSponge F) ext) (kInD dom (liveSponge F) ext)
      (lxD (liveSponge F) ext) d1 d2) :
    LSim (R (lxD (liveSponge F) ext) (d1 + 1)) (lState (lI0 x) (d2 + 1)) ∧
    tagOf (lxD (liveSponge F) ext d1) = tagOf (lInAt (lI0 x) d2) ∧
    lobs (lxD (liveSponge F) ext) (d1 + 1) = lobs (lInAt (lI0 x)) (d2 + 1) ∧
    lncap (lxD (liveSponge F) ext) (d1 + 1) = lncap (lInAt (lI0 x)) (d2 + 1) :=
  top_layer_chain_model x busy F hS hO (liveSponge F) (liveSponge_ok dom F) ext d1 d2 hext hd1 hd2 hn hp hsg

end Top

/-! ## A concrete run (kernel evaluation) -/

/-- A concrete `F`: `len` bytes `0xA5` (any `F` would do; the contract is the same). -/
def F0 : BitVec 8 → BitVec 16 → List (BitVec 8 × Bool) → List (BitVec 8) :=
  fun _ len _ => List.replicate len.toNat 0xA5#8

/-- All external inputs low / zero. -/
def i0 : DIn := ⟨false, false, false, false, 0#8, 0#4, false, false, false, false, false, false, false, false, 0#5,
  0#10, 0#5, false, 0#8, false, 0#8, 0#64, 0#32, 0#5, 0#33, 0#11⟩

/-- The concrete inputs: sweep end at 0 (leave reset), the seed bytes `1 .. 32` loaded at cycles 1 .. 32, a keygen
    start at 33, nothing after. -/
def ext0 (t : Nat) : DIn :=
  if t = 0 then { i0 with sw := true }
  else if t ≤ 32 then { i0 with loadEn := true, loadData := BitVec.ofNat 8 t }
  else if t = 33 then { i0 with kgStart := true }
  else i0

abbrev sp0 : Sponge LPh := liveSponge F0
abbrev r0 (t : Nat) : DSt LPh := dR sp0 ext0 t

set_option maxRecDepth 100000

/-- The sequencer: `IDLE` with a full seed at 33 and a keygen command, `KG_S` at 34, `KG_W` at 35. -/
theorem run_seq : (r0 33).st = 1#5 ∧ (r0 33).sc = 32#6 ∧ cKgD (r0 33) (ext0 33) = true ∧ (r0 34).st = 2#5 ∧
    (r0 35).st = 3#5 := by decide +kernel

/-- KEYGEN'S REQUEST IS ISSUED AND ACCEPTED: at 37 the rising edge of keygen's request register reaches its sponge,
    which is idle (so the request is accepted: busy at 38); nothing before. -/
theorem run_req : (spKin (r0 37)).start = true ∧ lsBusy (r0 37).sK = false ∧ lsBusy (r0 38).sK = true ∧
    (∀ t, t < 37 → (spKin (r0 t)).start = false) := by decide +kernel

/-- THE INPUT PAIRS ARE ACCEPTED: the first at 38, the one flagged last at 111 (74 pairs; `inValid && inReady`). -/
theorem run_acc : ((spKin (r0 38)).inV && (lsOut (r0 38).sK).rdy) = true ∧
    ((spKin (r0 111)).inV && (lsOut (r0 111).sK).rdy && (spKin (r0 111)).inL) = true ∧
    (∀ t, t < 73 → ((spKin (r0 (38 + t))).inV && (lsOut (r0 (38 + t)).sK).rdy) = true ∧
      (spKin (r0 (38 + t))).inL = false) := by decide +kernel

/-- THE REQUEST IS COMPLETED: the first `done` after the start at 37 is at 163 (with an output byte), and the 52
    bytes come at 112 .. 163. -/
theorem run_done : (lsOut (r0 163).sK).dn = true ∧ (lsOut (r0 163).sK).ov = true ∧
    (∀ t, t < 126 → (lsOut (r0 (37 + t)).sK).dn = false) ∧ (∀ t, t < 52 → (lsOut (r0 (112 + t)).sK).ov = true) := by
  decide +kernel

/-- Keygen sees the `done` on its port at 163 and leaves its first wait state (`kr_stR` 2 at 163, 3 at 164). -/
theorem run_kdone : (kxD sp0 ext0 163).dn = true ∧ (kxD sp0 ext0 163).ov = true := by decide +kernel
theorem run_kstep : kr_stR (r0 163).k = 2#6 ∧ kr_stR (r0 164).k = 3#6 := by decide +kernel

/-- THE REQUEST IS A `ClientOK` WINDOW 37 .. 163 OF KEYGEN'S DEDICATED PORT (from `liveSponge_ok` and the evaluated
    start / idle / done facts, `svc_clientOK`): the bytes received are `F0 ds len ins` of the pairs accepted (for
    well-formed input), each output byte after the last pair, `done` with a byte, nothing taken after the last pair. -/
theorem run_window (dom : DomainConfig) :
    let S := svcK dom sp0 F0 ext0
    ClientOK ⟨fun t => S.inV.val t, fun t => S.inB.val t, fun t => S.inL.val t, fun t => S.inReady.val t,
      fun t => S.outValid.val t, fun t => S.outByte.val t, fun t => S.done.val t⟩ F0 (S.ds.val 37) (S.len.val 37) 37 163 := by
  intro S
  obtain ⟨hS, hO⟩ := liveSponge_ok dom F0 (fun t => spKin (r0 t))
  obtain ⟨hst, hi, -, -⟩ := run_req
  obtain ⟨hd, -, hf, -⟩ := run_done
  have hst' : S.start.val 37 = true := hst
  have hi' : S.busy 37 = false := by
    have e : (r0 37).sK = run (lsStep F0) .idle (fun t => spKin (r0 t)) 37 := sK_run sp0 ext0 37
    show lsBusy (run (lsStep F0) .idle (fun t => spKin (r0 t)) 37) = false
    rw [← e]; exact hi
  have hd' : S.done.val 163 = true := by
    have e : (r0 163).sK = run (lsStep F0) .idle (fun t => spKin (r0 t)) 163 := sK_run sp0 ext0 163
    show (lsOut (run (lsStep F0) .idle (fun t => spKin (r0 t)) 163)).dn = true
    rw [← e]; exact hd
  have hf' : ∀ t, 37 ≤ t → t < 163 → S.done.val t = false := by
    intro t a b
    have e : (r0 t).sK = run (lsStep F0) .idle (fun t => spKin (r0 t)) t := sK_run sp0 ext0 t
    show (lsOut (run (lsStep F0) .idle (fun t => spKin (r0 t)) t)).dn = false
    rw [← e]
    have := hf (t - 37) (by omega)
    rwa [Nat.add_sub_cancel' a] at this
  exact svc_clientOK S hS hO 37 163 hst' hi' (by omega) hd' hf'

end Sparkle.IP.PQC.Proof.DedLive

#print axioms Sparkle.IP.PQC.Proof.DedLive.win
#print axioms Sparkle.IP.PQC.Proof.DedLive.liveSponge_ok
#print axioms Sparkle.IP.PQC.Proof.DedLive.ded_hyps_live
#print axioms Sparkle.IP.PQC.Proof.DedLive.top_layer_chain_live
#print axioms Sparkle.IP.PQC.Proof.DedLive.run_seq
#print axioms Sparkle.IP.PQC.Proof.DedLive.run_req
#print axioms Sparkle.IP.PQC.Proof.DedLive.run_acc
#print axioms Sparkle.IP.PQC.Proof.DedLive.run_done
#print axioms Sparkle.IP.PQC.Proof.DedLive.run_kdone
#print axioms Sparkle.IP.PQC.Proof.DedLive.run_kstep
#print axioms Sparkle.IP.PQC.Proof.DedLive.run_window
