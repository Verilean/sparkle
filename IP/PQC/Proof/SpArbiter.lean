/-
  IP.PQC.Proof.SpArbiter — function preservation of the shared-sponge arbiter (notes/pqc/shared-sponge.md, section 7).

  WHAT IS PROVED (kernel-checked, no `sorry`, no Mathlib; axioms: see the `#print axioms` lines at the end):
  for any signals that satisfy the arbiter's register equations (`ArbSpec`: the register next-state equations of the
  generated arbiter, written over Sparkle `Signal.val`, one equation per register of
  scripts/pqc/sp_port_xform.py `arb_tail`), and any sponge that satisfies the abstract service contract `Svc`
  (the sponge is NOT modelled: only its handshake/busy discipline and the hypothesis that a request returns a function
  `F` of its domain byte, output length and accepted input bytes), a client whose request is granted at cycle `g`
  receives, between the grant and the sponge's `done`, exactly `F ds len ins`, where `ins` is the list of
  (byte, last) pairs the client itself got accepted. A private sponge fed the same request returns the same
  `F ds len ins` by the same contract; this is the function-preservation statement.
  Also proved: at most one client sees `inReady`, `outValid` or `done` in any cycle; a waiting client sees none of them;
  the sponge is idle whenever the arbiter gives it a `start`; the byte list the sponge accepts equals the list the
  owner got accepted.

  WHAT IS NOT PROVED: that Keccak/SHAKE is correct (`F` is an abstract hypothesis); that the generated Lean circuit
  `signerTopHWShared` satisfies `ArbSpec` (the equations are a transcription of the generated arbiter lines; they are
  shared textually with the test harness, but the bridge is not a theorem here); liveness (that a request is eventually
  granted or answered; the proof is about requests that are granted and answered); the units' own functions; the whole
  signature.
-/
import Sparkle

set_option linter.deprecated false
set_option linter.unusedVariables false

namespace Sparkle.IP.PQC.Proof.SpArbiter

open Sparkle.Core.Domain
open Sparkle.Core.Signal

/-- The items at cycles `a .. a+n-1` where `p` holds, in cycle order. -/
def acc {α : Type} (p : Nat → Bool) (v : Nat → α) (a : Nat) : Nat → List α
  | 0 => []
  | n + 1 => acc p v a n ++ (if p (a + n) then [v (a + n)] else [])

theorem acc_succ {α : Type} (p : Nat → Bool) (v : Nat → α) (a n : Nat) :
    acc p v a (n + 1) = acc p v a n ++ (if p (a + n) then [v (a + n)] else []) := rfl

theorem acc_congr {α : Type} (p q : Nat → Bool) (v w : Nat → α) (a n : Nat)
    (h : ∀ k, k < n → (p (a + k) = q (a + k)) ∧ (p (a + k) = true → v (a + k) = w (a + k))) :
    acc p v a n = acc q w a n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [acc_succ, acc_succ, ih (fun k hk => h k (Nat.lt_succ_of_lt hk))]
    obtain ⟨h1, h2⟩ := h n (Nat.lt_succ_self n)
    by_cases hp : p (a + n) = true
    · have hq : q (a + n) = true := h1 ▸ hp
      simp [hp, hq, h2 hp]
    · have hq : q (a + n) ≠ true := fun hq => hp (h1 ▸ hq)
      simp [hp, hq]

/-- No item in the window: the list is empty. -/
theorem acc_nil {α : Type} (p : Nat → Bool) (v : Nat → α) (a n : Nat)
    (h : ∀ k, k < n → p (a + k) = false) : acc p v a n = [] := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [acc_succ, ih (fun k hk => h k (Nat.lt_succ_of_lt hk)), h n (Nat.lt_succ_self n)]
    simp

/-- The abstract sponge: a service on ports with a ghost `busy` flag and a result function `F`.
    Inputs (driven by the arbiter, or by a private client): `start`, `ds`, `len`, `inV`, `inB`, `inL`.
    Outputs: `inReady`, `outValid`, `outByte`, `done`. `F ds len ins` is the output byte list of one request
    (ins : the accepted (byte, last) pairs in order). Nothing about Keccak is assumed beyond this shape. -/
structure Svc (dom : DomainConfig) where
  start : Signal dom Bool
  ds : Signal dom (BitVec 8)
  len : Signal dom (BitVec 16)
  inV : Signal dom Bool
  inB : Signal dom (BitVec 8)
  inL : Signal dom Bool
  inReady : Signal dom Bool
  outValid : Signal dom Bool
  outByte : Signal dom (BitVec 8)
  done : Signal dom Bool
  busy : Nat → Bool
  F : BitVec 8 → BitVec 16 → List (BitVec 8 × Bool) → List (BitVec 8)

namespace Svc
variable {dom : DomainConfig}

/-- The accepted input pairs of the cycles `a .. a+n-1`. -/
def ins (S : Svc dom) (a n : Nat) : List (BitVec 8 × Bool) :=
  acc (fun t => S.inV.val t && S.inReady.val t) (fun t => (S.inB.val t, S.inL.val t)) a n

/-- The output bytes of the cycles `a .. a+n-1`. -/
def outs (S : Svc dom) (a n : Nat) : List (BitVec 8) :=
  acc (fun t => S.outValid.val t) (fun t => S.outByte.val t) a n

/-- Well-formed input: the last flag is set on the final pair only (and the list is not empty). -/
def WF (l : List (BitVec 8 × Bool)) : Prop :=
  ∃ (bs : List (BitVec 8)) (b : BitVec 8), l = bs.map (fun x => (x, false)) ++ [(b, true)]

/-- The contract of the abstract sponge service (the hypothesis; nothing here is a statement about Keccak):
    `busy` is set by an accepted `start` and cleared after `done`; no response signal is high while idle; a request
    that starts while idle and ends at its first `done` returns `F ds len ins` for a well-formed accepted input `ins`,
    and `done` is only reached after an input pair with the last flag was accepted. -/
structure OK (S : Svc dom) : Prop where
  busy0 : S.busy 0 = false
  busyStep : ∀ t, S.busy (t + 1) = (if S.busy t = true then !S.done.val t else S.start.val t)
  readyBusy : ∀ t, S.inReady.val t = true → S.busy t = true
  validBusy : ∀ t, S.outValid.val t = true → S.busy t = true
  doneBusy : ∀ t, S.done.val t = true → S.busy t = true
  doneAfterLast : ∀ t0 d, S.start.val t0 = true → S.busy t0 = false → t0 ≤ d → S.done.val d = true →
    (∀ t, t0 ≤ t → t < d → S.done.val t = false) → ∃ p ∈ S.ins t0 (d + 1 - t0), p.2 = true
  func : ∀ t0 d, S.start.val t0 = true → S.busy t0 = false → t0 ≤ d → S.done.val d = true →
    (∀ t, t0 ≤ t → t < d → S.done.val t = false) → WF (S.ins t0 (d + 1 - t0)) →
    S.outs t0 (d + 1 - t0) = S.F (S.ds.val t0) (S.len.val t0) (S.ins t0 (d + 1 - t0))

end Svc

/-- The arbiter's signals: its registers, the clients' request signals, the sponge it drives. `w` bits of owner. -/
structure Arb (dom : DomainConfig) (w : Nat) where
  S : Svc dom
  act : Signal dom Bool
  own : Signal dom (BitVec w)
  stR : Signal dom Bool
  std : Signal dom Bool
  aDs : Signal dom (BitVec 8)
  aLen : Signal dom (BitVec 16)
  bufV : Signal dom Bool
  bufB : Signal dom (BitVec 8)
  bufL : Signal dom Bool
  endR : Signal dom Bool
  req : BitVec w → Signal dom Bool
  cDs : BitVec w → Signal dom (BitVec 8)
  cLen : BitVec w → Signal dom (BitVec 16)
  cInValid : BitVec w → Signal dom Bool
  cInByte : BitVec w → Signal dom (BitVec 8)
  cInLast : BitVec w → Signal dom Bool
  sel : Signal dom (BitVec w)
  cg : Signal dom Bool

namespace Arb
variable {dom : DomainConfig} {w : Nat}

/-- The sponge's input-side readiness seen by the arbiter. -/
def shRdy (A : Arb dom w) (t : Nat) : Bool := !A.bufV.val t || A.S.inReady.val t
/-- A byte of the owner is stored in the one-byte register in this cycle. -/
def pushV (A : Arb dom w) (t : Nat) : Bool :=
  (A.act.val t && (A.cInValid (A.own.val t)).val t) && A.std.val t && !A.endR.val t && A.shRdy t
/-- What client `i` sees (all four are 0 unless `i` owns the grant). -/
def own_ (A : Arb dom w) (i : BitVec w) (t : Nat) : Bool := A.act.val t && decide (A.own.val t = i)
def rdy (A : Arb dom w) (i : BitVec w) (t : Nat) : Bool :=
  A.own_ i t && A.std.val t && !A.endR.val t && A.shRdy t
def ov (A : Arb dom w) (i : BitVec w) (t : Nat) : Bool := A.own_ i t && A.S.outValid.val t
def dn (A : Arb dom w) (i : BitVec w) (t : Nat) : Bool := A.own_ i t && A.S.done.val t
/-- The (byte, last) pairs client `i` got accepted in cycles `a .. a+n-1`, and the bytes it received. -/
def cIns (A : Arb dom w) (i : BitVec w) (a n : Nat) : List (BitVec 8 × Bool) :=
  acc (fun t => A.rdy i t && (A.cInValid i).val t) (fun t => ((A.cInByte i).val t, (A.cInLast i).val t)) a n
def cOuts (A : Arb dom w) (i : BitVec w) (a n : Nat) : List (BitVec 8) :=
  acc (fun t => A.ov i t) (fun t => A.S.outByte.val t) a n

/-- The register equations of the generated arbiter (scripts/pqc/sp_port_xform.py: `arb_head`, `arb_tail`), over
    `Signal.val`, and the wiring of the sponge's inputs to the arbiter's registers. -/
structure Spec (A : Arb dom w) : Prop where
  wStart : ∀ t, A.S.start.val t = A.stR.val t
  wDs : ∀ t, A.S.ds.val t = A.aDs.val t
  wLen : ∀ t, A.S.len.val t = A.aLen.val t
  wInV : ∀ t, A.S.inV.val t = A.bufV.val t
  wInB : ∀ t, A.S.inB.val t = A.bufB.val t
  wInL : ∀ t, A.S.inL.val t = A.bufL.val t
  cgDef : ∀ t, A.cg.val t = true ↔ (A.act.val t = false ∧ ∃ i, (A.req i).val t = true)
  act0 : A.act.val 0 = false
  stR0 : A.stR.val 0 = false
  std0 : A.std.val 0 = false
  bufV0 : A.bufV.val 0 = false
  actS : ∀ t, A.act.val (t + 1) = (if A.cg.val t = true then true else if A.S.done.val t = true then false else A.act.val t)
  ownS : ∀ t, A.own.val (t + 1) = (if A.cg.val t = true then A.sel.val t else A.own.val t)
  stRS : ∀ t, A.stR.val (t + 1) = A.cg.val t
  stdS : ∀ t, A.std.val (t + 1) = (if A.stR.val t = true then true else if A.S.done.val t = true then false else A.std.val t)
  dsS : ∀ t, A.aDs.val (t + 1) = (if A.cg.val t = true then (A.cDs (A.sel.val t)).val t else A.aDs.val t)
  lenS : ∀ t, A.aLen.val (t + 1) = (if A.cg.val t = true then (A.cLen (A.sel.val t)).val t else A.aLen.val t)
  bufVS : ∀ t, A.bufV.val (t + 1) = (if A.pushV t = true then true else (A.bufV.val t && !A.S.inReady.val t))
  bufBS : ∀ t, A.bufB.val (t + 1) = (if A.pushV t = true then (A.cInByte (A.own.val t)).val t else A.bufB.val t)
  bufLS : ∀ t, A.bufL.val (t + 1) = (if A.pushV t = true then (A.cInLast (A.own.val t)).val t else A.bufL.val t)
  endS : ∀ t, A.endR.val (t + 1) =
    (if A.cg.val t = true then false else if (A.pushV t && (A.cInLast (A.own.val t)).val t) = true then true else A.endR.val t)

variable {A : Arb dom w}

/-- Invariants: the sponge is busy only while the arbiter holds a grant; a `start` pulse comes only to an idle sponge
    with a grant held; `std` implies a grant. -/
theorem inv (hA : A.Spec) (hS : A.S.OK) : ∀ t,
    (A.S.busy t = true → A.act.val t = true) ∧
    (A.stR.val t = true → A.act.val t = true ∧ A.S.busy t = false) ∧
    (A.std.val t = true → A.act.val t = true) := by
  intro t
  induction t with
  | zero =>
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
    · rw [hS.busy0] at h; exact absurd h (by decide)
    · rw [hA.stR0] at h; exact absurd h (by decide)
    · rw [hA.std0] at h; exact absurd h (by decide)
  | succ t ih =>
    obtain ⟨i1, i2, i3⟩ := ih
    have hstart := hA.wStart t
    by_cases hcg : A.cg.val t = true
    · have hact : A.act.val t = false := ((hA.cgDef t).1 hcg).1
      have hbusy : A.S.busy t = false := by
        cases hb : A.S.busy t
        · rfl
        · rw [i1 hb] at hact; exact absurd hact (by decide)
      have hst : A.stR.val t = false := by
        cases h : A.stR.val t
        · rfl
        · rw [(i2 h).1] at hact; exact absurd hact (by decide)
      have hact' : A.act.val (t + 1) = true := by rw [hA.actS, if_pos hcg]
      refine ⟨fun _ => hact', fun _ => ⟨hact', ?_⟩, fun _ => hact'⟩
      rw [hS.busyStep, hbusy, if_neg (by decide), hstart, hst]
    · have hcg' : A.cg.val t = false := by simpa using hcg
      have hstR' : A.stR.val (t + 1) = false := by rw [hA.stRS, hcg']
      refine ⟨?_, fun h => by rw [hstR'] at h; exact absurd h (by decide), ?_⟩
      · intro hb'
        rw [hS.busyStep] at hb'
        by_cases hb : A.S.busy t = true
        · rw [if_pos hb] at hb'
          have hd : A.S.done.val t = false := by simpa using hb'
          rw [hA.actS, if_neg hcg, if_neg (by simp [hd])]; exact i1 hb
        · rw [if_neg hb, hstart] at hb'
          obtain ⟨ha, hbz⟩ := i2 hb'
          have hd : A.S.done.val t = false := by
            cases h : A.S.done.val t
            · rfl
            · rw [hS.doneBusy t h] at hbz; exact absurd hbz (by decide)
          rw [hA.actS, if_neg hcg, if_neg (by simp [hd])]; exact ha
      · intro h3
        rw [hA.stdS] at h3
        by_cases hs : A.stR.val t = true
        · obtain ⟨ha, hbz⟩ := i2 hs
          have hd : A.S.done.val t = false := by
            cases h : A.S.done.val t
            · rfl
            · rw [hS.doneBusy t h] at hbz; exact absurd hbz (by decide)
          rw [hA.actS, if_neg hcg, if_neg (by simp [hd])]; exact ha
        · rw [if_neg hs] at h3
          by_cases hd : A.S.done.val t = true
          · rw [if_pos hd] at h3; exact absurd h3 (by decide)
          · rw [if_neg hd] at h3
            rw [hA.actS, if_neg hcg, if_neg hd]; exact i3 h3

/-- Exclusivity: in every cycle at most one client sees `inReady`, `outValid` or `done`; a client without the grant sees none. -/
theorem excl_rdy (i j : BitVec w) (t : Nat) (hi : A.rdy i t = true) (hj : A.rdy j t = true) : i = j := by
  simp [rdy, own_] at hi hj
  rw [← hi.1.1.1.2, ← hj.1.1.1.2]

theorem excl_ov (i j : BitVec w) (t : Nat) (hi : A.ov i t = true) (hj : A.ov j t = true) : i = j := by
  simp [ov, own_] at hi hj
  rw [← hi.1.2, ← hj.1.2]

theorem excl_dn (i j : BitVec w) (t : Nat) (hi : A.dn i t = true) (hj : A.dn j t = true) : i = j := by
  simp [dn, own_] at hi hj
  rw [← hi.1.2, ← hj.1.2]

/-- Waiting: a client that does not own the grant sees no response. -/
theorem waiting_silent (i : BitVec w) (t : Nat) (h : A.own_ i t = false) :
    A.rdy i t = false ∧ A.ov i t = false ∧ A.dn i t = false := by
  simp [rdy, ov, dn, h]

/-- The `start` pulse reaches an idle sponge. -/
theorem start_idle (hA : A.Spec) (hS : A.S.OK) (t : Nat) (h : A.S.start.val t = true) :
    A.S.busy t = false := by
  rw [hA.wStart] at h
  exact ((inv hA hS t).2.1 h).2

/-- During a granted request: the grant stays with the client until the sponge's first `done` (inclusive). -/
theorem window (hA : A.Spec) (hS : A.S.OK) (g d : Nat) (hg : A.cg.val g = true)
    (hfirst : ∀ t, g + 1 ≤ t → t < d → A.S.done.val t = false) :
    ∀ k, g + 1 + k ≤ d → A.act.val (g + 1 + k) = true ∧ A.own.val (g + 1 + k) = A.sel.val g := by
  intro k
  induction k with
  | zero =>
    intro _
    refine ⟨?_, ?_⟩
    · rw [hA.actS, if_pos hg]
    · rw [hA.ownS, if_pos hg]
  | succ k ih =>
    intro hk
    obtain ⟨ha, ho⟩ := ih (by omega)
    have hcg : A.cg.val (g + 1 + k) = false := by
      cases h : A.cg.val (g + 1 + k)
      · rfl
      · have := ((hA.cgDef _).1 h).1; rw [ha] at this; exact absurd this (by decide)
    have hd : A.S.done.val (g + 1 + k) = false := hfirst _ (by omega) (by omega)
    have e : g + 1 + (k + 1) = (g + 1 + k) + 1 := by omega
    rw [e]
    refine ⟨?_, ?_⟩
    · rw [hA.actS, hcg, hd]; simpa using ha
    · rw [hA.ownS, hcg]; simpa using ho

/-- The buffer register accounts exactly for the difference between the bytes the owner got accepted and the bytes the
    sponge accepted: from the grant to cycle `g + 1 + k`, client list = sponge list ++ the pending byte (if any). -/
theorem buffer_inv (hA : A.Spec) (hS : A.S.OK) (g d : Nat) (hg : A.cg.val g = true)
    (hclean : A.bufV.val g = false)
    (hfirst : ∀ t, g + 1 ≤ t → t < d → A.S.done.val t = false) :
    ∀ k, g + 1 + k ≤ d + 1 →
      A.cIns (A.sel.val g) (g + 1) k
        = A.S.ins (g + 1) k ++ (if A.bufV.val (g + 1 + k) = true then [(A.bufB.val (g + 1 + k), A.bufL.val (g + 1 + k))] else []) := by
  have hact : A.act.val g = false := ((hA.cgDef g).1 hg).1
  have hbuf1 : A.bufV.val (g + 1) = false := by
    rw [hA.bufVS, hclean]
    have : A.pushV g = false := by simp [pushV, hact]
    rw [this]; simp
  intro k
  induction k with
  | zero =>
    intro _
    simp [cIns, Svc.ins, acc, hbuf1]
  | succ k ih =>
    intro hk
    have ih := ih (by omega)
    obtain ⟨ha, ho⟩ := window hA hS g d hg hfirst k (by omega)
    have e : g + 1 + (k + 1) = (g + 1 + k) + 1 := by omega
    -- one step of the lists
    have hC : A.cIns (A.sel.val g) (g + 1) (k + 1) = A.cIns (A.sel.val g) (g + 1) k ++
        (if (A.rdy (A.sel.val g) (g + 1 + k) && (A.cInValid (A.sel.val g)).val (g + 1 + k)) = true
          then [((A.cInByte (A.sel.val g)).val (g + 1 + k), (A.cInLast (A.sel.val g)).val (g + 1 + k))] else []) := by
      simp only [cIns]; rw [acc_succ]
    have hSp : A.S.ins (g + 1) (k + 1) = A.S.ins (g + 1) k ++
        (if (A.S.inV.val (g + 1 + k) && A.S.inReady.val (g + 1 + k)) = true
          then [(A.S.inB.val (g + 1 + k), A.S.inL.val (g + 1 + k))] else []) := by
      simp only [Svc.ins]; rw [acc_succ]
    rw [e, hC, hSp, ih]
    obtain ⟨t, ht⟩ : ∃ t, g + 1 + k = t := ⟨_, rfl⟩
    rw [ht] at ha ho ⊢
    have hown : A.own.val t = A.sel.val g := ho
    have hpush : (A.rdy (A.sel.val g) t && (A.cInValid (A.sel.val g)).val t) = A.pushV t := by
      have h1 : A.own_ (A.sel.val g) t = true := by simp [own_, ha, ho]
      unfold rdy; unfold pushV; rw [h1, ha, ho]
      generalize (A.cInValid (A.sel.val g)).val t = v
      generalize A.std.val t = s
      generalize A.endR.val t = e
      generalize A.shRdy t = r
      cases v <;> cases s <;> cases e <;> cases r <;> rfl
    have hshr : A.pushV t = true → (A.bufV.val t = false ∨ A.S.inReady.val t = true) := by
      intro hp
      have hr : A.shRdy t = true := by
        unfold pushV at hp; exact ((Bool.and_eq_true _ _).mp hp).2
      unfold shRdy at hr
      by_cases hb : A.bufV.val t = true
      · right; rw [hb] at hr; simpa using hr
      · left; simpa using hb
    rw [hpush, hA.wInV, hA.wInB, hA.wInL, hA.bufVS t, hA.bufBS t, hA.bufLS t, hown]
    by_cases hp : A.pushV t = true
    · by_cases hb : A.bufV.val t = true
      · have hr : A.S.inReady.val t = true := by
          rcases hshr hp with h | h
          · rw [hb] at h; exact absurd h (by decide)
          · exact h
        simp [hp, hb, hr]
      · have hb' : A.bufV.val t = false := by simpa using hb
        simp [hp, hb']
    · have hp' : A.pushV t = false := by simpa using hp
      by_cases hb : A.bufV.val t = true
      · by_cases hr : A.S.inReady.val t = true
        · simp [hp', hb, hr]
        · have hr' : A.S.inReady.val t = false := by simpa using hr
          simp [hp', hb, hr']
      · have hb' : A.bufV.val t = false := by simpa using hb
        simp [hp', hb']

/-- FUNCTION PRESERVATION. Client `c = sel g` is granted at cycle `g` (the arbiter was free and `c` requested);
    the sponge's first `done` after the grant is at cycle `d`; the buffer was empty at `g`; the bytes the client got
    accepted are well-formed (the last flag on its final byte only). Then, over the cycles `g+1 .. d`:
    * the bytes the client received equal `F ds len ins`, with `ds`/`len` the client's values at the grant and `ins`
      the (byte, last) pairs the client itself got accepted: what a private sponge with the same contract returns;
    * the list the shared sponge accepted equals that same list (no byte lost, added or reordered);
    * the buffer is empty again after `d`. -/
theorem transparency (hA : A.Spec) (hS : A.S.OK) (g d : Nat) (hg : A.cg.val g = true)
    (hclean : A.bufV.val g = false) (hge : g + 1 ≤ d) (hd : A.S.done.val d = true)
    (hfirst : ∀ t, g + 1 ≤ t → t < d → A.S.done.val t = false)
    (hwf : Svc.WF (A.cIns (A.sel.val g) (g + 1) (d - g))) :
    A.cOuts (A.sel.val g) (g + 1) (d - g)
        = A.S.F ((A.cDs (A.sel.val g)).val g) ((A.cLen (A.sel.val g)).val g) (A.cIns (A.sel.val g) (g + 1) (d - g)) ∧
    A.S.ins (g + 1) (d - g) = A.cIns (A.sel.val g) (g + 1) (d - g) ∧
    A.bufV.val (d + 1) = false := by
  have hn : d + 1 - (g + 1) = d - g := by omega
  have hbi := buffer_inv hA hS g d hg hclean hfirst (d - g) (by omega)
  have e1 : g + 1 + (d - g) = d + 1 := by omega
  rw [e1] at hbi
  -- the sponge was idle when the start pulse came
  have hstart : A.S.start.val (g + 1) = true := by rw [hA.wStart, hA.stRS]; exact hg
  have hidle := start_idle hA hS (g + 1) hstart
  have hlast := hS.doneAfterLast (g + 1) d hstart hidle hge hd hfirst
  rw [hn] at hlast
  -- the pending byte is empty
  have hpend : A.bufV.val (d + 1) = false := by
    by_cases hb : A.bufV.val (d + 1) = true
    · exfalso
      rw [if_pos hb] at hbi
      obtain ⟨bs, b, hw⟩ := hwf
      rw [hw] at hbi
      have hi := List.append_inj' hbi (by simp)
      obtain ⟨hl, _⟩ := hi
      obtain ⟨p, hp, hp2⟩ := hlast
      rw [← hl] at hp
      simp only [List.mem_map] at hp
      obtain ⟨x, _, hx⟩ := hp
      rw [← hx] at hp2
      simp at hp2
    · simpa using hb
  rw [hpend] at hbi
  simp at hbi
  have hbi' : A.S.ins (g + 1) (d - g) = A.cIns (A.sel.val g) (g + 1) (d - g) := hbi.symm
  have hfun := hS.func (g + 1) d hstart hidle hge hd hfirst (by rw [hn, hbi']; exact hwf)
  rw [hn] at hfun
  have hds : A.S.ds.val (g + 1) = (A.cDs (A.sel.val g)).val g := by
    rw [hA.wDs, hA.dsS, if_pos hg]
  have hln : A.S.len.val (g + 1) = (A.cLen (A.sel.val g)).val g := by
    rw [hA.wLen, hA.lenS, if_pos hg]
  refine ⟨?_, hbi', hpend⟩
  rw [hds, hln, hbi'] at hfun
  have hco : A.cOuts (A.sel.val g) (g + 1) (d - g) = A.S.outs (g + 1) (d - g) := by
    apply acc_congr
    intro k hk
    obtain ⟨ha, ho⟩ := window hA hS g d hg hfirst k (by omega)
    have : A.own_ (A.sel.val g) (g + 1 + k) = true := by simp [own_, ha, ho]
    refine ⟨?_, fun _ => rfl⟩
    simp [ov, this]
  rw [hco, hfun]

/-! ### N clients (the 7-client top)

`transparency` above is already stated for ANY owner width `w` and any family of clients (`req`, `cDs`, ... are
functions of the client index): it is not specific to 2 or 3 clients. What `ArbSpec` leaves abstract is the select
`sel` (which requesting client is granted). The generated arbiter (`sp_port_xform.py arb_tail`) builds `sel` as a
fixed-priority mux chain over `n` clients: `mux req0 0 (mux req1 1 (... (n-1)))`. Below that chain is modelled as
`prioAux` and proved to return a requesting client, the lowest one, when any of the clients `i .. i+k` requests.
`transparency_N` then states the result for the `n`-client instance: the client that is served is a requesting client
(the lowest-numbered one), and it receives `F ds len ins`. `n = 7`, `w = 3` is the signer top (`--shared-all`). -/

/-- The priority chain: clients `i .. i+k`, the lowest requesting index, or `i + k` if none (the generated default). -/
def prioAux (req : Nat → Bool) (i : Nat) : Nat → Nat
  | 0 => i
  | k + 1 => if req i = true then i else prioAux req (i + 1) k

theorem prioAux_bounds (req : Nat → Bool) (k : Nat) : ∀ i, i ≤ prioAux req i k ∧ prioAux req i k ≤ i + k := by
  induction k with
  | zero => intro i; simp [prioAux]
  | succ k ih =>
    intro i
    unfold prioAux
    by_cases h : req i = true
    · simp [h]
    · rw [if_neg h]
      have := ih (i + 1)
      constructor <;> omega

/-- If a client in `i .. i+k` requests, the chain returns a requesting client. -/
theorem prioAux_req (req : Nat → Bool) (k : Nat) : ∀ i j, i ≤ j → j ≤ i + k → req j = true → req (prioAux req i k) = true := by
  induction k with
  | zero =>
    intro i j h1 h2 hj
    have : j = i := by omega
    subst this; simpa [prioAux] using hj
  | succ k ih =>
    intro i j h1 h2 hj
    unfold prioAux
    by_cases h : req i = true
    · simp [h]
    · rw [if_neg h]
      have hji : i + 1 ≤ j := by
        by_cases e : j = i
        · subst e; exact absurd hj h
        · omega
      exact ih (i + 1) j hji (by omega) hj

/-- No client below the returned index requests. -/
theorem prioAux_min (req : Nat → Bool) (k : Nat) : ∀ i j, i ≤ j → j < prioAux req i k → req j = false := by
  induction k with
  | zero => intro i j h1 h2; simp [prioAux] at h2; omega
  | succ k ih =>
    intro i j h1 h2
    unfold prioAux at h2
    by_cases h : req i = true
    · simp [h] at h2; omega
    · rw [if_neg h] at h2
      by_cases e : j = i
      · subst e; simpa using h
      · exact ih (i + 1) j (by omega) h2

/-- The `n`-client instance: the arbiter's select is the priority chain over the clients `0 .. n-1`, and no client
    index `≥ n` ever requests (the owner register is `w` bits wide, `n ≤ 2^w`). Then at a grant the selected client
    requests, no lower-numbered client requests, and `transparency` holds for it. -/
theorem transparency_N (hA : A.Spec) (hS : A.S.OK) (n : Nat) (hn0 : 0 < n) (hn : n ≤ 2 ^ w)
    (hnone : ∀ t (j : BitVec w), n ≤ j.toNat → (A.req j).val t = false)
    (hsel : ∀ t, A.sel.val t = BitVec.ofNat w (prioAux (fun j => (A.req (BitVec.ofNat w j)).val t) 0 (n - 1)))
    (g d : Nat) (hg : A.cg.val g = true)
    (hclean : A.bufV.val g = false) (hge : g + 1 ≤ d) (hd : A.S.done.val d = true)
    (hfirst : ∀ t, g + 1 ≤ t → t < d → A.S.done.val t = false)
    (hwf : Svc.WF (A.cIns (A.sel.val g) (g + 1) (d - g))) :
    (A.req (A.sel.val g)).val g = true ∧
    (∀ j : BitVec w, j.toNat < (A.sel.val g).toNat → (A.req j).val g = false) ∧
    A.cOuts (A.sel.val g) (g + 1) (d - g)
        = A.S.F ((A.cDs (A.sel.val g)).val g) ((A.cLen (A.sel.val g)).val g) (A.cIns (A.sel.val g) (g + 1) (d - g)) ∧
    A.S.ins (g + 1) (d - g) = A.cIns (A.sel.val g) (g + 1) (d - g) ∧
    A.bufV.val (d + 1) = false := by
  have htr := transparency hA hS g d hg hclean hge hd hfirst hwf
  obtain ⟨i, hi⟩ := ((hA.cgDef g).1 hg).2
  have hlt : i.toNat < n := by
    by_cases h : i.toNat < n
    · exact h
    · have := hnone g i (by omega); rw [hi] at this; exact absurd this (by decide)
  have hreqF : (fun j => (A.req (BitVec.ofNat w j)).val g) i.toNat = true := by
    simp only [BitVec.ofNat_toNat, BitVec.setWidth_eq]; exact hi
  have hpr := prioAux_req (fun j => (A.req (BitVec.ofNat w j)).val g) (n - 1) 0 i.toNat (by omega) (by omega) hreqF
  have hb := prioAux_bounds (fun j => (A.req (BitVec.ofNat w j)).val g) (n - 1) 0
  have hlt2 : 2 ^ w > prioAux (fun j => (A.req (BitVec.ofNat w j)).val g) 0 (n - 1) := by omega
  have hsv : (A.sel.val g).toNat = prioAux (fun j => (A.req (BitVec.ofNat w j)).val g) 0 (n - 1) := by
    rw [hsel g, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt2]
  have hselv : A.sel.val g = BitVec.ofNat w (prioAux (fun j => (A.req (BitVec.ofNat w j)).val g) 0 (n - 1)) := hsel g
  refine ⟨?_, ?_, htr⟩
  · rw [hselv]; exact hpr
  · intro j hj
    have hmin := prioAux_min (fun j => (A.req (BitVec.ofNat w j)).val g) (n - 1) 0 j.toNat (by omega) (by omega)
    simpa using hmin

end Arb

end Sparkle.IP.PQC.Proof.SpArbiter

#print axioms Sparkle.IP.PQC.Proof.SpArbiter.Arb.transparency
#print axioms Sparkle.IP.PQC.Proof.SpArbiter.Arb.inv
#print axioms Sparkle.IP.PQC.Proof.SpArbiter.Arb.buffer_inv
#print axioms Sparkle.IP.PQC.Proof.SpArbiter.Arb.window
#print axioms Sparkle.IP.PQC.Proof.SpArbiter.Arb.excl_rdy
#print axioms Sparkle.IP.PQC.Proof.SpArbiter.Arb.transparency_N
#print axioms Sparkle.IP.PQC.Proof.SpArbiter.Arb.prioAux_req
#print axioms Sparkle.IP.PQC.Proof.SpArbiter.Arb.prioAux_min
