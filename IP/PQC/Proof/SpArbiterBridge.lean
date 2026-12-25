/-
  IP.PQC.Proof.SpArbiterBridge — the bridge from the generated 3-client arbiter harness
  (Tests/PQC/SpArbiterHarness.lean, `spHarness`) to the register equations `Arb.Spec` of IP/PQC/Proof/SpArbiter.lean
  (notes/pqc/shared-sponge.md, section 13). Work in progress.
-/
import IP.PQC.SpongeHWNarrow
import IP.PQC.SpPort
import Tests.PQC.SpArbiterHarness
import IP.PQC.Proof.SpArbiter
import Sparkle.Verification.LoopProps

set_option linter.unusedVariables false

namespace Sparkle.IP.PQC.Proof.SpArbiterBridge

open Sparkle.Core Sparkle.Core.Domain Sparkle.Core.Signal

/-! ## 1. `circuit do` as a loop over its register state, and agreement of two loops -/

section Run
variable {dom : DomainConfig} {αs : List Type} {ρ : Type}

/-- The next-state function of a `circuit do` body (`runCircuitH`, Sparkle/Core/CircuitMonad.lean): one
    `Signal.register` per slot, fed by the slot's `<~` value computed from the live state `live`. -/
def nextOf (inits : HList αs)
    (body : RegList dom (HList αs) (Circuit.SigList dom αs) αs → Circuit (Circuit.SigList dom αs) ρ)
    (live : Signal dom (HList αs)) : Signal dom (HList αs) :=
  packRegister αs inits (body (mkRegList live αs (fun s => s) (fun f => f)) (mkHolds αs live)).snd

/-- What a `circuit do` body returns, computed from the live state `live`. -/
def viewOf (inits : HList αs)
    (body : RegList dom (HList αs) (Circuit.SigList dom αs) αs → Circuit (Circuit.SigList dom αs) ρ)
    (live : Signal dom (HList αs)) : ρ :=
  (body (mkRegList live αs (fun s => s) (fun f => f)) (mkHolds αs live)).fst

/-- `runCircuitH` is the view of its body at the loop of its next-state function (definitional). -/
theorem run_eq [HasDomain ρ dom] [HListWireable αs] [Inhabited (HList αs)] (inits : HList αs)
    (body : RegList dom (HList αs) (Circuit.SigList dom αs) αs → Circuit (Circuit.SigList dom αs) ρ) :
    runCircuitH inits body = viewOf inits body (Signal.loop (nextOf inits body)) := rfl

end Run

section Loops
variable {dom : DomainConfig} {σ τ : Type}

/-- Two loops agree (through a projection `π`) up to cycle `t` when their bodies agree at cycle 0 and each body's
    value at `i + 1 ≤ t` is determined (through `π`) by the argument's `π`-values at cycles `≤ i`. -/
theorem loop_proj_agree [Inhabited σ] (N1 N2 : Signal dom σ → Signal dom σ) (π : σ → τ) (t : Nat)
    (h0 : ∀ s1 s2, π ((N1 s1).val 0) = π ((N2 s2).val 0))
    (hS : ∀ s1 s2 i, i < t → (∀ j, j ≤ i → π (s1.val j) = π (s2.val j)) →
      π ((N1 s1).val (i + 1)) = π ((N2 s2).val (i + 1))) :
    ∀ i, i ≤ t → π ((Signal.loop N1).val i) = π ((Signal.loop N2).val i) := by
  intro i
  induction i using Nat.strongRecOn with
  | _ i ih =>
    intro hi
    show π (Signal.loopGo N1 i) = π (Signal.loopGo N2 i)
    rw [Signal.loopGo_eq, Signal.loopGo_eq]
    cases i with
    | zero => exact h0 _ _
    | succ k =>
      apply hS _ _ k (by omega)
      intro j hj
      show π (if j < k + 1 then Signal.loopGo N1 j else default) = π (if j < k + 1 then Signal.loopGo N2 j else default)
      rw [if_pos (by omega), if_pos (by omega)]
      exact ih j (by omega) (by omega)

/-- The fixpoint equation of a loop whose body is strictly causal (`Sparkle.Verification.LoopProps.loop_unfold`). -/
theorem loop_val_fix [Inhabited σ] (N : Signal dom σ → Signal dom σ)
    (hN : ∀ s1 s2 t, (∀ i, i < t → s1.val i = s2.val i) → (N s1).val t = (N s2).val t) (t : Nat) :
    (Signal.loop N).val t = (N (Signal.loop N)).val t :=
  congrFun (congrArg Signal.val (Sparkle.Verification.LoopProps.loop_unfold N hN)) t

end Loops

/-! ## 2. The narrow Keccak core: its `done` depends only on its `start` input -/

section Keccak
open Sparkle.IP.Crypto.Keccak256NarrowSt Sparkle.IP.Crypto.Keccak256HW
variable {dom : DomainConfig}

/-- The register state of `keccakF1600NarrowSt` (declaration order: x0..x24, n0..n24, cr0..cr4, cn0..cn4,
    busyR, prepR, doneR, pR, rR). -/
abbrev KS : List Type := [BitVec 64, BitVec 64, BitVec 64, BitVec 64, BitVec 64, BitVec 64, BitVec 64, BitVec 64, BitVec 64, BitVec 64, BitVec 64, BitVec 64, BitVec 64, BitVec 64, BitVec 64, BitVec 64, BitVec 64, BitVec 64, BitVec 64, BitVec 64, BitVec 64, BitVec 64, BitVec 64, BitVec 64, BitVec 64, BitVec 48, BitVec 48, BitVec 48, BitVec 48, BitVec 48, BitVec 48, BitVec 48, BitVec 48, BitVec 48, BitVec 48, BitVec 48, BitVec 48, BitVec 48, BitVec 48, BitVec 48, BitVec 48, BitVec 48, BitVec 48, BitVec 48, BitVec 48, BitVec 48, BitVec 48, BitVec 48, BitVec 48, BitVec 48, BitVec 64, BitVec 64, BitVec 64, BitVec 64, BitVec 64, BitVec 48, BitVec 48, BitVec 48, BitVec 48, BitVec 48, Bool, Bool, Bool, BitVec 2, BitVec 5]

def kInits : HList KS := ((0#64 : BitVec 64), (0#64 : BitVec 64), (0#64 : BitVec 64), (0#64 : BitVec 64), (0#64 : BitVec 64), (0#64 : BitVec 64), (0#64 : BitVec 64), (0#64 : BitVec 64), (0#64 : BitVec 64), (0#64 : BitVec 64), (0#64 : BitVec 64), (0#64 : BitVec 64), (0#64 : BitVec 64), (0#64 : BitVec 64), (0#64 : BitVec 64), (0#64 : BitVec 64), (0#64 : BitVec 64), (0#64 : BitVec 64), (0#64 : BitVec 64), (0#64 : BitVec 64), (0#64 : BitVec 64), (0#64 : BitVec 64), (0#64 : BitVec 64), (0#64 : BitVec 64), (0#64 : BitVec 64), (0#48 : BitVec 48), (0#48 : BitVec 48), (0#48 : BitVec 48), (0#48 : BitVec 48), (0#48 : BitVec 48), (0#48 : BitVec 48), (0#48 : BitVec 48), (0#48 : BitVec 48), (0#48 : BitVec 48), (0#48 : BitVec 48), (0#48 : BitVec 48), (0#48 : BitVec 48), (0#48 : BitVec 48), (0#48 : BitVec 48), (0#48 : BitVec 48), (0#48 : BitVec 48), (0#48 : BitVec 48), (0#48 : BitVec 48), (0#48 : BitVec 48), (0#48 : BitVec 48), (0#48 : BitVec 48), (0#48 : BitVec 48), (0#48 : BitVec 48), (0#48 : BitVec 48), (0#48 : BitVec 48), (0#64 : BitVec 64), (0#64 : BitVec 64), (0#64 : BitVec 64), (0#64 : BitVec 64), (0#64 : BitVec 64), (0#48 : BitVec 48), (0#48 : BitVec 48), (0#48 : BitVec 48), (0#48 : BitVec 48), (0#48 : BitVec 48), (false : Bool), (false : Bool), (false : Bool), (0#2 : BitVec 2), (0#5 : BitVec 5), ())

/-- The control registers busyR, prepR, doneR, pR, rR (slots 60..64). -/
def kCtl (s : HList KS) : Bool × Bool × Bool × BitVec 2 × BitVec 5 :=
  (s.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, s.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, s.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, s.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, s.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

/-- Their next state (transcription of the control lines of `keccakF1600NarrowSt`; checked by `rfl` below). -/
def kCtlNext (c : Bool × Bool × Bool × BitVec 2 × BitVec 5) (start : Bool) : Bool × Bool × Bool × BitVec 2 × BitVec 5 :=
  let busy := c.1; let prep := c.2.1; let p := c.2.2.2.1; let r := c.2.2.2.2
  let isLast := p == 3#2
  let startOk := start && !busy
  let lastCyc := busy && isLast
  let lastRound := lastCyc && !prep
  let finishing := lastRound && (r == 23#5)
  (startOk || (busy && !finishing), startOk || (prep && !isLast), finishing,
   (if busy then p + 1#2 else p), (if lastRound then (if r == 23#5 then 0#5 else r + 1#5) else r))

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 400000 in
set_option synthInstance.maxSize 100000 in
set_option synthInstance.maxHeartbeats 2000000 in
/-- The shape of `keccakF1600NarrowSt`: a loop over `KS`, with the control registers stepping by `kCtlNext`
    (definitional: every conjunct is `rfl`). -/
theorem kshape : ∃ (i2 : HListWireable KS) (i3 : Inhabited (HList KS))
    (B : Signal dom Bool → Signal dom Bool → Signal dom Bool → Signal dom (BitVec 5) → Signal dom (BitVec 64) →
      Signal dom Bool → RegList dom (HList KS) (Circuit.SigList dom KS) KS → Circuit (Circuit.SigList dom KS) (KeccakFOut dom)),
    (∀ a b c d e f, keccakF1600NarrowSt a b c d e f = @runCircuitH dom KS (KeccakFOut dom) _ i2 i3 kInits (B a b c d e f)) ∧
    (∀ a b c d e f live, kCtl ((nextOf kInits (B a b c d e f) live).val 0) = (false, false, false, 0#2, 0#5)) ∧
    (∀ a b c d e f live t, (viewOf kInits (B a b c d e f) live).done.val t = (kCtl (live.val t)).2.2.1) ∧
    (∀ a b c d e f live t,
      kCtl ((nextOf kInits (B a b c d e f) live).val (t + 1)) = kCtlNext (kCtl (live.val t)) (a.val t)) := by
  refine ⟨?i2, ?i3, ?B, fun a b c d e f => ?main, ?f0, ?f1, ?f2⟩
  case main =>
    unfold keccakF1600NarrowSt
    exact rfl
  case f0 => intro a b c d e f live; rfl
  case f1 => intro a b c d e f live t; rfl
  case f2 => intro a b c d e f live t; rfl

/-- Causality of the core's `done` in its `start` input (the other inputs may differ arbitrarily). -/
theorem kdone_agree (a1 b1 c1 e1 a2 b2 c2 e2 : Signal dom Bool) (d1 d2 : Signal dom (BitVec 5))
    (g1 g2 : Signal dom (BitVec 64)) (t : Nat) (h : ∀ i, i < t → a1.val i = a2.val i) :
    (keccakF1600NarrowSt a1 b1 c1 d1 g1 e1).done.val t = (keccakF1600NarrowSt a2 b2 c2 d2 g2 e2).done.val t := by
  obtain ⟨i2, i3, B, hEq, h0, hD, hS⟩ := (kshape (dom := dom))
  rw [hEq, hEq, run_eq, run_eq, hD, hD]
  have := loop_proj_agree (nextOf kInits (B a1 b1 c1 d1 g1 e1)) (nextOf kInits (B a2 b2 c2 d2 g2 e2)) kCtl t
    (fun s1 s2 => by rw [h0, h0])
    (fun s1 s2 i hi hj => by rw [hS, hS, hj i (Nat.le_refl i), h i hi]) t (Nat.le_refl t)
  rw [this]

end Keccak

/-! ## 3. The narrow sponge: `inReady` and `done` are causal in its inputs -/

section Sponge
open Sparkle.IP.PQC.SpongeHWNarrow
variable {dom : DomainConfig}

/-- Register state of `spongeHWNarrow`: stR laneR byteR dsR remR padR retSqR goPermR kfDonePrev doneR. -/
abbrev SS : List Type := [BitVec 3, BitVec 5, BitVec 3, BitVec 8, BitVec 16, Bool, Bool, Bool, Bool, Bool]

def spInits : HList SS := (0#3, 0#5, 0#3, 0#8, 0#16, false, false, false, false, false, ())

def spGoPerm (s : HList SS) : Bool := s.2.2.2.2.2.2.2.1
def spInReady (s : HList SS) : Bool := (s.1 == 1#3) && !s.2.2.2.2.2.1
def spDone (s : HList SS) (outReady : Bool) : Bool := ((s.1 == 3#3) && outReady) && (s.2.2.2.2.1 == 1#16)

/-- Next state of the sponge's registers (transcription of `spongeHWNarrow`; checked by `rfl` below). -/
def spNext (s : HList SS) (start : Bool) (ds : BitVec 8) (outLen : BitVec 16) (inValid : Bool) (inLast : Bool)
    (outReady : Bool) (kfDone : Bool) : HList SS :=
  let st := s.1; let lane := s.2.1; let byt := s.2.2.1; let dsR := s.2.2.2.1; let rem := s.2.2.2.2.1
  let pad := s.2.2.2.2.2.1; let retSq := s.2.2.2.2.2.2.1; let kfPrev := s.2.2.2.2.2.2.2.2.1
  let isIdle := st == 0#3; let isAbs := st == 1#3; let isPerm := st == 2#3; let isSq := st == 3#3
  let startI := isIdle && start
  let takeIn := isAbs && (inValid && !pad)
  let inject := isAbs && pad
  let wEn := takeIn || inject
  let full := (lane == 16#5) && (byt == 7#3)
  let laneNext := if byt == 7#3 then lane + 1#5 else lane
  let sqTake := isSq && outReady
  let lastOut := sqTake && (rem == 1#16)
  let toPermAbs := takeIn && full
  let sqFull := sqTake && (full && !lastOut)
  let toPerm := (toPermAbs || inject) || sqFull
  let stAfterCap := if retSq then 3#3 else 1#3
  let advance := (wEn || sqTake) && !full
  let resetPos := (startI || toPerm) || (isPerm && kfPrev)
  (if startI then 1#3 else if toPerm then 2#3 else if (isPerm && kfPrev) then stAfterCap else if lastOut then 0#3 else st,
   if resetPos then 0#5 else if advance then laneNext else lane,
   if resetPos then 0#3 else if advance then byt + 1#3 else byt,
   if startI then ds else dsR,
   if startI then outLen else if sqTake then rem - 1#16 else rem,
   if (startI || inject) then false else if (takeIn && inLast) then true else pad,
   if toPermAbs then false else if (inject || sqFull) then true else retSq,
   toPerm,
   isPerm && kfDone,
   lastOut, ())

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 400000 in
theorem spshape : ∃ (i2 : HListWireable SS) (i3 : Inhabited (HList SS))
    (B : Signal dom Bool → Signal dom (BitVec 8) → Signal dom (BitVec 16) → Signal dom Bool → Signal dom (BitVec 8) →
      Signal dom Bool → Signal dom Bool → RegList dom (HList SS) (Circuit.SigList dom SS) SS → Circuit (Circuit.SigList dom SS) (SpongeOut dom)),
    (∀ a b c d e f g, spongeHWNarrow a b c d e f g = @runCircuitH dom SS (SpongeOut dom) _ i2 i3 spInits (B a b c d e f g)) ∧
    (∀ a b c d e f g live, (nextOf spInits (B a b c d e f g) live).val 0 = spInits) ∧
    (∀ a b c d e f g live t, (viewOf spInits (B a b c d e f g) live).inReady.val t = spInReady (live.val t)) ∧
    (∀ a b c d e f g live t, (viewOf spInits (B a b c d e f g) live).done.val t = spDone (live.val t) (g.val t)) ∧
    (∀ a b c d e f g live t, ∃ (k1 k2 k3 k5 : Signal dom Bool) (k4 : Signal dom (BitVec 5)) (k6 : Signal dom (BitVec 64)),
      (nextOf spInits (B a b c d e f g) live).val (t + 1)
        = spNext (live.val t) (a.val t) (b.val t) (c.val t) (d.val t) (f.val t) (g.val t)
            ((Sparkle.IP.Crypto.Keccak256NarrowSt.keccakF1600NarrowSt k1 k2 k3 k4 k6 k5).done.val t) ∧
      (∀ i, k1.val i = spGoPerm (live.val i))) := by
  refine ⟨?i2, ?i3, ?B, fun a b c d e f g => ?main, ?f0, ?f1, ?f2, ?f3⟩
  case main =>
    unfold spongeHWNarrow
    exact rfl
  case f0 => intro a b c d e f g live; rfl
  case f1 => intro a b c d e f g live t; rfl
  case f2 => intro a b c d e f g live t; rfl
  case f3 => intro a b c d e f g live t; exact ⟨_, _, _, _, _, _, rfl, fun i => rfl⟩

/-- Causality of the sponge's `inReady` and `done`: inputs that agree before cycle `t` (and `outReady` at `t`) give
    the same `inReady` and `done` at `t`. The byte input `inByte` (`e`) and the permutation's data path do not matter. -/
theorem sp_agree (a1 a2 d1 d2 f1 f2 g1 g2 : Signal dom Bool) (b1 b2 e1 e2 : Signal dom (BitVec 8))
    (c1 c2 : Signal dom (BitVec 16)) (t : Nat)
    (h : ∀ i, i < t → a1.val i = a2.val i ∧ b1.val i = b2.val i ∧ c1.val i = c2.val i ∧ d1.val i = d2.val i ∧
      f1.val i = f2.val i ∧ g1.val i = g2.val i)
    (hg : g1.val t = g2.val t) :
    (spongeHWNarrow a1 b1 c1 d1 e1 f1 g1).inReady.val t = (spongeHWNarrow a2 b2 c2 d2 e2 f2 g2).inReady.val t ∧
    (spongeHWNarrow a1 b1 c1 d1 e1 f1 g1).done.val t = (spongeHWNarrow a2 b2 c2 d2 e2 f2 g2).done.val t := by
  obtain ⟨i2, i3, B, hEq, h0, hR, hD, hS⟩ := (spshape (dom := dom))
  have hL := loop_proj_agree (nextOf spInits (B a1 b1 c1 d1 e1 f1 g1)) (nextOf spInits (B a2 b2 c2 d2 e2 f2 g2)) id t
    (fun s1 s2 => by simp only [id]; rw [h0, h0])
    (fun s1 s2 i hi hj => by
      obtain ⟨k1, k2, k3, k5, k4, k6, x1, hk⟩ := hS a1 b1 c1 d1 e1 f1 g1 s1 i
      obtain ⟨m1, m2, m3, m5, m4, m6, x2, hm⟩ := hS a2 b2 c2 d2 e2 f2 g2 s2 i
      simp only [id] at hj ⊢
      obtain ⟨ha, hb, hc, hd, hf, hg'⟩ := h i hi
      rw [x1, x2, hj i (Nat.le_refl i), ha, hb, hc, hd, hf, hg']
      rw [kdone_agree k1 k2 k3 k5 m1 m2 m3 m5 k4 m4 k6 m6 i (fun j hj' => by rw [hk, hm, hj j (by omega)])])
  have hT := hL t (Nat.le_refl t)
  simp only [id] at hT
  rw [hEq, hEq, run_eq, run_eq, hR, hR, hD, hD, hT, hg]
  exact ⟨rfl, rfl⟩

end Sponge

/-! ## 4. The client adapter `spClient`: its request registers are causal in the response `done` -/

section Client
open Sparkle.IP.PQC.SpPort
variable {dom : DomainConfig}

/-- Register state of `spClient`: reqR dsR lenR. -/
abbrev CS : List Type := [Bool, BitVec 8, BitVec 16]

def clInits : HList CS := (false, 0#8, 0#16, ())

def clNext (s : HList CS) (start : Bool) (ds : BitVec 8) (outLen : BitVec 16) (rDone : Bool) : HList CS :=
  (if start then true else if rDone then false else s.1, if start then ds else s.2.1, if start then outLen else s.2.2.1, ())

set_option maxHeartbeats 4000000 in
theorem clshape : ∃ (i2 : HListWireable CS) (i3 : Inhabited (HList CS))
    (B : Signal dom Bool → Signal dom (BitVec 8) → Signal dom (BitVec 16) → Signal dom Bool → Signal dom (BitVec 8) →
      Signal dom Bool → Signal dom Bool → Signal dom Bool → Signal dom (BitVec 8) → Signal dom Bool →
      RegList dom (HList CS) (Circuit.SigList dom CS) CS → Circuit (Circuit.SigList dom CS) (SpCli dom)),
    (∀ a b c d e f g h i j, spClient a b c d e f g h i j = @runCircuitH dom CS (SpCli dom) _ i2 i3 clInits (B a b c d e f g h i j)) ∧
    (∀ a b c d e f g h i j live, (nextOf clInits (B a b c d e f g h i j) live).val 0 = clInits) ∧
    (∀ a b c d e f g h i j live t, (nextOf clInits (B a b c d e f g h i j) live).val (t + 1)
        = clNext (live.val t) (a.val t) (b.val t) (c.val t) (j.val t)) ∧
    (∀ a b c d e f g h i j live t,
      (viewOf clInits (B a b c d e f g h i j) live).req.val t = (live.val t).1 ∧
      (viewOf clInits (B a b c d e f g h i j) live).ds.val t = (live.val t).2.1 ∧
      (viewOf clInits (B a b c d e f g h i j) live).outLen.val t = (live.val t).2.2.1) := by
  refine ⟨?i2, ?i3, ?B, fun a b c d e f g h i j => ?main, ?f0, ?f1, ?f2⟩
  case main =>
    unfold spClient
    exact rfl
  case f0 => intro a b c d e f g h i j live; rfl
  case f1 => intro a b c d e f g h i j live t; rfl
  case f2 => intro a b c d e f g h i j live t; exact ⟨rfl, rfl, rfl⟩

/-- The pass-through ports of `spClient` (definitional). -/
theorem spClient_ports (a : Signal dom Bool) (b : Signal dom (BitVec 8)) (c : Signal dom (BitVec 16)) (d : Signal dom Bool)
    (e : Signal dom (BitVec 8)) (f g h : Signal dom Bool) (i : Signal dom (BitVec 8)) (j : Signal dom Bool) :
    (spClient a b c d e f g h i j).inReady = g ∧ (spClient a b c d e f g h i j).outValid = h ∧
    (spClient a b c d e f g h i j).outByte = i ∧ (spClient a b c d e f g h i j).done = j ∧
    (spClient a b c d e f g h i j).inValid = d ∧ (spClient a b c d e f g h i j).inByte = e ∧
    (spClient a b c d e f g h i j).inLast = f :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The request register and the latched `ds`/`outLen` of `spClient` at cycle `t` depend on `rDone` only before `t`. -/
theorem cl_agree (a : Signal dom Bool) (b : Signal dom (BitVec 8)) (c : Signal dom (BitVec 16)) (d : Signal dom Bool)
    (e : Signal dom (BitVec 8)) (f g1 g2 h1 h2 : Signal dom Bool) (i1 i2 : Signal dom (BitVec 8)) (j1 j2 : Signal dom Bool)
    (t : Nat) (hj : ∀ k, k < t → j1.val k = j2.val k) :
    (spClient a b c d e f g1 h1 i1 j1).req.val t = (spClient a b c d e f g2 h2 i2 j2).req.val t ∧
    (spClient a b c d e f g1 h1 i1 j1).ds.val t = (spClient a b c d e f g2 h2 i2 j2).ds.val t ∧
    (spClient a b c d e f g1 h1 i1 j1).outLen.val t = (spClient a b c d e f g2 h2 i2 j2).outLen.val t := by
  obtain ⟨w2, w3, B, hEq, h0, hS, hV⟩ := (clshape (dom := dom))
  have hL := loop_proj_agree (nextOf clInits (B a b c d e f g1 h1 i1 j1)) (nextOf clInits (B a b c d e f g2 h2 i2 j2)) id t
    (fun s1 s2 => by simp only [id]; rw [h0, h0])
    (fun s1 s2 k hk hs => by simp only [id] at hs ⊢; rw [hS, hS, hs k (Nat.le_refl k), hj k hk])
  have hT := hL t (Nat.le_refl t)
  simp only [id] at hT
  rw [hEq, hEq, run_eq, run_eq]
  obtain ⟨r1, d1, l1⟩ := hV a b c d e f g1 h1 i1 j1 (Signal.loop (nextOf clInits (B a b c d e f g1 h1 i1 j1))) t
  obtain ⟨r2, d2, l2⟩ := hV a b c d e f g2 h2 i2 j2 (Signal.loop (nextOf clInits (B a b c d e f g2 h2 i2 j2))) t
  rw [r1, r2, d1, d2, l1, l2, hT]
  exact ⟨rfl, rfl, rfl⟩

end Client

/-! ## 5. The 3-client harness `Tests.PQC.SpArbiterHarness.spHarness`

`spHarnessInt` is the generated `circuit do` text of `spHarness` (scripts/pqc/gen_sp_harness.py) copied verbatim, with a
wider `return` record exposing the arbiter registers, the sponge, the three clients, `canGrant` and `selIdx`; its `out`
field is exactly the harness output (`spHarness_eq`, by `rfl`: if the generated text changes, that proof breaks). -/

section Harness
open Sparkle.Tests.PQC.SpArbiterHarness
open Sparkle.IP.PQC.SpPort (SpCli spClient)
open Sparkle.IP.PQC.SpongeHWNarrow (SpongeOut spongeHWNarrow)

structure HInt (dom : DomainConfig) where
  act : Signal dom Bool
  own : Signal dom (BitVec 2)
  stR : Signal dom Bool
  std : Signal dom Bool
  aDs : Signal dom (BitVec 8)
  aLen : Signal dom (BitVec 16)
  bufV : Signal dom Bool
  bufB : Signal dom (BitVec 8)
  bufL : Signal dom Bool
  endR : Signal dom Bool
  sp : SpongeOut dom
  cA : SpCli dom
  cB : SpCli dom
  cC : SpCli dom
  canGrant : Signal dom Bool
  selIdx : Signal dom (BitVec 2)
  out : HarnessOut dom

instance {dom : DomainConfig} : Sparkle.Core.HasDomain (HInt dom) dom := ⟨⟩

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 400000 in
def spHarnessInt {dom : DomainConfig}
    (startA : Signal dom Bool) (dsA : Signal dom (BitVec 8)) (lenA : Signal dom (BitVec 16))
    (validA : Signal dom Bool) (byteA : Signal dom (BitVec 8)) (lastA : Signal dom Bool)
    (startB : Signal dom Bool) (dsB : Signal dom (BitVec 8)) (lenB : Signal dom (BitVec 16))
    (validB : Signal dom Bool) (byteB : Signal dom (BitVec 8)) (lastB : Signal dom Bool)
    (startC : Signal dom Bool) (dsC : Signal dom (BitVec 8)) (lenC : Signal dom (BitVec 16))
    (validC : Signal dom Bool) (byteC : Signal dom (BitVec 8)) (lastC : Signal dom Bool)
    (mutGrant : Signal dom Bool) (mutFlip : Signal dom Bool) : HInt dom :=
  circuit do
    let aActR ← Signal.reg false
    let aOwnR ← Signal.reg (0#2)
    let aStR ← Signal.reg false
    let aStdR ← Signal.reg false
    let aDsR ← Signal.reg (0#8)
    let aLenR ← Signal.reg (0#16)
    let aBufV ← Signal.reg false
    let aBufB ← Signal.reg (0#8)
    let aBufL ← Signal.reg false
    let aEndR ← Signal.reg false
    let shSp := Sparkle.IP.PQC.SpongeHWNarrow.spongeHWNarrow (aStR : Signal dom Bool) (aDsR : Signal dom (BitVec 8)) (aLenR : Signal dom (BitVec 16)) (aBufV : Signal dom Bool) (aBufB : Signal dom (BitVec 8)) (aBufL : Signal dom Bool) (Signal.pure true : Signal dom Bool)
    let shRdy := ((~~~(aBufV : Signal dom Bool) : Signal dom Bool) ||| shSp.inReady : Signal dom Bool)
    let shByte := (Signal.mux mutFlip (shSp.outByte ^^^ (Signal.pure 1#8 : Signal dom (BitVec 8)) : Signal dom (BitVec 8)) shSp.outByte : Signal dom (BitVec 8))
    let ownA := ((aActR : Signal dom Bool) &&& ((aOwnR : Signal dom (BitVec 2)) === (0#2 : BitVec 2) : Signal dom Bool) : Signal dom Bool)
    let rdyA := (((ownA &&& (aStdR : Signal dom Bool) : Signal dom Bool) &&& (~~~(aEndR : Signal dom Bool) : Signal dom Bool) : Signal dom Bool) &&& shRdy : Signal dom Bool)
    let ovA := (ownA &&& shSp.outValid : Signal dom Bool)
    let dnA := (ownA &&& shSp.done : Signal dom Bool)
    let ownB := ((aActR : Signal dom Bool) &&& ((aOwnR : Signal dom (BitVec 2)) === (1#2 : BitVec 2) : Signal dom Bool) : Signal dom Bool)
    let rdyB := (((ownB &&& (aStdR : Signal dom Bool) : Signal dom Bool) &&& (~~~(aEndR : Signal dom Bool) : Signal dom Bool) : Signal dom Bool) &&& shRdy : Signal dom Bool)
    let ovB := (ownB &&& shSp.outValid : Signal dom Bool)
    let dnB := (ownB &&& shSp.done : Signal dom Bool)
    let ownC := ((aActR : Signal dom Bool) &&& ((aOwnR : Signal dom (BitVec 2)) === (2#2 : BitVec 2) : Signal dom Bool) : Signal dom Bool)
    let rdyC := (((ownC &&& (aStdR : Signal dom Bool) : Signal dom Bool) &&& (~~~(aEndR : Signal dom Bool) : Signal dom Bool) : Signal dom Bool) &&& shRdy : Signal dom Bool)
    let ovC := (ownC &&& shSp.outValid : Signal dom Bool)
    let dnC := (ownC &&& shSp.done : Signal dom Bool)
    let cA := Sparkle.IP.PQC.SpPort.spClient startA dsA lenA validA byteA lastA rdyA ovA shByte dnA
    let cB := Sparkle.IP.PQC.SpPort.spClient startB dsB lenB validB byteB lastB rdyB ovB shByte dnB
    let cC := Sparkle.IP.PQC.SpPort.spClient startC dsC lenC validC byteC lastC rdyC ovC shByte dnC
    let canGrant := (((~~~(aActR : Signal dom Bool) : Signal dom Bool) ||| mutGrant : Signal dom Bool) &&& ((cA.req ||| cB.req : Signal dom Bool) ||| cC.req : Signal dom Bool) : Signal dom Bool)
    let selIdx := (Signal.mux cA.req (Signal.pure 0#2 : Signal dom (BitVec 2)) (Signal.mux cB.req (Signal.pure 1#2 : Signal dom (BitVec 2)) (Signal.pure 2#2 : Signal dom (BitVec 2)) : Signal dom (BitVec 2)) : Signal dom (BitVec 2))
    let selDs := (Signal.mux cA.req cA.ds (Signal.mux cB.req cB.ds cC.ds : Signal dom (BitVec 8)) : Signal dom (BitVec 8))
    let selLen := (Signal.mux cA.req cA.outLen (Signal.mux cB.req cB.outLen cC.outLen : Signal dom (BitVec 16)) : Signal dom (BitVec 16))
    aActR <~ (Signal.mux canGrant (Signal.pure true : Signal dom Bool) (Signal.mux shSp.done (Signal.pure false : Signal dom Bool) (aActR : Signal dom Bool) : Signal dom Bool) : Signal dom Bool)
    aOwnR <~ (Signal.mux canGrant selIdx (aOwnR : Signal dom (BitVec 2)) : Signal dom (BitVec 2))
    aStR <~ canGrant
    aStdR <~ (Signal.mux (aStR : Signal dom Bool) (Signal.pure true : Signal dom Bool) (Signal.mux shSp.done (Signal.pure false : Signal dom Bool) (aStdR : Signal dom Bool) : Signal dom Bool) : Signal dom Bool)
    aDsR <~ (Signal.mux canGrant selDs (aDsR : Signal dom (BitVec 8)) : Signal dom (BitVec 8))
    aLenR <~ (Signal.mux canGrant selLen (aLenR : Signal dom (BitVec 16)) : Signal dom (BitVec 16))
    let pushA := (ownA &&& cA.inValid : Signal dom Bool)
    let pushB := (ownB &&& cB.inValid : Signal dom Bool)
    let pushC := (ownC &&& cC.inValid : Signal dom Bool)
    let pushV := (((((pushA ||| pushB : Signal dom Bool) ||| pushC : Signal dom Bool) &&& (aStdR : Signal dom Bool) : Signal dom Bool) &&& (~~~(aEndR : Signal dom Bool) : Signal dom Bool) : Signal dom Bool) &&& shRdy : Signal dom Bool)
    aBufV <~ (Signal.mux pushV (Signal.pure true : Signal dom Bool) ((aBufV : Signal dom Bool) &&& (~~~shSp.inReady : Signal dom Bool) : Signal dom Bool) : Signal dom Bool)
    aBufB <~ (Signal.mux pushV (Signal.mux ownA cA.inByte (Signal.mux ownB cB.inByte cC.inByte : Signal dom (BitVec 8)) : Signal dom (BitVec 8)) (aBufB : Signal dom (BitVec 8)) : Signal dom (BitVec 8))
    aEndR <~ (Signal.mux canGrant (Signal.pure false : Signal dom Bool) (Signal.mux (pushV &&& (Signal.mux ownA cA.inLast (Signal.mux ownB cB.inLast cC.inLast : Signal dom Bool) : Signal dom Bool) : Signal dom Bool) (Signal.pure true : Signal dom Bool) (aEndR : Signal dom Bool) : Signal dom Bool) : Signal dom Bool)
    aBufL <~ (Signal.mux pushV (Signal.mux ownA cA.inLast (Signal.mux ownB cB.inLast cC.inLast : Signal dom Bool) : Signal dom Bool) (aBufL : Signal dom Bool) : Signal dom Bool)
    return ({ act := (aActR : Signal dom Bool), own := (aOwnR : Signal dom (BitVec 2)), stR := (aStR : Signal dom Bool)
            , std := (aStdR : Signal dom Bool), aDs := (aDsR : Signal dom (BitVec 8)), aLen := (aLenR : Signal dom (BitVec 16))
            , bufV := (aBufV : Signal dom Bool), bufB := (aBufB : Signal dom (BitVec 8)), bufL := (aBufL : Signal dom Bool)
            , endR := (aEndR : Signal dom Bool), sp := shSp, cA := cA, cB := cB, cC := cC
            , canGrant := canGrant, selIdx := selIdx
            , out := ({ inReadyA := cA.inReady, outValidA := cA.outValid, outByteA := cA.outByte, doneA := cA.done, inReadyB := cB.inReady, outValidB := cB.outValid, outByteB := cB.outByte, doneB := cB.done, inReadyC := cC.inReady, outValidC := cC.outValid, outByteC := cC.outByte, doneC := cC.done, busy := (aActR : Signal dom Bool) } : HarnessOut dom) } : HInt dom)

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 400000 in
theorem spHarness_eq {dom : DomainConfig}
    (startA : Signal dom Bool) (dsA : Signal dom (BitVec 8)) (lenA : Signal dom (BitVec 16))
    (validA : Signal dom Bool) (byteA : Signal dom (BitVec 8)) (lastA : Signal dom Bool)
    (startB : Signal dom Bool) (dsB : Signal dom (BitVec 8)) (lenB : Signal dom (BitVec 16))
    (validB : Signal dom Bool) (byteB : Signal dom (BitVec 8)) (lastB : Signal dom Bool)
    (startC : Signal dom Bool) (dsC : Signal dom (BitVec 8)) (lenC : Signal dom (BitVec 16))
    (validC : Signal dom Bool) (byteC : Signal dom (BitVec 8)) (lastC : Signal dom Bool)
    (mutGrant : Signal dom Bool) (mutFlip : Signal dom Bool) :
    spHarness startA dsA lenA validA byteA lastA startB dsB lenB validB byteB lastB startC dsC lenC validC byteC lastC mutGrant mutFlip
      = (spHarnessInt startA dsA lenA validA byteA lastA startB dsB lenB validB byteB lastB startC dsC lenC validC byteC lastC mutGrant mutFlip).out := rfl

/-- The harness inputs, in port order. -/
structure HIn (dom : DomainConfig) where
  startA : Signal dom Bool
  dsA : Signal dom (BitVec 8)
  lenA : Signal dom (BitVec 16)
  validA : Signal dom Bool
  byteA : Signal dom (BitVec 8)
  lastA : Signal dom Bool
  startB : Signal dom Bool
  dsB : Signal dom (BitVec 8)
  lenB : Signal dom (BitVec 16)
  validB : Signal dom Bool
  byteB : Signal dom (BitVec 8)
  lastB : Signal dom Bool
  startC : Signal dom Bool
  dsC : Signal dom (BitVec 8)
  lenC : Signal dom (BitVec 16)
  validC : Signal dom Bool
  byteC : Signal dom (BitVec 8)
  lastC : Signal dom Bool
  mutGrant : Signal dom Bool
  mutFlip : Signal dom Bool

variable {dom : DomainConfig}

/-- The harness's internal signals at inputs `x`. -/
def hInt (x : HIn dom) : HInt dom := spHarnessInt x.startA x.dsA x.lenA x.validA x.byteA x.lastA x.startB x.dsB x.lenB x.validB x.byteB x.lastB x.startC x.dsC x.lenC x.validC x.byteC x.lastC x.mutGrant x.mutFlip

/-- The harness's output record at inputs `x`. -/
def hOut (x : HIn dom) : HarnessOut dom := spHarness x.startA x.dsA x.lenA x.validA x.byteA x.lastA x.startB x.dsB x.lenB x.validB x.byteB x.lastB x.startC x.dsC x.lenC x.validC x.byteC x.lastC x.mutGrant x.mutFlip

theorem hOut_eq (x : HIn dom) : hOut x = (hInt x).out := spHarness_eq x.startA x.dsA x.lenA x.validA x.byteA x.lastA x.startB x.dsB x.lenB x.validB x.byteB x.lastB x.startC x.dsC x.lenC x.validC x.byteC x.lastC x.mutGrant x.mutFlip

/-- Register state of the harness (the arbiter): aActR aOwnR aStR aStdR aDsR aLenR aBufV aBufB aBufL aEndR. -/
abbrev HS : List Type := [Bool, BitVec 2, Bool, Bool, BitVec 8, BitVec 16, Bool, BitVec 8, Bool, Bool]

def hInits : HList HS := (false, 0#2, false, false, 0#8, 0#16, false, 0#8, false, false, ())

/-- Next state of the arbiter registers (transcription of scripts/pqc/sp_port_xform.py `arb_tail` for 3 clients;
    checked against the generated text by `rfl` in `hshape`). Arguments: the state; `canGrant`; the sponge's `done` and
    `inReady`; the clients' `req` (A, B), latched `ds`, `outLen`, and their `inValid`, `inByte`, `inLast`. -/
def hNext (s : HList HS) (cg dn rdy rA rB : Bool) (dA dB dC : BitVec 8) (lA lB lC : BitVec 16) (vA vB vC : Bool)
    (bA bB bC : BitVec 8) (zA zB zC : Bool) : HList HS :=
  let act := s.1; let own := s.2.1; let stR := s.2.2.1; let std := s.2.2.2.1; let ds := s.2.2.2.2.1
  let len := s.2.2.2.2.2.1; let bufV := s.2.2.2.2.2.2.1; let bufB := s.2.2.2.2.2.2.2.1; let bufL := s.2.2.2.2.2.2.2.2.1
  let endR := s.2.2.2.2.2.2.2.2.2.1
  let ownA := act && (own == 0#2); let ownB := act && (own == 1#2); let ownC := act && (own == 2#2)
  let shRdy := !bufV || rdy
  let pushV := (((((ownA && vA) || (ownB && vB)) || (ownC && vC)) && std) && !endR) && shRdy
  let byt := if ownA then bA else if ownB then bB else bC
  let lst := if ownA then zA else if ownB then zB else zC
  (if cg then true else if dn then false else act,
   if cg then (if rA then 0#2 else if rB then 1#2 else 2#2) else own,
   cg,
   if stR then true else if dn then false else std,
   if cg then (if rA then dA else if rB then dB else dC) else ds,
   if cg then (if rA then lA else if rB then lB else lC) else len,
   if pushV then true else (bufV && !rdy),
   if pushV then byt else bufB,
   if pushV then lst else bufL,
   if cg then false else if (pushV && lst) then true else endR, ())

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 400000 in
theorem hshape : ∃ (i2 : HListWireable HS) (i3 : Inhabited (HList HS))
    (B : HIn dom → RegList dom (HList HS) (Circuit.SigList dom HS) HS → Circuit (Circuit.SigList dom HS) (HInt dom)),
    (∀ x, hInt x = @runCircuitH dom HS (HInt dom) _ i2 i3 hInits (B x)) ∧
    (∀ x live, (nextOf hInits (B x) live).val 0 = hInits) ∧
    (∀ x live t, let V := viewOf hInits (B x) live
      V.act.val t = (live.val t).1 ∧ V.own.val t = (live.val t).2.1 ∧ V.stR.val t = (live.val t).2.2.1 ∧
      V.std.val t = (live.val t).2.2.2.1 ∧ V.aDs.val t = (live.val t).2.2.2.2.1 ∧ V.aLen.val t = (live.val t).2.2.2.2.2.1 ∧
      V.bufV.val t = (live.val t).2.2.2.2.2.2.1 ∧ V.bufB.val t = (live.val t).2.2.2.2.2.2.2.1 ∧
      V.bufL.val t = (live.val t).2.2.2.2.2.2.2.2.1 ∧ V.endR.val t = (live.val t).2.2.2.2.2.2.2.2.2.1) ∧
    (∀ x live, let V := viewOf hInits (B x) live
      V.sp = spongeHWNarrow V.stR V.aDs V.aLen V.bufV V.bufB V.bufL (Signal.pure true)) ∧
    (∀ x live t, let V := viewOf hInits (B x) live
      V.canGrant.val t = ((!V.act.val t || x.mutGrant.val t) && ((V.cA.req.val t || V.cB.req.val t) || V.cC.req.val t)) ∧
      V.selIdx.val t = (if V.cA.req.val t then 0#2 else if V.cB.req.val t then 1#2 else 2#2)) ∧
    (∀ x live, let V := viewOf hInits (B x) live
      ∃ (g h j : Signal dom Bool) (i : Signal dom (BitVec 8)),
        V.cA = spClient x.startA x.dsA x.lenA x.validA x.byteA x.lastA g h i j ∧
        (∀ t, g.val t = ((((V.act.val t && (V.own.val t == 0#2)) && V.std.val t) && !V.endR.val t) && (!V.bufV.val t || V.sp.inReady.val t))) ∧
        (∀ t, h.val t = ((V.act.val t && (V.own.val t == 0#2)) && V.sp.outValid.val t)) ∧
        (∀ t, i.val t = (if x.mutFlip.val t then V.sp.outByte.val t ^^^ 1#8 else V.sp.outByte.val t)) ∧
        (∀ t, j.val t = ((V.act.val t && (V.own.val t == 0#2)) && V.sp.done.val t))) ∧
    (∀ x live, let V := viewOf hInits (B x) live
      ∃ (g h j : Signal dom Bool) (i : Signal dom (BitVec 8)),
        V.cB = spClient x.startB x.dsB x.lenB x.validB x.byteB x.lastB g h i j ∧
        (∀ t, g.val t = ((((V.act.val t && (V.own.val t == 1#2)) && V.std.val t) && !V.endR.val t) && (!V.bufV.val t || V.sp.inReady.val t))) ∧
        (∀ t, h.val t = ((V.act.val t && (V.own.val t == 1#2)) && V.sp.outValid.val t)) ∧
        (∀ t, i.val t = (if x.mutFlip.val t then V.sp.outByte.val t ^^^ 1#8 else V.sp.outByte.val t)) ∧
        (∀ t, j.val t = ((V.act.val t && (V.own.val t == 1#2)) && V.sp.done.val t))) ∧
    (∀ x live, let V := viewOf hInits (B x) live
      ∃ (g h j : Signal dom Bool) (i : Signal dom (BitVec 8)),
        V.cC = spClient x.startC x.dsC x.lenC x.validC x.byteC x.lastC g h i j ∧
        (∀ t, g.val t = ((((V.act.val t && (V.own.val t == 2#2)) && V.std.val t) && !V.endR.val t) && (!V.bufV.val t || V.sp.inReady.val t))) ∧
        (∀ t, h.val t = ((V.act.val t && (V.own.val t == 2#2)) && V.sp.outValid.val t)) ∧
        (∀ t, i.val t = (if x.mutFlip.val t then V.sp.outByte.val t ^^^ 1#8 else V.sp.outByte.val t)) ∧
        (∀ t, j.val t = ((V.act.val t && (V.own.val t == 2#2)) && V.sp.done.val t))) ∧
    (∀ x live t, let V := viewOf hInits (B x) live
      (nextOf hInits (B x) live).val (t + 1) =
        hNext (live.val t) (V.canGrant.val t) (V.sp.done.val t) (V.sp.inReady.val t) (V.cA.req.val t) (V.cB.req.val t)
          (V.cA.ds.val t) (V.cB.ds.val t) (V.cC.ds.val t) (V.cA.outLen.val t) (V.cB.outLen.val t) (V.cC.outLen.val t)
          (V.cA.inValid.val t) (V.cB.inValid.val t) (V.cC.inValid.val t) (V.cA.inByte.val t) (V.cB.inByte.val t)
          (V.cC.inByte.val t) (V.cA.inLast.val t) (V.cB.inLast.val t) (V.cC.inLast.val t)) ∧
    (∀ x live, (viewOf hInits (B x) live).out = { inReadyA := (viewOf hInits (B x) live).cA.inReady, outValidA := (viewOf hInits (B x) live).cA.outValid, outByteA := (viewOf hInits (B x) live).cA.outByte, doneA := (viewOf hInits (B x) live).cA.done, inReadyB := (viewOf hInits (B x) live).cB.inReady, outValidB := (viewOf hInits (B x) live).cB.outValid, outByteB := (viewOf hInits (B x) live).cB.outByte, doneB := (viewOf hInits (B x) live).cB.done, inReadyC := (viewOf hInits (B x) live).cC.inReady, outValidC := (viewOf hInits (B x) live).cC.outValid, outByteC := (viewOf hInits (B x) live).cC.outByte, doneC := (viewOf hInits (B x) live).cC.done, busy := (viewOf hInits (B x) live).act }) := by
  refine ⟨?i2, ?i3, ?B, fun x => ?main, ?f0, ?f1, ?f2, ?f3, ?f4, ?f5, ?f6, ?f7, ?f8⟩
  case main =>
    unfold hInt spHarnessInt
    exact rfl
  case f0 => intro x live; rfl
  case f1 => intro x live t; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  case f2 => intro x live; rfl
  case f3 => intro x live t; exact ⟨rfl, rfl⟩
  case f4 => intro x live; exact ⟨_, _, _, _, rfl, fun t => rfl, fun t => rfl, fun t => rfl, fun t => rfl⟩
  case f5 => intro x live; exact ⟨_, _, _, _, rfl, fun t => rfl, fun t => rfl, fun t => rfl, fun t => rfl⟩
  case f6 => intro x live; exact ⟨_, _, _, _, rfl, fun t => rfl, fun t => rfl, fun t => rfl, fun t => rfl⟩
  case f7 => intro x live t; rfl
  case f8 => intro x live; rfl

/-- The arbiter registers of a harness view at cycle `t`, as one state tuple. -/
def hStateOf (h : HInt dom) (t : Nat) : HList HS :=
  (h.act.val t, h.own.val t, h.stR.val t, h.std.val t, h.aDs.val t, h.aLen.val t, h.bufV.val t, h.bufB.val t,
   h.bufL.val t, h.endR.val t, ())

/-- What the generated harness text gives (all proved in `hfacts` below, no hypothesis). -/
structure HFacts (x : HIn dom) (h : HInt dom) : Prop where
  init : hStateOf h 0 = hInits
  step : ∀ t, hStateOf h (t + 1) =
    hNext (hStateOf h t) (h.canGrant.val t) (h.sp.done.val t) (h.sp.inReady.val t) (h.cA.req.val t) (h.cB.req.val t)
      (h.cA.ds.val t) (h.cB.ds.val t) (h.cC.ds.val t) (h.cA.outLen.val t) (h.cB.outLen.val t) (h.cC.outLen.val t)
      (h.cA.inValid.val t) (h.cB.inValid.val t) (h.cC.inValid.val t) (h.cA.inByte.val t) (h.cB.inByte.val t)
      (h.cC.inByte.val t) (h.cA.inLast.val t) (h.cB.inLast.val t) (h.cC.inLast.val t)
  cg : ∀ t, h.canGrant.val t = ((!h.act.val t || x.mutGrant.val t) && ((h.cA.req.val t || h.cB.req.val t) || h.cC.req.val t))
  sel : ∀ t, h.selIdx.val t = (if h.cA.req.val t then 0#2 else if h.cB.req.val t then 1#2 else 2#2)
  sp : h.sp = spongeHWNarrow h.stR h.aDs h.aLen h.bufV h.bufB h.bufL (Signal.pure true)
  cA : ∃ (g hh j : Signal dom Bool) (i : Signal dom (BitVec 8)),
        h.cA = spClient x.startA x.dsA x.lenA x.validA x.byteA x.lastA g hh i j ∧
        (∀ t, g.val t = ((((h.act.val t && (h.own.val t == 0#2)) && h.std.val t) && !h.endR.val t) && (!h.bufV.val t || h.sp.inReady.val t))) ∧
        (∀ t, hh.val t = ((h.act.val t && (h.own.val t == 0#2)) && h.sp.outValid.val t)) ∧
        (∀ t, i.val t = (if x.mutFlip.val t then h.sp.outByte.val t ^^^ 1#8 else h.sp.outByte.val t)) ∧
        (∀ t, j.val t = ((h.act.val t && (h.own.val t == 0#2)) && h.sp.done.val t))
  cB : ∃ (g hh j : Signal dom Bool) (i : Signal dom (BitVec 8)),
        h.cB = spClient x.startB x.dsB x.lenB x.validB x.byteB x.lastB g hh i j ∧
        (∀ t, g.val t = ((((h.act.val t && (h.own.val t == 1#2)) && h.std.val t) && !h.endR.val t) && (!h.bufV.val t || h.sp.inReady.val t))) ∧
        (∀ t, hh.val t = ((h.act.val t && (h.own.val t == 1#2)) && h.sp.outValid.val t)) ∧
        (∀ t, i.val t = (if x.mutFlip.val t then h.sp.outByte.val t ^^^ 1#8 else h.sp.outByte.val t)) ∧
        (∀ t, j.val t = ((h.act.val t && (h.own.val t == 1#2)) && h.sp.done.val t))
  cC : ∃ (g hh j : Signal dom Bool) (i : Signal dom (BitVec 8)),
        h.cC = spClient x.startC x.dsC x.lenC x.validC x.byteC x.lastC g hh i j ∧
        (∀ t, g.val t = ((((h.act.val t && (h.own.val t == 2#2)) && h.std.val t) && !h.endR.val t) && (!h.bufV.val t || h.sp.inReady.val t))) ∧
        (∀ t, hh.val t = ((h.act.val t && (h.own.val t == 2#2)) && h.sp.outValid.val t)) ∧
        (∀ t, i.val t = (if x.mutFlip.val t then h.sp.outByte.val t ^^^ 1#8 else h.sp.outByte.val t)) ∧
        (∀ t, j.val t = ((h.act.val t && (h.own.val t == 2#2)) && h.sp.done.val t))
  out : h.out = { inReadyA := h.cA.inReady, outValidA := h.cA.outValid, outByteA := h.cA.outByte, doneA := h.cA.done, inReadyB := h.cB.inReady, outValidB := h.cB.outValid, outByteB := h.cB.outByte, doneB := h.cB.done, inReadyC := h.cC.inReady, outValidC := h.cC.outValid, outByteC := h.cC.outByte, doneC := h.cC.done, busy := h.act }

set_option maxHeartbeats 4000000 in
/-- The facts hold for the generated harness. The step equation needs the harness loop's fixpoint equation, which needs
    the loop body to be strictly causal: proved from `sp_agree` (the sponge) and `cl_agree` (the clients). -/
theorem hfacts (x : HIn dom) : HFacts x (hInt x) := by
  obtain ⟨i2, i3, B, hEq, h0, hR, hW, hG, hCA, hCB, hCC, hS, hO⟩ := (hshape (dom := dom))
  simp only at hR hW hG hCA hCB hCC hS
  rw [hEq x, run_eq]
  -- the register fields of a view are the state
  have hst : ∀ live t, hStateOf (viewOf hInits (B x) live) t = live.val t := by
    intro live t
    obtain ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10⟩ := hR x live t
    simp only [hStateOf, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10]
  -- the sponge of two views agrees where the states agree
  have hsp : ∀ s1 s2 k, (∀ i, i ≤ k → s1.val i = s2.val i) →
      (viewOf hInits (B x) s1).sp.inReady.val k = (viewOf hInits (B x) s2).sp.inReady.val k ∧
      (viewOf hInits (B x) s1).sp.done.val k = (viewOf hInits (B x) s2).sp.done.val k := by
    intro s1 s2 k hs
    rw [hW x s1, hW x s2]
    apply sp_agree
    · intro i hi
      obtain ⟨_, _, a3, _, a5, a6, a7, a8, a9, _⟩ := hR x s1 i
      obtain ⟨_, _, b3, _, b5, b6, b7, b8, b9, _⟩ := hR x s2 i
      rw [a3, b3, a5, b5, a6, b6, a7, b7, a9, b9, hs i (by omega)]
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    · rfl
  have hown : ∀ s1 s2 k, s1.val k = s2.val k →
      (viewOf hInits (B x) s1).act.val k = (viewOf hInits (B x) s2).act.val k ∧
      (viewOf hInits (B x) s1).own.val k = (viewOf hInits (B x) s2).own.val k := by
    intro s1 s2 k hs
    obtain ⟨a1, a2, _⟩ := hR x s1 k
    obtain ⟨b1, b2, _⟩ := hR x s2 k
    rw [a1, a2, b1, b2, hs]
    exact ⟨rfl, rfl⟩
  -- the clients of two views agree where the states agree
  have hcl : ∀ s1 s2 u, (∀ i, i ≤ u → s1.val i = s2.val i) →
      ((viewOf hInits (B x) s1).cA.req.val u = (viewOf hInits (B x) s2).cA.req.val u ∧
       (viewOf hInits (B x) s1).cA.ds.val u = (viewOf hInits (B x) s2).cA.ds.val u ∧
       (viewOf hInits (B x) s1).cA.outLen.val u = (viewOf hInits (B x) s2).cA.outLen.val u) ∧
      ((viewOf hInits (B x) s1).cB.req.val u = (viewOf hInits (B x) s2).cB.req.val u ∧
       (viewOf hInits (B x) s1).cB.ds.val u = (viewOf hInits (B x) s2).cB.ds.val u ∧
       (viewOf hInits (B x) s1).cB.outLen.val u = (viewOf hInits (B x) s2).cB.outLen.val u) ∧
      ((viewOf hInits (B x) s1).cC.req.val u = (viewOf hInits (B x) s2).cC.req.val u ∧
       (viewOf hInits (B x) s1).cC.ds.val u = (viewOf hInits (B x) s2).cC.ds.val u ∧
       (viewOf hInits (B x) s1).cC.outLen.val u = (viewOf hInits (B x) s2).cC.outLen.val u) := by
    intro s1 s2 u hs
    refine ⟨?_, ?_, ?_⟩
    · obtain ⟨g1, h1, j1, i1, e1, -, -, -, d1⟩ := hCA x s1
      obtain ⟨g2, h2, j2, i2', e2, -, -, -, d2⟩ := hCA x s2
      rw [e1, e2]
      apply cl_agree
      intro k hk
      obtain ⟨ea, eo⟩ := hown s1 s2 k (hs k (by omega))
      rw [d1, d2, ea, eo, (hsp s1 s2 k (fun i hi => hs i (by omega))).2]
    · obtain ⟨g1, h1, j1, i1, e1, -, -, -, d1⟩ := hCB x s1
      obtain ⟨g2, h2, j2, i2', e2, -, -, -, d2⟩ := hCB x s2
      rw [e1, e2]
      apply cl_agree
      intro k hk
      obtain ⟨ea, eo⟩ := hown s1 s2 k (hs k (by omega))
      rw [d1, d2, ea, eo, (hsp s1 s2 k (fun i hi => hs i (by omega))).2]
    · obtain ⟨g1, h1, j1, i1, e1, -, -, -, d1⟩ := hCC x s1
      obtain ⟨g2, h2, j2, i2', e2, -, -, -, d2⟩ := hCC x s2
      rw [e1, e2]
      apply cl_agree
      intro k hk
      obtain ⟨ea, eo⟩ := hown s1 s2 k (hs k (by omega))
      rw [d1, d2, ea, eo, (hsp s1 s2 k (fun i hi => hs i (by omega))).2]
  -- the pass-through client ports do not depend on the state
  have hpass : ∀ s1 s2,
      (viewOf hInits (B x) s1).cA.inValid = (viewOf hInits (B x) s2).cA.inValid ∧
      (viewOf hInits (B x) s1).cA.inByte = (viewOf hInits (B x) s2).cA.inByte ∧
      (viewOf hInits (B x) s1).cA.inLast = (viewOf hInits (B x) s2).cA.inLast ∧
      (viewOf hInits (B x) s1).cB.inValid = (viewOf hInits (B x) s2).cB.inValid ∧
      (viewOf hInits (B x) s1).cB.inByte = (viewOf hInits (B x) s2).cB.inByte ∧
      (viewOf hInits (B x) s1).cB.inLast = (viewOf hInits (B x) s2).cB.inLast ∧
      (viewOf hInits (B x) s1).cC.inValid = (viewOf hInits (B x) s2).cC.inValid ∧
      (viewOf hInits (B x) s1).cC.inByte = (viewOf hInits (B x) s2).cC.inByte ∧
      (viewOf hInits (B x) s1).cC.inLast = (viewOf hInits (B x) s2).cC.inLast := by
    intro s1 s2
    obtain ⟨_, _, _, _, a1, -⟩ := hCA x s1
    obtain ⟨_, _, _, _, a2, -⟩ := hCA x s2
    obtain ⟨_, _, _, _, b1, -⟩ := hCB x s1
    obtain ⟨_, _, _, _, b2, -⟩ := hCB x s2
    obtain ⟨_, _, _, _, c1, -⟩ := hCC x s1
    obtain ⟨_, _, _, _, c2, -⟩ := hCC x s2
    rw [a1, a2, b1, b2, c1, c2]
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  -- strict causality of the harness loop body
  have hcaus : ∀ s1 s2 t, (∀ i, i < t → s1.val i = s2.val i) →
      (nextOf hInits (B x) s1).val t = (nextOf hInits (B x) s2).val t := by
    intro s1 s2 t hs
    cases t with
    | zero => rw [h0, h0]
    | succ u =>
      have hs' : ∀ i, i ≤ u → s1.val i = s2.val i := fun i hi => hs i (by omega)
      obtain ⟨⟨ra, da, la⟩, ⟨rb, db, lb⟩, ⟨rc, dc, lc⟩⟩ := hcl s1 s2 u hs'
      obtain ⟨er, ed⟩ := hsp s1 s2 u hs'
      obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9⟩ := hpass s1 s2
      obtain ⟨ea, _⟩ := hown s1 s2 u (hs' u (Nat.le_refl u))
      rw [hS x s1 u, hS x s2 u, (hG x s1 u).1, (hG x s2 u).1, ea, ra, rb, rc, da, db, dc, la, lb, lc, er, ed,
        p1, p2, p3, p4, p5, p6, p7, p8, p9, hs' u (Nat.le_refl u)]
  have hfix := loop_val_fix (nextOf hInits (B x)) hcaus
  refine ⟨?_, ?_, fun t => (hG x _ t).1, fun t => (hG x _ t).2, hW x _, hCA x _, hCB x _, hCC x _, hO x _⟩
  · rw [hst, hfix, h0]
  · intro t
    rw [hst, hst, hfix, hS]

end Harness

end Sparkle.IP.PQC.Proof.SpArbiterBridge
