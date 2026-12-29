/-
  IP.PQC.Proof.SpArbiterBridge — the bridge from the GENERATED 3-client arbiter harness
  (Tests/PQC/SpArbiterHarness.lean, `spHarness`, scripts/pqc/gen_sp_harness.py with the arbiter text of
  scripts/pqc/sp_port_xform.py `arb_head`/`arb_tail`) to the register equations `Arb.Spec` and the priority-select
  hypothesis of IP/PQC/Proof/SpArbiter.lean (notes/pqc/shared-sponge.md, section 13).

  WHAT IS PROVED (kernel-checked, no `sorry`, no new axiom; see the `#print axioms` lines at the end):
  * `hArb_spec`: for all harness inputs with `mutGrant` low at every cycle, the `Arb dom 2` built from the harness's
    own registers, its sponge ports, its three client adapters, `selIdx` and `canGrant` (`hArb`) satisfies `Arb.Spec`.
  * `hArb_sel`, `hArb_none`: the `hsel` / `hnone` hypotheses of `Arb.transparency_N` for `n = 3`.
  * `harness_transparency`: `Arb.transparency_N` instantiated for the harness.
  * `hArb_ports`, `hArb_req`, `hArb_sponge`: the `Arb`'s client views are the harness's output ports (with `mutFlip`
    low), the request registers are the clients' `spClient` registers, and `S` is `spongeHWNarrow` fed by the arbiter.
  How: `circuit do` is `Signal.loop` of a register next-state function (`nextOf`/`viewOf`, definitional); every
  next-state equation is checked against the generated text by `rfl` (`kshape`, `spshape`, `clshape`, `hshape`); the
  harness loop's fixpoint equation needs its body to be strictly causal, which is proved from the causality of the
  narrow Keccak core's `done` (`kdone_agree`, through its control registers only), of the narrow sponge
  (`sp_agree`) and of the client adapter (`cl_agree`).

  WHAT STAYS A HYPOTHESIS: `hS : (hArb x busy F).S.OK` — the abstract sponge contract (Keccak/SHAKE correctness,
  the handshake discipline of the narrow sponge, the ghost `busy` and the result function `F`); the per-request
  premises of `transparency` (grant at `g`, empty buffer at `g`, first `done` at `d`, well-formed input).
  NOT PROVED here: anything about the 7-client signer top (its bridge: IP/PQC/Proof/SpArbiterTop.lean) or its units;
  Keccak correctness; liveness; the signature.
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

/-! ## 6. The `Arb` of the harness and its `Spec` -/

open Sparkle.IP.PQC.Proof.SpArbiter

/-- Client index `i` (`0#2` = A, `1#2` = B, `2#2` = C); index 3 has no client. -/
def pick {α : Type} (i : BitVec 2) (a b c d : α) : α :=
  if i = 0#2 then a else if i = 1#2 then b else if i = 2#2 then c else d

theorem pick_val {α : Type} (i : BitVec 2) (a b c d : Signal dom α) (t : Nat) :
    (pick i a b c d).val t = pick i (a.val t) (b.val t) (c.val t) (d.val t) := by
  unfold pick; split <;> (try split) <;> (try split) <;> rfl

theorem pick0 {α : Type} (a b c d : α) : pick 0#2 a b c d = a := by simp [pick]
theorem pick1 {α : Type} (a b c d : α) : pick 1#2 a b c d = b := by simp [pick]
theorem pick2 {α : Type} (a b c d : α) : pick 2#2 a b c d = c := by simp [pick]

theorem bv2_cases (o : BitVec 2) : o = 0#2 ∨ o = 1#2 ∨ o = 2#2 ∨ o = 3#2 := by
  revert o; decide

/-- The arbiter of the harness at inputs `x`, as an `Arb dom 2`: its ten registers, the sponge ports (`S`), the three
    clients (index 0, 1, 2 = A, B, C; index 3 never requests), `sel = selIdx`, `cg = canGrant`. `busy` and `F` are the
    ghost parts of the abstract sponge contract `Svc` (not signals of the circuit). -/
def hArb (x : HIn dom) (busy : Nat → Bool) (F : BitVec 8 → BitVec 16 → List (BitVec 8 × Bool) → List (BitVec 8)) :
    Arb dom 2 :=
  let h := hInt x
  { S := { start := h.stR, ds := h.aDs, len := h.aLen, inV := h.bufV, inB := h.bufB, inL := h.bufL,
           inReady := h.sp.inReady, outValid := h.sp.outValid, outByte := h.sp.outByte, done := h.sp.done,
           busy := busy, F := F }
    act := h.act, own := h.own, stR := h.stR, std := h.std, aDs := h.aDs, aLen := h.aLen,
    bufV := h.bufV, bufB := h.bufB, bufL := h.bufL, endR := h.endR
    req := fun i => pick i h.cA.req h.cB.req h.cC.req (Signal.pure false)
    cDs := fun i => pick i h.cA.ds h.cB.ds h.cC.ds (Signal.pure 0#8)
    cLen := fun i => pick i h.cA.outLen h.cB.outLen h.cC.outLen (Signal.pure 0#16)
    cInValid := fun i => pick i h.cA.inValid h.cB.inValid h.cC.inValid (Signal.pure false)
    cInByte := fun i => pick i h.cA.inByte h.cB.inByte h.cC.inByte (Signal.pure 0#8)
    cInLast := fun i => pick i h.cA.inLast h.cB.inLast h.cC.inLast (Signal.pure false)
    sel := h.selIdx
    cg := h.canGrant }

/-- The sponge driven by the arbiter IS the generated narrow sponge fed by the arbiter's registers. -/
theorem hArb_sponge (x : HIn dom) busy F :
    (hArb x busy F).S.inReady = (spongeHWNarrow (hInt x).stR (hInt x).aDs (hInt x).aLen (hInt x).bufV (hInt x).bufB (hInt x).bufL (Signal.pure true)).inReady ∧
    (hArb x busy F).S.outValid = (spongeHWNarrow (hInt x).stR (hInt x).aDs (hInt x).aLen (hInt x).bufV (hInt x).bufB (hInt x).bufL (Signal.pure true)).outValid ∧
    (hArb x busy F).S.outByte = (spongeHWNarrow (hInt x).stR (hInt x).aDs (hInt x).aLen (hInt x).bufV (hInt x).bufB (hInt x).bufL (Signal.pure true)).outByte ∧
    (hArb x busy F).S.done = (spongeHWNarrow (hInt x).stR (hInt x).aDs (hInt x).aLen (hInt x).bufV (hInt x).bufB (hInt x).bufL (Signal.pure true)).done := by
  have e := (hfacts x).sp
  simp only [hArb]
  rw [e]
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- Value-level form of `Arb.pushV` for the 3-client index. -/
theorem push_eq (o : BitVec 2) (act std e bv r va vb vc : Bool) :
    ((((act && pick o va vb vc false) && std) && !e) && (!bv || r)) =
      (((((((act && (o == 0#2)) && va) || ((act && (o == 1#2)) && vb)) || ((act && (o == 2#2)) && vc)) && std) && !e) && (!bv || r)) := by
  revert o act std e bv r va vb vc; decide

theorem sel_eq {α : Type} (o : BitVec 2) (act p : Bool) (a b c d z : α)
    (hp : p = true → act = true ∧ o ≠ 3#2) :
    (if p = true then pick o a b c d else z) =
      (if p = true then (if (act && (o == 0#2)) = true then a else if (act && (o == 1#2)) = true then b else c) else z) := by
  by_cases h : p = true
  · obtain ⟨ha, ho⟩ := hp h
    rw [if_pos h, if_pos h, ha]
    rcases bv2_cases o with rfl | rfl | rfl | rfl <;> simp [pick] at ho ⊢
  · rw [if_neg h, if_neg h]

/-- THE BRIDGE: the generated 3-client harness, in its normal configuration (`mutGrant` low at every cycle), satisfies
    the register equations `Arb.Spec` of the arbiter proof. Proved from the definitions (no hypothesis on the circuit). -/
theorem hArb_spec (x : HIn dom) (busy : Nat → Bool) (F : BitVec 8 → BitVec 16 → List (BitVec 8 × Bool) → List (BitVec 8))
    (hmg : ∀ t, x.mutGrant.val t = false) : (hArb x busy F).Spec := by
  have hf := hfacts x
  have hpush : ∀ t, (hArb x busy F).pushV t =
      ((((((((hInt x).act.val t && ((hInt x).own.val t == 0#2)) && (hInt x).cA.inValid.val t) ||
        (((hInt x).act.val t && ((hInt x).own.val t == 1#2)) && (hInt x).cB.inValid.val t)) ||
        (((hInt x).act.val t && ((hInt x).own.val t == 2#2)) && (hInt x).cC.inValid.val t)) && (hInt x).std.val t) &&
        !(hInt x).endR.val t) && (!(hInt x).bufV.val t || (hInt x).sp.inReady.val t)) := by
    intro t
    simp only [Arb.pushV, Arb.shRdy, hArb, pick_val]
    exact push_eq _ _ _ _ _ _ _ _ _
  have hpush' : ∀ t, (hArb x busy F).pushV t = true → (hInt x).act.val t = true ∧ (hInt x).own.val t ≠ 3#2 := by
    intro t hp
    simp only [Arb.pushV, Arb.shRdy, hArb, pick_val, Bool.and_eq_true] at hp
    obtain ⟨⟨⟨⟨ha, hv⟩, _⟩, _⟩, _⟩ := hp
    refine ⟨ha, fun ho => ?_⟩
    rw [ho] at hv
    simp [pick] at hv
  refine
    { wStart := fun t => rfl, wDs := fun t => rfl, wLen := fun t => rfl, wInV := fun t => rfl, wInB := fun t => rfl,
      wInL := fun t => rfl, cgDef := ?_, act0 := ?_, stR0 := ?_, std0 := ?_, bufV0 := ?_, actS := ?_, ownS := ?_,
      stRS := ?_, stdS := ?_, dsS := ?_, lenS := ?_, bufVS := ?_, bufBS := ?_, bufLS := ?_, endS := ?_ }
  · intro t
    show (hInt x).canGrant.val t = true ↔ ((hInt x).act.val t = false ∧ ∃ i, (pick i (hInt x).cA.req (hInt x).cB.req (hInt x).cC.req (Signal.pure false)).val t = true)
    simp only [hf.cg t, hmg t, pick_val]
    generalize (hInt x).act.val t = a
    generalize (hInt x).cA.req.val t = ra
    generalize (hInt x).cB.req.val t = rb
    generalize (hInt x).cC.req.val t = rc
    constructor
    · intro hc
      cases a <;> cases ra <;> cases rb <;> cases rc <;> simp at hc ⊢ <;>
        first | exact ⟨0#2, by decide⟩ | exact ⟨1#2, by decide⟩ | exact ⟨2#2, by decide⟩
    · rintro ⟨ha, i, hi⟩
      rcases bv2_cases i with rfl | rfl | rfl | rfl <;> simp [pick, Signal.pure] at hi <;> simp [ha, hi]
  · exact congrArg (fun s : HList HS => s.1) hf.init
  · exact congrArg (fun s : HList HS => s.2.2.1) hf.init
  · exact congrArg (fun s : HList HS => s.2.2.2.1) hf.init
  · exact congrArg (fun s : HList HS => s.2.2.2.2.2.2.1) hf.init
  · intro t; exact congrArg (fun s : HList HS => s.1) (hf.step t)
  · intro t
    have e := congrArg (fun s : HList HS => s.2.1) (hf.step t)
    dsimp only [hStateOf] at e
    show (hInt x).own.val (t + 1) = (if (hInt x).canGrant.val t = true then (hInt x).selIdx.val t else (hInt x).own.val t)
    rw [hf.sel t]; exact e
  · intro t; exact congrArg (fun s : HList HS => s.2.2.1) (hf.step t)
  · intro t; exact congrArg (fun s : HList HS => s.2.2.2.1) (hf.step t)
  · intro t
    have e := congrArg (fun s : HList HS => s.2.2.2.2.1) (hf.step t)
    dsimp only [hStateOf] at e
    show (hInt x).aDs.val (t + 1) = (if (hInt x).canGrant.val t = true then (pick ((hInt x).selIdx.val t) (hInt x).cA.ds (hInt x).cB.ds (hInt x).cC.ds (Signal.pure 0#8)).val t else (hInt x).aDs.val t)
    rw [e, hf.sel t, pick_val]
    dsimp only [hNext]
    cases (hInt x).cA.req.val t <;> cases (hInt x).cB.req.val t <;> simp [pick]
  · intro t
    have e := congrArg (fun s : HList HS => s.2.2.2.2.2.1) (hf.step t)
    dsimp only [hStateOf] at e
    show (hInt x).aLen.val (t + 1) = (if (hInt x).canGrant.val t = true then (pick ((hInt x).selIdx.val t) (hInt x).cA.outLen (hInt x).cB.outLen (hInt x).cC.outLen (Signal.pure 0#16)).val t else (hInt x).aLen.val t)
    rw [e, hf.sel t, pick_val]
    dsimp only [hNext]
    cases (hInt x).cA.req.val t <;> cases (hInt x).cB.req.val t <;> simp [pick]
  · intro t
    have e := congrArg (fun s : HList HS => s.2.2.2.2.2.2.1) (hf.step t)
    dsimp only [hStateOf] at e
    show (hInt x).bufV.val (t + 1) = (if (hArb x busy F).pushV t = true then true else ((hInt x).bufV.val t && !(hInt x).sp.inReady.val t))
    rw [hpush t, e]
    rfl
  · intro t
    have e := congrArg (fun s : HList HS => s.2.2.2.2.2.2.2.1) (hf.step t)
    dsimp only [hStateOf] at e
    show (hInt x).bufB.val (t + 1) = (if (hArb x busy F).pushV t = true then (pick ((hInt x).own.val t) (hInt x).cA.inByte (hInt x).cB.inByte (hInt x).cC.inByte (Signal.pure 0#8)).val t else (hInt x).bufB.val t)
    rw [pick_val, sel_eq _ ((hInt x).act.val t) _ _ _ _ _ _ (hpush' t), hpush t, e]
    rfl
  · intro t
    have e := congrArg (fun s : HList HS => s.2.2.2.2.2.2.2.2.1) (hf.step t)
    dsimp only [hStateOf] at e
    show (hInt x).bufL.val (t + 1) = (if (hArb x busy F).pushV t = true then (pick ((hInt x).own.val t) (hInt x).cA.inLast (hInt x).cB.inLast (hInt x).cC.inLast (Signal.pure false)).val t else (hInt x).bufL.val t)
    rw [pick_val, sel_eq _ ((hInt x).act.val t) _ _ _ _ _ _ (hpush' t), hpush t, e]
    rfl
  · intro t
    have e := congrArg (fun s : HList HS => s.2.2.2.2.2.2.2.2.2.1) (hf.step t)
    dsimp only [hStateOf] at e
    show (hInt x).endR.val (t + 1) = (if (hInt x).canGrant.val t = true then false else if ((hArb x busy F).pushV t && (pick ((hInt x).own.val t) (hInt x).cA.inLast (hInt x).cB.inLast (hInt x).cC.inLast (Signal.pure false)).val t) = true then true else (hInt x).endR.val t)
    have hl : ((hArb x busy F).pushV t && (pick ((hInt x).own.val t) (hInt x).cA.inLast (hInt x).cB.inLast (hInt x).cC.inLast (Signal.pure false)).val t) =
        ((hArb x busy F).pushV t && (if ((hInt x).act.val t && ((hInt x).own.val t == 0#2)) = true then (hInt x).cA.inLast.val t
          else if ((hInt x).act.val t && ((hInt x).own.val t == 1#2)) = true then (hInt x).cB.inLast.val t else (hInt x).cC.inLast.val t)) := by
      have := sel_eq ((hInt x).own.val t) ((hInt x).act.val t) ((hArb x busy F).pushV t) ((hInt x).cA.inLast.val t)
        ((hInt x).cB.inLast.val t) ((hInt x).cC.inLast.val t) false false (hpush' t)
      rw [pick_val]
      cases hp : (hArb x busy F).pushV t
      · rfl
      · rw [hp] at this; simpa using this
    rw [hl, hpush t, e]
    rfl


/-- The `hsel` hypothesis of `Arb.transparency_N` for `n = 3`: the generated select is the priority chain. -/
theorem hArb_sel (x : HIn dom) busy F (t : Nat) :
    (hArb x busy F).sel.val t =
      BitVec.ofNat 2 (Arb.prioAux (fun j => ((hArb x busy F).req (BitVec.ofNat 2 j)).val t) 0 (3 - 1)) := by
  show (hInt x).selIdx.val t = _
  rw [(hfacts x).sel t]
  simp only [Arb.prioAux, hArb, pick_val]
  cases (hInt x).cA.req.val t <;> cases (hInt x).cB.req.val t <;> rfl

/-- No client index `≥ 3` ever requests (the `hnone` hypothesis of `Arb.transparency_N`). -/
theorem hArb_none (x : HIn dom) busy F (t : Nat) (j : BitVec 2) (hj : 3 ≤ j.toNat) :
    ((hArb x busy F).req j).val t = false := by
  rcases bv2_cases j with rfl | rfl | rfl | rfl
  · simp at hj
  · simp at hj
  · simp at hj
  · rfl

/-- COROLLARY: `Arb.transparency_N` applied to the generated 3-client harness (normal configuration: `mutGrant` low).
    Hypotheses that REMAIN: `hS`, the abstract contract `Svc.OK` of the narrow sponge as driven by the arbiter
    (`busy`, `F` are its ghost state and result function; nothing about Keccak is proved here), and the per-request
    premises of `transparency` (a grant at `g`, an empty buffer at `g`, the first `done` at `d`, a well-formed input).
    Conclusion: the granted client is the lowest-numbered requesting one and receives `F ds len ins` of its own
    request; the shared sponge accepted exactly its bytes; the buffer is empty after `d`. -/
theorem harness_transparency (x : HIn dom) (busy : Nat → Bool)
    (F : BitVec 8 → BitVec 16 → List (BitVec 8 × Bool) → List (BitVec 8))
    (hmg : ∀ t, x.mutGrant.val t = false) (hS : (hArb x busy F).S.OK)
    (g d : Nat) (hg : (hArb x busy F).cg.val g = true) (hclean : (hArb x busy F).bufV.val g = false)
    (hge : g + 1 ≤ d) (hd : (hArb x busy F).S.done.val d = true)
    (hfirst : ∀ t, g + 1 ≤ t → t < d → (hArb x busy F).S.done.val t = false)
    (hwf : Svc.WF ((hArb x busy F).cIns ((hArb x busy F).sel.val g) (g + 1) (d - g))) :
    let A := hArb x busy F
    (A.req (A.sel.val g)).val g = true ∧
    (∀ j : BitVec 2, j.toNat < (A.sel.val g).toNat → (A.req j).val g = false) ∧
    A.cOuts (A.sel.val g) (g + 1) (d - g)
        = A.S.F ((A.cDs (A.sel.val g)).val g) ((A.cLen (A.sel.val g)).val g) (A.cIns (A.sel.val g) (g + 1) (d - g)) ∧
    A.S.ins (g + 1) (d - g) = A.cIns (A.sel.val g) (g + 1) (d - g) ∧
    A.bufV.val (d + 1) = false :=
  Arb.transparency_N (hArb_spec x busy F hmg) hS 3 (by decide) (by decide)
    (fun t j hj => hArb_none x busy F t j hj) (fun t => hArb_sel x busy F t) g d hg hclean hge hd hfirst hwf

/-- The `Arb` describes the harness's own ports (normal configuration: `mutFlip` low): client A/B/C (index 0/1/2)
    sees `inReady = rdy`, `outValid = ov`, `done = dn`, `outByte` = the sponge's byte; `busy` is the grant register;
    the clients' byte inputs are the harness inputs. So the `cOuts`/`cIns` of `harness_transparency` are what the
    harness's ports carry. -/
theorem hArb_ports (x : HIn dom) busy F (hmf : ∀ t, x.mutFlip.val t = false) (t : Nat) :
    let A := hArb x busy F
    let o := hOut x
    o.inReadyA.val t = A.rdy 0#2 t ∧ o.outValidA.val t = A.ov 0#2 t ∧ o.doneA.val t = A.dn 0#2 t ∧
      o.outByteA.val t = A.S.outByte.val t ∧
    o.inReadyB.val t = A.rdy 1#2 t ∧ o.outValidB.val t = A.ov 1#2 t ∧ o.doneB.val t = A.dn 1#2 t ∧
      o.outByteB.val t = A.S.outByte.val t ∧
    o.inReadyC.val t = A.rdy 2#2 t ∧ o.outValidC.val t = A.ov 2#2 t ∧ o.doneC.val t = A.dn 2#2 t ∧
      o.outByteC.val t = A.S.outByte.val t ∧
    o.busy.val t = A.act.val t ∧
    (A.cInValid 0#2) = x.validA ∧ (A.cInByte 0#2) = x.byteA ∧ (A.cInLast 0#2) = x.lastA ∧
    (A.cInValid 1#2) = x.validB ∧ (A.cInByte 1#2) = x.byteB ∧ (A.cInLast 1#2) = x.lastB ∧
    (A.cInValid 2#2) = x.validC ∧ (A.cInByte 2#2) = x.byteC ∧ (A.cInLast 2#2) = x.lastC := by
  have hf := hfacts x
  obtain ⟨ga, ha, ja, ia, ea, gA, hA, iA, jA⟩ := hf.cA
  obtain ⟨gb, hb, jb, ib, eb, gB, hB, iB, jB⟩ := hf.cB
  obtain ⟨gc, hc, jc, ic, ec, gC, hC, iC, jC⟩ := hf.cC
  simp only [hOut_eq, hf.out, hArb, Arb.rdy, Arb.ov, Arb.dn, Arb.own_, Arb.shRdy, pick]
  rw [ea, eb, ec]
  simp only [spClient_ports, gA, hA, iA, jA, gB, hB, iB, jB, gC, hC, iC, jC, hmf t]
  and_intros <;> first | trivial | rfl

/-- The request register of `spClient`: low at reset, set by `start`, cleared by `rDone`. -/
theorem cl_req (a : Signal dom Bool) (b : Signal dom (BitVec 8)) (c : Signal dom (BitVec 16)) (d : Signal dom Bool)
    (e : Signal dom (BitVec 8)) (f g h : Signal dom Bool) (i : Signal dom (BitVec 8)) (j : Signal dom Bool) :
    (spClient a b c d e f g h i j).req.val 0 = false ∧
    ∀ t, (spClient a b c d e f g h i j).req.val (t + 1) =
      (if a.val t then true else if j.val t then false else (spClient a b c d e f g h i j).req.val t) := by
  obtain ⟨w2, w3, B, hEq, h0, hS, hV⟩ := (clshape (dom := dom))
  rw [hEq, run_eq]
  have hc : ∀ s1 s2 t, (∀ k, k < t → s1.val k = s2.val k) →
      (nextOf clInits (B a b c d e f g h i j) s1).val t = (nextOf clInits (B a b c d e f g h i j) s2).val t := by
    intro s1 s2 t hs
    cases t with
    | zero => rw [h0, h0]
    | succ u => rw [hS, hS, hs u (by omega)]
  have hfix := loop_val_fix _ hc
  refine ⟨?_, fun t => ?_⟩
  · rw [(hV _ _ _ _ _ _ _ _ _ _ _ 0).1, hfix, h0]; rfl
  · rw [(hV _ _ _ _ _ _ _ _ _ _ _ (t + 1)).1, (hV _ _ _ _ _ _ _ _ _ _ _ t).1, hfix, hS]; rfl

/-- The clients' request registers: `req` is set by the client's `start` pulse and cleared by its `done`
    (`dn`), and `ds`/`len` are latched at `start` (the client adapter `spClient`, definitional through `clshape`). -/
theorem hArb_req (x : HIn dom) busy F (t : Nat) :
    let A := hArb x busy F
    (A.req 0#2).val 0 = false ∧ (A.req 1#2).val 0 = false ∧ (A.req 2#2).val 0 = false ∧
    (A.req 0#2).val (t + 1) = (if x.startA.val t then true else if A.dn 0#2 t then false else (A.req 0#2).val t) ∧
    (A.req 1#2).val (t + 1) = (if x.startB.val t then true else if A.dn 1#2 t then false else (A.req 1#2).val t) ∧
    (A.req 2#2).val (t + 1) = (if x.startC.val t then true else if A.dn 2#2 t then false else (A.req 2#2).val t) := by
  have hf := hfacts x
  obtain ⟨ga, ha, ja, ia, ea, -, -, -, jA⟩ := hf.cA
  obtain ⟨gb, hb, jb, ib, eb, -, -, -, jB⟩ := hf.cB
  obtain ⟨gc, hc, jc, ic, ec, -, -, -, jC⟩ := hf.cC
  simp only [hArb, Arb.dn, Arb.own_, pick0, pick1, pick2]
  rw [ea, eb, ec, (cl_req _ _ _ _ _ _ _ _ _ _).1, (cl_req _ _ _ _ _ _ _ _ _ _).1, (cl_req _ _ _ _ _ _ _ _ _ _).1,
    (cl_req _ _ _ _ _ _ _ _ _ _).2, (cl_req _ _ _ _ _ _ _ _ _ _).2, (cl_req _ _ _ _ _ _ _ _ _ _).2, jA, jB, jC]
  and_intros <;> rfl

end Harness

end Sparkle.IP.PQC.Proof.SpArbiterBridge

#print axioms Sparkle.IP.PQC.Proof.SpArbiterBridge.hArb_spec
#print axioms Sparkle.IP.PQC.Proof.SpArbiterBridge.harness_transparency
#print axioms Sparkle.IP.PQC.Proof.SpArbiterBridge.hArb_sel
#print axioms Sparkle.IP.PQC.Proof.SpArbiterBridge.hArb_none
#print axioms Sparkle.IP.PQC.Proof.SpArbiterBridge.hArb_ports
#print axioms Sparkle.IP.PQC.Proof.SpArbiterBridge.hArb_req
#print axioms Sparkle.IP.PQC.Proof.SpArbiterBridge.hArb_sponge
#print axioms Sparkle.IP.PQC.Proof.SpArbiterBridge.hfacts
#print axioms Sparkle.IP.PQC.Proof.SpArbiterBridge.hshape
#print axioms Sparkle.IP.PQC.Proof.SpArbiterBridge.sp_agree
#print axioms Sparkle.IP.PQC.Proof.SpArbiterBridge.kdone_agree
#print axioms Sparkle.IP.PQC.Proof.SpArbiterBridge.cl_agree
#print axioms Sparkle.IP.PQC.Proof.SpArbiterBridge.cl_req
#print axioms Sparkle.IP.PQC.Proof.SpArbiterBridge.spHarness_eq
#print axioms Sparkle.IP.PQC.Proof.SpArbiterBridge.loop_proj_agree
