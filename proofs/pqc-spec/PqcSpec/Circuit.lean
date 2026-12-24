import PqcSpec.Position
import IP.PQC.DigestHW

namespace PqcSpec

open Sparkle.Core.Signal Sparkle.IP.PQC.DigestHW leanSphincs.Spec

/-- The register state of `digestHW`, in declaration order (`stR launchR opRunR kindR idxR phR endR prfR pR
rootR mR rR dR bR cntR capR foundR failR doneR`); this is the type `circuit do` gives its `Signal.loop`. -/
abbrev State := Sparkle.Core.HList
  [BitVec 3, Bool, Bool, Bool, BitVec 7, BitVec 3, Bool, BitVec 256, BitVec 160, BitVec 160, BitVec 320,
   BitVec 160, BitVec 216, BitVec 5, BitVec 33, BitVec 33, Bool, Bool, Bool]

/-- The `foundR` register (slot 16). -/
def foundOf (s : State) : Bool := s.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
/-- The `dR` register (slot 12): the 27 digest bytes shifted in, byte 26 in bits 7..0. -/
def dOf (s : State) : BitVec 216 := s.2.2.2.2.2.2.2.2.2.2.2.2.1

/-- `idxNow` of `DigestHW.lean`: `dR[32:8] ++ dR[4:0]` (25 + 5 bits). -/
def idxOfD (d : BitVec 216) : BitVec 30 := d.extractLsb' 8 25 ++ d.extractLsb' 0 5

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- The output ports of `digestHW` are, at every cycle, found-gated slices of `idxNow` taken from the
register state `L` of the circuit. -/
theorem digestHW_ports {dom : Sparkle.Core.Domain.DomainConfig}
    (start loadEn : Signal dom Bool) (loadData : Signal dom (BitVec 8)) (bIn : Signal dom (BitVec 5))
    (cap : Signal dom (BitVec 33)) :
    ∃ L : Signal dom State, ∀ t,
      (digestHW start loadEn loadData bIn cap).found.val t = foundOf (L.val t) ∧
      (digestHW start loadEn loadData bIn cap).index.val t
        = (if foundOf (L.val t) then idxOfD (dOf (L.val t)) else 0#30) ∧
      (digestHW start loadEn loadData bIn cap).tree0.val t
        = (if foundOf (L.val t) then hwTree0 (idxOfD (dOf (L.val t))) else 0#25) ∧
      (digestHW start loadEn loadData bIn cap).leaf0.val t
        = (if foundOf (L.val t) then hwLeaf0 (idxOfD (dOf (L.val t))) else 0#5) ∧
      (digestHW start loadEn loadData bIn cap).tree1.val t
        = (if foundOf (L.val t) then hwTree1 (idxOfD (dOf (L.val t))) else 0#20) ∧
      (digestHW start loadEn loadData bIn cap).leaf1.val t
        = (if foundOf (L.val t) then hwLeaf1 (idxOfD (dOf (L.val t))) else 0#5) ∧
      (digestHW start loadEn loadData bIn cap).leaf2.val t
        = (if foundOf (L.val t) then hwLeaf2 (idxOfD (dOf (L.val t))) else 0#20) := by
  unfold digestHW
  simp only
  generalize (Signal.loop (dom := dom) (α := State) _) = L
  refine ⟨L, fun t => ?_⟩
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Positions at index 0 are all `(0, 0)`: what the zeroed ports read as. -/
theorem position_zero (layer : Nat) : position 0 layer = (0, 0) := by
  simp [position]

/-- The statement about the real circuit.  For ALL input signals (no input-hold, no start-latch, no reset
assumption: `L` is the circuit's own register trace, which at cycle 0 is the reset state) and EVERY cycle `t`,
with `o` the output record of `digestHW` and `idx` the 30-bit index the unit derives from its register `dR`:

* `found = foundR`;
* if `found` is true: `o.index = idx`, and `o.tree0/leaf0`, `o.tree1/leaf1`, `o.leaf2` are the official
  `Spec.position o.index layer` for layers 0, 1, 2 (layer 2: tree = 0, derived, no port);
* if `found` is false: every one of these ports is 0 (and `Spec.position 0 layer = (0, 0)`);
* in both cases the ports equal `Spec.position (o.index) layer`. -/
theorem digestHW_position {dom : Sparkle.Core.Domain.DomainConfig}
    (start loadEn : Signal dom Bool) (loadData : Signal dom (BitVec 8)) (bIn : Signal dom (BitVec 5))
    (cap : Signal dom (BitVec 33)) :
    ∃ L : Signal dom State, ∀ t,
      let o := digestHW start loadEn loadData bIn cap
      o.found.val t = foundOf (L.val t) ∧
      (o.found.val t = true →
        o.index.val t = idxOfD (dOf (L.val t)) ∧
        position (o.index.val t).toNat 0 = ((o.tree0.val t).toNat, (o.leaf0.val t).toNat) ∧
        position (o.index.val t).toNat 1 = ((o.tree1.val t).toNat, (o.leaf1.val t).toNat) ∧
        position (o.index.val t).toNat 2 = (0, (o.leaf2.val t).toNat)) ∧
      (o.found.val t = false →
        o.index.val t = 0#30 ∧ o.tree0.val t = 0#25 ∧ o.leaf0.val t = 0#5 ∧
        o.tree1.val t = 0#20 ∧ o.leaf1.val t = 0#5 ∧ o.leaf2.val t = 0#20) ∧
      (position (o.index.val t).toNat 0 = ((o.tree0.val t).toNat, (o.leaf0.val t).toNat) ∧
       position (o.index.val t).toNat 1 = ((o.tree1.val t).toNat, (o.leaf1.val t).toNat) ∧
       position (o.index.val t).toNat 2 = (0, (o.leaf2.val t).toNat)) := by
  obtain ⟨L, hL⟩ := digestHW_ports start loadEn loadData bIn cap
  refine ⟨L, fun t => ?_⟩
  obtain ⟨hf, hi, h0, h1, h2, h3, h4⟩ := hL t
  simp only
  cases hb : foundOf (L.val t) with
  | false =>
    simp only [hb, Bool.false_eq_true, ↓reduceIte] at hi h0 h1 h2 h3 h4
    have e0 : position (0#30).toNat 0 = (0, 0) := position_zero 0
    have e1 : position (0#30).toNat 1 = (0, 0) := position_zero 1
    have e2 : position (0#30).toNat 2 = (0, 0) := position_zero 2
    refine ⟨hf.trans hb, fun h => by simp [hf.trans hb] at h, fun _ => ⟨hi, h0, h1, h2, h3, h4⟩, ?_, ?_, ?_⟩
    · rw [hi, h0, h1]; exact e0
    · rw [hi, h2, h3]; exact e1
    · rw [hi, h4]; exact e2
  | true =>
    simp only [hb, ↓reduceIte] at hi h0 h1 h2 h3 h4
    refine ⟨hf.trans hb, fun _ => ⟨hi, ?_, ?_, ?_⟩, fun h => by simp [hf.trans hb] at h, ?_, ?_, ?_⟩
    · rw [hi, h0, h1, position_layer0]
    · rw [hi, h2, h3, position_layer1]
    · rw [hi, h4, position_layer2]
    · rw [hi, h0, h1, position_layer0]
    · rw [hi, h2, h3, position_layer1]
    · rw [hi, h4, position_layer2]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- Reset state: at cycle 0 the circuit's `foundR` is its initial value `false`, so every port above reads 0
(by `digestHW_position`).  This is the clock semantics of `Signal.register`/`Signal.loop`, not an assumption. -/
theorem digestHW_found_at_reset {dom : Sparkle.Core.Domain.DomainConfig}
    (start loadEn : Signal dom Bool) (loadData : Signal dom (BitVec 8)) (bIn : Signal dom (BitVec 5))
    (cap : Signal dom (BitVec 33)) :
    (digestHW start loadEn loadData bIn cap).found.val 0 = false := by
  unfold digestHW
  simp only
  show foundOf ((Signal.loop (dom := dom) (α := State) _).val 0) = false
  rw [show ∀ (f : Signal dom State → Signal dom State),
    (Signal.loop f).val 0 = Signal.loopGo f 0 from fun f => rfl]
  rw [Signal.loopGo_eq]
  rfl

end PqcSpec
