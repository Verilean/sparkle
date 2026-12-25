import Scheme.Spec

/-!
  PqcSpec.Position — the 30-bit position decomposition of `IP.PQC.DigestHW` against the official
  `leanSphincs.Spec.position` (pinned upstream), for every 30-bit index and layers 0, 1, 2.

  The hardware decomposition is the bit slicing written in `IP/PQC/DigestHW.lean` (outputs `tree0 leaf0
  tree1 leaf1 leaf2`); the functions below restate those slices as functions of the 30-bit index, and
  `PqcSpec.Circuit` proves that the circuit's output signals are exactly these functions of the
  circuit's own `idxNow`.
-/

namespace PqcSpec

open leanSphincs.Spec

/-- DigestHW `tree0`: `idxNow[29:5]` (`extractLsb' 5 25`). -/
def hwTree0 (i : BitVec 30) : BitVec 25 := i.extractLsb' 5 25
/-- DigestHW `leaf0`: `idxNow[4:0]` (`extractLsb' 0 5`). -/
def hwLeaf0 (i : BitVec 30) : BitVec 5 := i.extractLsb' 0 5
/-- DigestHW `tree1`: `idxNow[29:10]` (`extractLsb' 10 20`). -/
def hwTree1 (i : BitVec 30) : BitVec 20 := i.extractLsb' 10 20
/-- DigestHW `leaf1`: `idxNow[9:5]` (`extractLsb' 5 5`). -/
def hwLeaf1 (i : BitVec 30) : BitVec 5 := i.extractLsb' 5 5
/-- DigestHW `leaf2`: `idxNow[29:10]` (`extractLsb' 10 20`); this is also the value compared with `2^b`. -/
def hwLeaf2 (i : BitVec 30) : BitVec 20 := i.extractLsb' 10 20

theorem layers_val : LAYERS = [5, 5, 20] := rfl

theorem position_layer0 (i : BitVec 30) :
    position i.toNat 0 = ((hwTree0 i).toNat, (hwLeaf0 i).toNat) := by
  have h : i.toNat < 2 ^ 30 := i.isLt
  have h25 : i.toNat / 2 ^ 5 < 2 ^ 25 := by omega
  simp only [position, layers_val, hwTree0, hwLeaf0, BitVec.extractLsb'_toNat,
    Nat.shiftRight_eq_div_pow, List.take, List.sum_nil, List.getD_cons_zero, Nat.pow_zero, Nat.div_one]
  rw [Nat.mod_eq_of_lt h25]

theorem position_layer1 (i : BitVec 30) :
    position i.toNat 1 = ((hwTree1 i).toNat, (hwLeaf1 i).toNat) := by
  have h : i.toNat < 2 ^ 30 := i.isLt
  have h20 : i.toNat / 2 ^ 10 < 2 ^ 20 := by omega
  simp only [position, layers_val, hwTree1, hwLeaf1, BitVec.extractLsb'_toNat,
    Nat.shiftRight_eq_div_pow, List.take, List.sum_cons, List.sum_nil, List.getD_cons_succ,
    List.getD_cons_zero]
  norm_num [Nat.div_div_eq_div_mul]
  omega

/-- The top layer: the tree is the derived value `0` (DigestHW has no port for it) and the leaf is
`leaf2`. -/
theorem position_layer2 (i : BitVec 30) :
    position i.toNat 2 = (0, (hwLeaf2 i).toNat) := by
  have h : i.toNat < 2 ^ 30 := i.isLt
  have h20 : i.toNat / 2 ^ 10 < 2 ^ 20 := by omega
  simp only [position, layers_val, hwLeaf2, BitVec.extractLsb'_toNat,
    Nat.shiftRight_eq_div_pow, List.take, List.sum_cons, List.sum_nil, List.getD_cons_succ,
    List.getD_cons_zero]
  norm_num [Nat.div_div_eq_div_mul]
  omega

end PqcSpec
