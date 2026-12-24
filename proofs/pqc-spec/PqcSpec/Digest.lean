import PqcSpec.Circuit
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
  PqcSpec.Digest — the shape of the index formula of `Spec.digest` against the circuit's `idxOfD`.

  CONDITIONAL: this lemma takes as a hypothesis that the 216-bit register `dR` holds the first 27 bytes of
  the digest `d` (big-endian).  That the circuit's `dR` does hold them is a statement about Keccak and the
  sponge hardware, which is NOT proved here.
-/

namespace PqcSpec

open leanSphincs.Spec

theorem toNat_append (a b : Bytes) : toNat (a ++ b) = toNat a * 256 ^ b.length + toNat b := by
  have h : ∀ (b : Bytes) (n : ℕ),
      b.foldl (fun n byte ↦ 256 * n + byte.toNat) n = n * 256 ^ b.length + toNat b := by
    intro b
    induction b using List.reverseRecOn with
    | nil => intro n; simp [toNat]
    | append_singleton l x ih =>
      intro n
      simp only [List.foldl_append, List.foldl_cons, List.foldl_nil, List.length_append,
        List.length_singleton, toNat] at *
      rw [ih n, ih 0]
      simp [Nat.pow_succ]; ring
  unfold toNat
  rw [List.foldl_append, h]
  simp [toNat]

theorem toNat_lt (a : Bytes) : toNat a < 256 ^ a.length := by
  induction a using List.reverseRecOn with
  | nil => simp [toNat]
  | append_singleton l x ih =>
    rw [toNat_append]
    have hx : toNat [x] = x.toNat := by simp [toNat]
    have := x.toNat_lt
    simp only [List.length_append, List.length_singleton, hx, List.length_singleton, Nat.pow_one]
    rw [Nat.pow_succ]
    nlinarith

theorem idxOfD_toNat (D : BitVec 216) :
    (idxOfD D).toNat = D.toNat / 2 ^ 8 % 2 ^ 25 * 2 ^ 5 + D.toNat % 2 ^ 5 := by
  unfold idxOfD
  rw [BitVec.toNat_append, BitVec.extractLsb'_toNat, BitVec.extractLsb'_toNat,
    ← Nat.shiftLeft_add_eq_or_of_lt (by simp only [Nat.shiftRight_zero]; exact Nat.mod_lt _ (by norm_num))]
  simp only [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow, Nat.pow_zero, Nat.div_one]

/-- `Spec.digest`'s index of a digest `d` (`toNat (d[22..26]) % 2^25 * 2^5 + d[26] % 2^5`) is `idxOfD` of the
216-bit big-endian number formed by the first 27 bytes of `d`. -/
theorem idxOfD_spec (d : Bytes) (D : BitVec 216) (hlen : 27 ≤ d.length)
    (hD : D.toNat = toNat (d.take 27)) :
    (idxOfD D).toNat
      = toNat ((d.drop 22).take 4) % 2 ^ 25 * 2 ^ 5 + (d.getD 26 0).toNat % 2 ^ 5 := by
  have e27 : d.take 27 = d.take 22 ++ (d.drop 22).take 4 ++ [d.getD 26 0] := by
    rw [show (27 : ℕ) = 26 + 1 from rfl, List.take_add_one, show (26 : ℕ) = 22 + 4 from rfl, List.take_add]
    have : d[22 + 4]?.toList = [d.getD (22 + 4) 0] := by
      rw [List.getElem?_eq_getElem (by omega)]; simp [List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (show 22 + 4 < d.length by omega)]
    rw [this]
  have hq : toNat ((d.drop 22).take 4) < 2 ^ 32 := by
    have := toNat_lt ((d.drop 22).take 4)
    have hl : ((d.drop 22).take 4).length = 4 := by simp; omega
    rw [hl] at this; simpa using this
  have hb : (d.getD 26 0).toNat < 256 := UInt8.toNat_lt _
  have hD' : D.toNat = (toNat (d.take 22) * 2 ^ 32 + toNat ((d.drop 22).take 4)) * 2 ^ 8
      + (d.getD 26 0).toNat := by
    rw [hD, e27, toNat_append, toNat_append]
    have hl : ((d.drop 22).take 4).length = 4 := by simp; omega
    simp [hl, toNat]
  rw [idxOfD_toNat, hD']
  omega

end PqcSpec
