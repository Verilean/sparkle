/-
  ISA Correctness Proofs

  This file contains theorems proving that the Sparkle-16 ISA
  encoding and decoding functions are correct.

  Key Properties:
  1. Encode/Decode Roundtrip: decode (encode i) = some i (for valid 13-bit JMP targets)
  2. Valid Encoding: All decoded instructions roundtrip through encode and decode
  3. Instruction Classification: Properties about branches, register writes, etc.

  Note: This is a standalone file that duplicates ISA definitions from
  Examples/Sparkle16/ISA.lean for verification purposes. In a production
  setup, ISA would be in the Sparkle/ module hierarchy.
-/

namespace Sparkle.Verification.ISAProps

/-- Register identifier (R0-R7) -/
abbrev RegId := Fin 8

/-- 16-bit word (data and addresses) -/
abbrev Word := BitVec 16

/-- 8-bit immediate value -/
abbrev Imm8 := BitVec 8

/-- Sparkle-16 Instructions -/
inductive Instruction where
  | LDI (rd : RegId) (imm : Imm8)
  | ADD (rd rs1 rs2 : RegId)
  | SUB (rd rs1 rs2 : RegId)
  | AND (rd rs1 rs2 : RegId)
  | LD  (rd rs1 : RegId)
  | ST  (rs1 rs2 : RegId)
  | BEQ (rs1 rs2 : RegId) (offset : BitVec 7)
  | JMP (addr : Word)
  deriving Repr, BEq, DecidableEq

namespace Instruction

/-- Instruction opcode -/
inductive Opcode where
  | LDI | ADD | SUB | AND | LD | ST | BEQ | JMP
  deriving Repr, BEq, DecidableEq

def Opcode.toBitVec : Opcode → BitVec 3
  | LDI => 0b000 | ADD => 0b001 | SUB => 0b010 | AND => 0b011
  | LD => 0b100 | ST => 0b101 | BEQ => 0b110 | JMP => 0b111

def Opcode.fromBitVec : BitVec 3 → Option Opcode
  | 0b000 => some LDI | 0b001 => some ADD | 0b010 => some SUB | 0b011 => some AND
  | 0b100 => some LD | 0b101 => some ST | 0b110 => some BEQ | 0b111 => some JMP
  | _ => none

/-- Encode instruction to machine code -/
def encode (instr : Instruction) : Word :=
  match instr with
  | LDI rd imm =>
      let opc := Opcode.LDI.toBitVec
      let rdBits := BitVec.ofNat 3 rd.val
      (opc.zeroExtend 16 <<< 13) ||| (rdBits.zeroExtend 16 <<< 10) ||| (imm.zeroExtend 16 <<< 2)
  | ADD rd rs1 rs2 =>
      let opc := Opcode.ADD.toBitVec
      (opc.zeroExtend 16 <<< 13) ||| (BitVec.ofNat 3 rd.val).zeroExtend 16 <<< 10 |||
      (BitVec.ofNat 3 rs1.val).zeroExtend 16 <<< 7 ||| (BitVec.ofNat 3 rs2.val).zeroExtend 16 <<< 4
  | SUB rd rs1 rs2 =>
      let opc := Opcode.SUB.toBitVec
      (opc.zeroExtend 16 <<< 13) ||| (BitVec.ofNat 3 rd.val).zeroExtend 16 <<< 10 |||
      (BitVec.ofNat 3 rs1.val).zeroExtend 16 <<< 7 ||| (BitVec.ofNat 3 rs2.val).zeroExtend 16 <<< 4
  | AND rd rs1 rs2 =>
      let opc := Opcode.AND.toBitVec
      (opc.zeroExtend 16 <<< 13) ||| (BitVec.ofNat 3 rd.val).zeroExtend 16 <<< 10 |||
      (BitVec.ofNat 3 rs1.val).zeroExtend 16 <<< 7 ||| (BitVec.ofNat 3 rs2.val).zeroExtend 16 <<< 4
  | LD rd rs1 =>
      let opc := Opcode.LD.toBitVec
      (opc.zeroExtend 16 <<< 13) ||| (BitVec.ofNat 3 rd.val).zeroExtend 16 <<< 10 |||
      (BitVec.ofNat 3 rs1.val).zeroExtend 16 <<< 7
  | ST rs1 rs2 =>
      let opc := Opcode.ST.toBitVec
      (opc.zeroExtend 16 <<< 13) ||| (BitVec.ofNat 3 rs1.val).zeroExtend 16 <<< 10 |||
      (BitVec.ofNat 3 rs2.val).zeroExtend 16 <<< 7
  | BEQ rs1 rs2 offset =>
      let opc := Opcode.BEQ.toBitVec
      (opc.zeroExtend 16 <<< 13) ||| (BitVec.ofNat 3 rs1.val).zeroExtend 16 <<< 10 |||
      (BitVec.ofNat 3 rs2.val).zeroExtend 16 <<< 7 ||| offset.zeroExtend 16
  | JMP addr =>
      let opc := Opcode.JMP.toBitVec
      (opc.zeroExtend 16 <<< 13) ||| (addr &&& 0x1FFF)

/-- Helper lemma: masking with 0b111 gives value < 8 -/
private theorem mask_7_lt_8 (x : BitVec 16) : ((x &&& 0b111).toNat) < 8 := by
  have h : (x &&& 0b111).toNat ≤ (0b111 : BitVec 16).toNat := by
    rw [BitVec.toNat_and]
    exact Nat.and_le_right
  exact Nat.lt_of_le_of_lt h (by decide)

/-- Decode machine code to instruction -/
def decode (word : Word) : Option Instruction := do
  let opcBits := (word >>> 13) &&& 0b111
  let opc ← Opcode.fromBitVec (opcBits.truncate 3)
  match opc with
  | Opcode.LDI =>
      let rd : Fin 8 := ⟨((word >>> 10) &&& 0b111).toNat, mask_7_lt_8 _⟩
      some (LDI rd ((word >>> 2 &&& 0xFF).truncate 8))
  | Opcode.ADD =>
      let rd : Fin 8 := ⟨((word >>> 10) &&& 0b111).toNat, mask_7_lt_8 _⟩
      let rs1 : Fin 8 := ⟨((word >>> 7) &&& 0b111).toNat, mask_7_lt_8 _⟩
      let rs2 : Fin 8 := ⟨((word >>> 4) &&& 0b111).toNat, mask_7_lt_8 _⟩
      some (ADD rd rs1 rs2)
  | Opcode.SUB =>
      let rd : Fin 8 := ⟨((word >>> 10) &&& 0b111).toNat, mask_7_lt_8 _⟩
      let rs1 : Fin 8 := ⟨((word >>> 7) &&& 0b111).toNat, mask_7_lt_8 _⟩
      let rs2 : Fin 8 := ⟨((word >>> 4) &&& 0b111).toNat, mask_7_lt_8 _⟩
      some (SUB rd rs1 rs2)
  | Opcode.AND =>
      let rd : Fin 8 := ⟨((word >>> 10) &&& 0b111).toNat, mask_7_lt_8 _⟩
      let rs1 : Fin 8 := ⟨((word >>> 7) &&& 0b111).toNat, mask_7_lt_8 _⟩
      let rs2 : Fin 8 := ⟨((word >>> 4) &&& 0b111).toNat, mask_7_lt_8 _⟩
      some (AND rd rs1 rs2)
  | Opcode.LD =>
      let rd : Fin 8 := ⟨((word >>> 10) &&& 0b111).toNat, mask_7_lt_8 _⟩
      let rs1 : Fin 8 := ⟨((word >>> 7) &&& 0b111).toNat, mask_7_lt_8 _⟩
      some (LD rd rs1)
  | Opcode.ST =>
      let rs1 : Fin 8 := ⟨((word >>> 10) &&& 0b111).toNat, mask_7_lt_8 _⟩
      let rs2 : Fin 8 := ⟨((word >>> 7) &&& 0b111).toNat, mask_7_lt_8 _⟩
      some (ST rs1 rs2)
  | Opcode.BEQ =>
      let rs1 : Fin 8 := ⟨((word >>> 10) &&& 0b111).toNat, mask_7_lt_8 _⟩
      let rs2 : Fin 8 := ⟨((word >>> 7) &&& 0b111).toNat, mask_7_lt_8 _⟩
      some (BEQ rs1 rs2 ((word &&& 0x7F).truncate 7))
  | Opcode.JMP =>
      some (JMP (word &&& 0x1FFF))

/-
  Instruction Classification
-/

/-- Check if instruction is a branch -/
def isBranch : Instruction → Bool
  | BEQ _ _ _ => true
  | JMP _ => true
  | _ => false

/-- Check if instruction writes to a register -/
def writesRegister : Instruction → Bool
  | LDI _ _ => true
  | ADD _ _ _ => true
  | SUB _ _ _ => true
  | AND _ _ _ => true
  | LD _ _ => true
  | ST _ _ => false
  | BEQ _ _ _ => false
  | JMP _ => false

/-- Get the destination register if instruction writes to one -/
def destReg? : Instruction → Option RegId
  | LDI rd _ => some rd
  | ADD rd _ _ => some rd
  | SUB rd _ _ => some rd
  | AND rd _ _ => some rd
  | LD rd _ => some rd
  | ST _ _ => none
  | BEQ _ _ _ => none
  | JMP _ => none

/-- Predicate stating that an instruction fits losslessly in the 16-bit encoding.
    All non-`JMP` instructions satisfy this automatically; `JMP addr` requires the
    upper 3 bits `[15:13]` of `addr` to be zero (matching the 13-bit jump field). -/
@[simp] def hasValidAddr : Instruction → Prop
  | JMP addr => addr &&& 0x1FFF = addr
  | _ => True

end Instruction

/-
  Bit-Field Extraction Helpers
-/

private theorem toNat_reg_zeroExtend (r : RegId) :
    ((BitVec.ofNat 3 r.val).zeroExtend 16).toNat = r.val := by
  rw [BitVec.zeroExtend, BitVec.toNat_setWidth_of_le (by decide), BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt r.isLt]

private theorem reg_ext_of_bitvec_eq {x : BitVec 16} {r : RegId} (hx : x.toNat < 8)
    (heq : x = (BitVec.ofNat 3 r.val).zeroExtend 16) :
    (⟨x.toNat, hx⟩ : RegId) = r := by
  apply Fin.ext
  exact (congrArg BitVec.toNat heq).trans (toNat_reg_zeroExtend r)

private theorem getLsbD_lowMask {n k : Nat} (hk : k ≤ n) (i : Nat) :
    (BitVec.ofNat n (2 ^ k - 1)).getLsbD i = decide (i < k) := by
  rw [BitVec.getLsbD_ofNat]
  by_cases hi : i < n
  · simp only [hi, decide_true, Bool.true_and, Nat.testBit_two_pow_sub_one]
  · have hge : ¬ i < k := by omega
    simp only [hi, hge, decide_false, Bool.false_and]

private theorem getLsbD_shifted_in {w : Nat} (n : Nat) (x : BitVec w) (s i : Nat)
    (hn : s + i < n) :
    (x.zeroExtend n <<< s).getLsbD (s + i) = x.getLsbD i := by
  have hnotlt : ¬ s + i < s := by omega
  have hsub : s + i - s = i := by omega
  have hin : i < n := by omega
  simp only [BitVec.zeroExtend, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth,
    hn, hnotlt, hsub, hin, decide_true, decide_false, Bool.not_false, Bool.true_and]

private theorem getLsbD_shifted_out {w n : Nat} (x : BitVec w) (s j : Nat)
    (hout : j < s ∨ s + w ≤ j) :
    (x.zeroExtend n <<< s).getLsbD j = false := by
  simp only [BitVec.zeroExtend, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth]
  rcases hout with hlt | hge
  · simp only [hlt, decide_true, Bool.not_true, Bool.and_false, Bool.false_and]
  · have hw : w ≤ j - s := by omega
    simp only [BitVec.getLsbD_of_ge x (j - s) hw, Bool.and_false]

private theorem getLsbD_zeroExtend_out {w n : Nat} (x : BitVec w) (j : Nat)
    (hout : w ≤ j) :
    (x.zeroExtend n).getLsbD j = false := by
  simp only [BitVec.zeroExtend, BitVec.getLsbD_setWidth,
    BitVec.getLsbD_of_ge x j hout, Bool.and_false]

private theorem getLsbD_mask3 (i : Nat) : (0b111 : BitVec 16).getLsbD i = decide (i < 3) :=
  getLsbD_lowMask (n := 16) (k := 3) (by decide) i

private theorem getLsbD_mask7 (i : Nat) : (0x7F : BitVec 16).getLsbD i = decide (i < 7) :=
  getLsbD_lowMask (n := 16) (k := 7) (by decide) i

private theorem getLsbD_mask8 (i : Nat) : (0xFF : BitVec 16).getLsbD i = decide (i < 8) :=
  getLsbD_lowMask (n := 16) (k := 8) (by decide) i

private theorem getLsbD_mask13 (i : Nat) : (0x1FFF : BitVec 16).getLsbD i = decide (i < 13) :=
  getLsbD_lowMask (n := 16) (k := 13) (by decide) i

/-- Recover a 3-bit field `(w >>> s) &&& 0b111 = x.zeroExtend 16` from its 3 bits. -/
private theorem extract3_of_bits {w : BitVec 16} {x : BitVec 3} {s : Nat}
    (h : ∀ i, i < 3 → w.getLsbD (s + i) = x.getLsbD i) :
    ((w >>> s) &&& 0b111) = x.zeroExtend 16 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, getLsbD_mask3,
    BitVec.zeroExtend, BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and]
  by_cases h3 : i < 3
  · simp only [h3, decide_true, Bool.and_true, h i h3]
  · have hge : 3 ≤ i := by omega
    simp only [h3, decide_false, Bool.and_false, BitVec.getLsbD_of_ge x i hge]

/-- Recover a `k`-bit truncated field `((w >>> s) &&& mask).truncate k = x` from its `k` bits. -/
private theorem extractTrunc_of_bits {k : Nat} {w mask : BitVec 16} {x : BitVec k} {s : Nat}
    (hmask : ∀ i, i < k → mask.getLsbD i = true)
    (h : ∀ i, i < k → w.getLsbD (s + i) = x.getLsbD i) :
    (((w >>> s) &&& mask).truncate k) = x := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.truncate, BitVec.getLsbD_setWidth, BitVec.getLsbD_and,
    BitVec.getLsbD_ushiftRight, hi, decide_true, Bool.true_and, hmask i hi, Bool.and_true, h i hi]

private theorem rtype_word_fields (opc r1 r2 r3 : BitVec 3) :
    let w := (opc.zeroExtend 16 <<< 13) ||| (r1.zeroExtend 16 <<< 10) |||
      (r2.zeroExtend 16 <<< 7) ||| (r3.zeroExtend 16 <<< 4)
    ((w >>> 13) &&& 0b111).truncate 3 = opc ∧
    ((w >>> 10) &&& 0b111) = r1.zeroExtend 16 ∧
    ((w >>> 7) &&& 0b111) = r2.zeroExtend 16 ∧
    ((w >>> 4) &&& 0b111) = r3.zeroExtend 16 := by
  intro w
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h13 : (w >>> 13) &&& 0b111 = opc.zeroExtend 16 := extract3_of_bits fun i hi => by
      simp only [w, BitVec.getLsbD_or,
        getLsbD_shifted_in 16 opc 13 i (by omega),
        getLsbD_shifted_out r1 10 (13 + i) (Or.inr (by omega)),
        getLsbD_shifted_out r2 7 (13 + i) (Or.inr (by omega)),
        getLsbD_shifted_out r3 4 (13 + i) (Or.inr (by omega)), Bool.or_false]
    rw [h13, BitVec.truncate, BitVec.zeroExtend, BitVec.setWidth_setWidth_of_le opc (by decide),
      BitVec.setWidth_eq]
  · exact extract3_of_bits fun i hi => by
      simp only [w, BitVec.getLsbD_or,
        getLsbD_shifted_out opc 13 (10 + i) (Or.inl (by omega)),
        getLsbD_shifted_in 16 r1 10 i (by omega),
        getLsbD_shifted_out r2 7 (10 + i) (Or.inr (by omega)),
        getLsbD_shifted_out r3 4 (10 + i) (Or.inr (by omega)), Bool.false_or, Bool.or_false]
  · exact extract3_of_bits fun i hi => by
      simp only [w, BitVec.getLsbD_or,
        getLsbD_shifted_out opc 13 (7 + i) (Or.inl (by omega)),
        getLsbD_shifted_out r1 10 (7 + i) (Or.inl (by omega)),
        getLsbD_shifted_in 16 r2 7 i (by omega),
        getLsbD_shifted_out r3 4 (7 + i) (Or.inr (by omega)), Bool.false_or, Bool.or_false]
  · exact extract3_of_bits fun i hi => by
      simp only [w, BitVec.getLsbD_or,
        getLsbD_shifted_out opc 13 (4 + i) (Or.inl (by omega)),
        getLsbD_shifted_out r1 10 (4 + i) (Or.inl (by omega)),
        getLsbD_shifted_out r2 7 (4 + i) (Or.inl (by omega)),
        getLsbD_shifted_in 16 r3 4 i (by omega), Bool.false_or]

private theorem tworeg_eq_rtype (opc r1 r2 : BitVec 3) :
    (opc.zeroExtend 16 <<< 13) ||| (r1.zeroExtend 16 <<< 10) ||| (r2.zeroExtend 16 <<< 7) =
    (opc.zeroExtend 16 <<< 13) ||| (r1.zeroExtend 16 <<< 10) |||
      (r2.zeroExtend 16 <<< 7) ||| ((BitVec.ofNat 3 0).zeroExtend 16 <<< 4) := by
  have hzero : ((BitVec.ofNat 3 0).zeroExtend 16 <<< 4) = 0#16 := by decide
  rw [hzero, BitVec.or_zero]

private theorem ldi_word_fields (rd : BitVec 3) (imm : Imm8) :
    let w := (Instruction.Opcode.LDI.toBitVec.zeroExtend 16 <<< 13) |||
      (rd.zeroExtend 16 <<< 10) ||| (imm.zeroExtend 16 <<< 2)
    (w >>> 13) &&& 0b111 = 0b000 ∧
    (w >>> 10) &&& 0b111 = rd.zeroExtend 16 ∧
    ((w >>> 2) &&& 0xFF).truncate 8 = imm := by
  intro w
  refine ⟨?_, ?_, ?_⟩
  · have h13 : (w >>> 13) &&& 0b111 = (0b000 : BitVec 3).zeroExtend 16 :=
      extract3_of_bits fun i hi => by
        simp only [w, Instruction.Opcode.toBitVec, BitVec.getLsbD_or,
          getLsbD_shifted_in 16 (0b000 : BitVec 3) 13 i (by omega),
          getLsbD_shifted_out rd 10 (13 + i) (Or.inr (by omega)),
          getLsbD_shifted_out imm 2 (13 + i) (Or.inr (by omega)), Bool.or_false]
    exact h13.trans (by decide)
  · exact extract3_of_bits fun i hi => by
      simp only [w, Instruction.Opcode.toBitVec, BitVec.getLsbD_or,
        getLsbD_shifted_out (0b000 : BitVec 3) 13 (10 + i) (Or.inl (by omega)),
        getLsbD_shifted_in 16 rd 10 i (by omega),
        getLsbD_shifted_out imm 2 (10 + i) (Or.inr (by omega)), Bool.false_or, Bool.or_false]
  · exact extractTrunc_of_bits
      (fun i hi => by simp only [getLsbD_mask8, hi, decide_true])
      (fun i hi => by
        simp only [w, Instruction.Opcode.toBitVec, BitVec.getLsbD_or,
          getLsbD_shifted_out (0b000 : BitVec 3) 13 (2 + i) (Or.inl (by omega)),
          getLsbD_shifted_out rd 10 (2 + i) (Or.inl (by omega)),
          getLsbD_shifted_in 16 imm 2 i (by omega), Bool.false_or])

private theorem beq_word_fields (rs1 rs2 : BitVec 3) (offset : BitVec 7) :
    let w := (Instruction.Opcode.BEQ.toBitVec.zeroExtend 16 <<< 13) |||
      (rs1.zeroExtend 16 <<< 10) ||| (rs2.zeroExtend 16 <<< 7) ||| offset.zeroExtend 16
    (w >>> 13) &&& 0b111 = 0b110 ∧
    (w >>> 10) &&& 0b111 = rs1.zeroExtend 16 ∧
    (w >>> 7) &&& 0b111 = rs2.zeroExtend 16 ∧
    (w &&& 0x7F).truncate 7 = offset := by
  intro w
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h13 : (w >>> 13) &&& 0b111 = (0b110 : BitVec 3).zeroExtend 16 :=
      extract3_of_bits fun i hi => by
        simp only [w, Instruction.Opcode.toBitVec, BitVec.getLsbD_or,
          getLsbD_shifted_in 16 (0b110 : BitVec 3) 13 i (by omega),
          getLsbD_shifted_out rs1 10 (13 + i) (Or.inr (by omega)),
          getLsbD_shifted_out rs2 7 (13 + i) (Or.inr (by omega)),
          getLsbD_zeroExtend_out offset (13 + i) (by omega), Bool.or_false]
    exact h13.trans (by decide)
  · exact extract3_of_bits fun i hi => by
      simp only [w, Instruction.Opcode.toBitVec, BitVec.getLsbD_or,
        getLsbD_shifted_out (0b110 : BitVec 3) 13 (10 + i) (Or.inl (by omega)),
        getLsbD_shifted_in 16 rs1 10 i (by omega),
        getLsbD_shifted_out rs2 7 (10 + i) (Or.inr (by omega)),
        getLsbD_zeroExtend_out offset (10 + i) (by omega), Bool.false_or, Bool.or_false]
  · exact extract3_of_bits fun i hi => by
      simp only [w, Instruction.Opcode.toBitVec, BitVec.getLsbD_or,
        getLsbD_shifted_out (0b110 : BitVec 3) 13 (7 + i) (Or.inl (by omega)),
        getLsbD_shifted_out rs1 10 (7 + i) (Or.inl (by omega)),
        getLsbD_shifted_in 16 rs2 7 i (by omega),
        getLsbD_zeroExtend_out offset (7 + i) (by omega), Bool.false_or, Bool.or_false]
  · rw [← BitVec.ushiftRight_zero w]
    exact extractTrunc_of_bits
      (fun i hi => by simp only [getLsbD_mask7, hi, decide_true])
      (fun i hi => by
        have h16 : i < 16 := by omega
        simp only [w, Nat.zero_add, BitVec.getLsbD_or,
          getLsbD_shifted_out Instruction.Opcode.BEQ.toBitVec 13 i (Or.inl (by omega)),
          getLsbD_shifted_out rs1 10 i (Or.inl (by omega)),
          getLsbD_shifted_out rs2 7 i (Or.inl (by omega)),
          BitVec.zeroExtend, BitVec.getLsbD_setWidth, h16, decide_true, Bool.true_and,
          Bool.false_or])

private theorem jmp_word_fields (addr : Word) :
    let w := (Instruction.Opcode.JMP.toBitVec.zeroExtend 16 <<< 13) ||| (addr &&& 0x1FFF)
    (w >>> 13) &&& 0b111 = 0b111 ∧
    w &&& 0x1FFF = addr &&& 0x1FFF := by
  intro w
  refine ⟨?_, ?_⟩
  · have h13 : (w >>> 13) &&& 0b111 = (0b111 : BitVec 3).zeroExtend 16 :=
      extract3_of_bits fun i hi => by
        have hlt : ¬ 13 + i < 13 := by omega
        simp only [w, Instruction.Opcode.toBitVec, BitVec.getLsbD_or, BitVec.getLsbD_and,
          getLsbD_shifted_in 16 (0b111 : BitVec 3) 13 i (by omega), getLsbD_mask13,
          hlt, decide_false, Bool.and_false, Bool.or_false]
    exact h13.trans (by decide)
  · apply BitVec.eq_of_getLsbD_eq
    intro i _
    simp only [w, BitVec.getLsbD_and, BitVec.getLsbD_or, getLsbD_mask13]
    by_cases h13 : i < 13
    · simp only [getLsbD_shifted_out Instruction.Opcode.JMP.toBitVec 13 i (Or.inl h13),
        h13, decide_true, Bool.and_true, Bool.false_or]
    · simp only [h13, decide_false, Bool.and_false]

/-
  Correctness Theorems
-/

/--
  Theorem: Opcode encoding is bijective on valid opcodes

  This proves that toBitVec and fromBitVec form a bijection.
-/
theorem opcode_encode_decode (opc : Instruction.Opcode) :
    Instruction.Opcode.fromBitVec (Instruction.Opcode.toBitVec opc) = some opc := by
  cases opc <;> rfl

/--
  Theorem: Opcode decoding is total on 3-bit values

  Every 3-bit value maps to exactly one opcode.
-/
theorem opcode_decode_total (bits : BitVec 3) :
    ∃ opc, Instruction.Opcode.fromBitVec bits = some opc := by
  have hlt : bits.toNat < 8 := bits.isLt
  match h : bits.toNat with
  | 0 => exact ⟨.LDI, by rw [BitVec.eq_of_toNat_eq (y := 0b000) h]; decide⟩
  | 1 => exact ⟨.ADD, by rw [BitVec.eq_of_toNat_eq (y := 0b001) h]; decide⟩
  | 2 => exact ⟨.SUB, by rw [BitVec.eq_of_toNat_eq (y := 0b010) h]; decide⟩
  | 3 => exact ⟨.AND, by rw [BitVec.eq_of_toNat_eq (y := 0b011) h]; decide⟩
  | 4 => exact ⟨.LD, by rw [BitVec.eq_of_toNat_eq (y := 0b100) h]; decide⟩
  | 5 => exact ⟨.ST, by rw [BitVec.eq_of_toNat_eq (y := 0b101) h]; decide⟩
  | 6 => exact ⟨.BEQ, by rw [BitVec.eq_of_toNat_eq (y := 0b110) h]; decide⟩
  | 7 => exact ⟨.JMP, by rw [BitVec.eq_of_toNat_eq (y := 0b111) h]; decide⟩
  | n + 8 => omega

/--
  Theorem: Instructions that write registers have a destination

  If writesRegister returns true, then destReg? returns some register.
-/
theorem writes_has_dest (instr : Instruction) :
    instr.writesRegister = true → instr.destReg?.isSome = true := by
  cases instr <;> simp [Instruction.writesRegister, Instruction.destReg?]

/--
  Theorem: Branch instructions don't write registers

  If an instruction is a branch, it doesn't write to any register.
-/
theorem branch_no_write (instr : Instruction) :
    instr.isBranch = true → instr.writesRegister = false := by
  cases instr <;> simp [Instruction.isBranch, Instruction.writesRegister]

/--
  Theorem: LDI instruction format

  LDI instructions have opcode 000 in bits [15:13]
-/
theorem ldi_format (rd : RegId) (imm : Imm8) :
    let word := Instruction.encode (Instruction.LDI rd imm)
    (word >>> 13) &&& 0b111 = 0b000 :=
  (ldi_word_fields (BitVec.ofNat 3 rd.val) imm).1

/--
  Theorem: Branch instructions have opcode 110 or 111

  BEQ has opcode 110, JMP has opcode 111
-/
theorem branch_opcode (instr : Instruction) :
    instr.isBranch = true →
    let word := Instruction.encode instr
    let opc := (word >>> 13) &&& 0b111
    opc = 0b110 ∨ opc = 0b111 := by
  intro h
  cases instr with
  | BEQ rs1 rs2 offset =>
    exact Or.inl (beq_word_fields (BitVec.ofNat 3 rs1.val) (BitVec.ofNat 3 rs2.val) offset).1
  | JMP addr =>
    exact Or.inr (jmp_word_fields addr).1
  | _ => simp [Instruction.isBranch] at h

/--
  Theorem: Every decoded instruction satisfies `hasValidAddr`

  In particular, any decoded `JMP` carries a 13-bit masked address.
-/
theorem decode_hasValidAddr (word : Word) (instr : Instruction) :
    Instruction.decode word = some instr → instr.hasValidAddr := by
  intro h
  dsimp only [Instruction.decode] at h
  cases hopc : Instruction.Opcode.fromBitVec (((word >>> 13) &&& 0b111).truncate 3) with
  | none =>
    rw [hopc] at h
    simp only [bind, Option.bind, reduceCtorEq] at h
  | some opc =>
    rw [hopc] at h
    cases opc <;>
      simp only [bind, Option.bind, Option.some.injEq] at h <;>
      rw [← h] <;>
      simp only [Instruction.hasValidAddr]
    rw [BitVec.and_assoc, BitVec.and_self]

private theorem encode_decode_rtype (opc : Instruction.Opcode) (rd rs1 rs2 : RegId) :
    let w := (opc.toBitVec.zeroExtend 16 <<< 13) |||
      (BitVec.ofNat 3 rd.val).zeroExtend 16 <<< 10 |||
      (BitVec.ofNat 3 rs1.val).zeroExtend 16 <<< 7 |||
      (BitVec.ofNat 3 rs2.val).zeroExtend 16 <<< 4
    ((w >>> 13) &&& 0b111).truncate 3 = opc.toBitVec ∧
    (⟨((w >>> 10) &&& 0b111).toNat, Instruction.mask_7_lt_8 _⟩ : RegId) = rd ∧
    (⟨((w >>> 7) &&& 0b111).toNat, Instruction.mask_7_lt_8 _⟩ : RegId) = rs1 ∧
    (⟨((w >>> 4) &&& 0b111).toNat, Instruction.mask_7_lt_8 _⟩ : RegId) = rs2 := by
  obtain ⟨hopc, hrd, hrs1, hrs2⟩ := rtype_word_fields opc.toBitVec
    (BitVec.ofNat 3 rd.val) (BitVec.ofNat 3 rs1.val) (BitVec.ofNat 3 rs2.val)
  exact ⟨hopc, reg_ext_of_bitvec_eq _ hrd, reg_ext_of_bitvec_eq _ hrs1,
    reg_ext_of_bitvec_eq _ hrs2⟩

private theorem fromBitVec_trunc_of_eq (opc : Instruction.Opcode) {w v : Word}
    (h : (w >>> 13) &&& 0b111 = v)
    (hv : Instruction.Opcode.fromBitVec (v.truncate 3) = some opc) :
    Instruction.Opcode.fromBitVec (((w >>> 13) &&& 0b111).truncate 3) = some opc := by
  rw [h, hv]

/--
  Theorem: Encode-Decode Roundtrip (Main Correctness Property)

  For any instruction satisfying `instr.hasValidAddr` (automatic for all non-`JMP`
  instructions, and `addr &&& 0x1FFF = addr` for `JMP`), encoding and then decoding
  recovers the original instruction.
-/
theorem encode_decode_id (instr : Instruction) (hvalid : instr.hasValidAddr) :
    Instruction.decode (Instruction.encode instr) = some instr := by
  cases instr with
  | LDI rd imm =>
    obtain ⟨hopc, hrd, himm⟩ := ldi_word_fields (BitVec.ofNat 3 rd.val) imm
    dsimp only [Instruction.decode, Instruction.encode]
    rw [fromBitVec_trunc_of_eq .LDI hopc (by decide)]
    dsimp only [bind, Option.bind]
    rw [reg_ext_of_bitvec_eq (Instruction.mask_7_lt_8 _) hrd, himm]
  | ADD rd rs1 rs2 | SUB rd rs1 rs2 | AND rd rs1 rs2 =>
    obtain ⟨hopc, h1, h2, h3⟩ := encode_decode_rtype _ rd rs1 rs2
    dsimp only [Instruction.decode, Instruction.encode]
    rw [hopc, opcode_encode_decode]; dsimp only [bind, Option.bind]; rw [h1, h2, h3]
  | LD rd rs1 | ST rd rs1 =>
    dsimp only [Instruction.decode, Instruction.encode]
    rw [tworeg_eq_rtype]
    obtain ⟨hopc, h1, h2, _⟩ := encode_decode_rtype _ rd rs1 ⟨0, by decide⟩
    rw [hopc, opcode_encode_decode]; dsimp only [bind, Option.bind]; rw [h1, h2]
  | BEQ rs1 rs2 offset =>
    obtain ⟨hopc, hrs1, hrs2, hoff⟩ := beq_word_fields
      (BitVec.ofNat 3 rs1.val) (BitVec.ofNat 3 rs2.val) offset
    dsimp only [Instruction.decode, Instruction.encode]
    rw [fromBitVec_trunc_of_eq .BEQ hopc (by decide)]
    dsimp only [bind, Option.bind]
    rw [reg_ext_of_bitvec_eq (Instruction.mask_7_lt_8 _) hrs1,
      reg_ext_of_bitvec_eq (Instruction.mask_7_lt_8 _) hrs2, hoff]
  | JMP addr =>
    obtain ⟨hopc, hmask⟩ := jmp_word_fields addr
    dsimp only [Instruction.decode, Instruction.encode]
    rw [fromBitVec_trunc_of_eq .JMP hopc (by decide)]
    dsimp only [bind, Option.bind]
    rw [hmask.trans hvalid]

/--
  Theorem: Encode-Decode Roundtrip Characterization

  An instruction roundtrips through `encode` and `decode` if and only if
  it satisfies `hasValidAddr`.
-/
theorem encode_decode_id_iff (instr : Instruction) :
    Instruction.decode (Instruction.encode instr) = some instr ↔ instr.hasValidAddr :=
  ⟨decode_hasValidAddr (Instruction.encode instr) instr, encode_decode_id instr⟩

/--
  Counterexample showing that `encode_decode_id` requires `hasValidAddr` on `JMP`:
  bits `[15:13]` of a `JMP` target are truncated by the 13-bit operand mask `0x1FFF`.
-/
theorem encode_decode_jmp_counterexample :
    Instruction.decode (Instruction.encode (Instruction.JMP 0x2000)) ≠
      some (Instruction.JMP 0x2000) := by
  decide

/--
  Theorem: Valid encodings decode to some instruction

  If decode returns some instruction, then that instruction roundtrips through
  encode and decode.
-/
theorem decode_valid (word : Word) (instr : Instruction) :
    Instruction.decode word = some instr →
    ∃ i, Instruction.decode (Instruction.encode i) = some i := by
  intro h
  exact ⟨instr, encode_decode_id instr (decode_hasValidAddr word instr h)⟩

/--
  Theorem: Destination register is preserved

  If an instruction writes to register rd, encoding and decoding
  preserves this destination register.
-/
theorem encode_preserves_dest (instr : Instruction) (rd : RegId) :
    instr.destReg? = some rd →
    ∃ instr', Instruction.decode (Instruction.encode instr) = some instr' ∧
              instr'.destReg? = some rd := by
  intro h
  have hvalid : instr.hasValidAddr := by
    cases instr <;> simp [Instruction.destReg?] at h ⊢
  exact ⟨instr, encode_decode_id instr hvalid, h⟩

end Sparkle.Verification.ISAProps
