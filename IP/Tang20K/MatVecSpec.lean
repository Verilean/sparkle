/-
  Tang Nano 20K ternary matrix–vector unit: the specification.
  Contract: notes/tang20k/bitlinear-plan.md §2.

  Weights are 2-bit codes, `decode 0 = -1, decode 1 = 0, decode 2 = +1`,
  and code 3 decodes to 0 (the extension the device and the host reference
  share).  Inputs are integers with `-128 ≤ x j ≤ 127` (signed bytes).
  `y i = Σ_j decode (W i j) * x j`.

  `psum_bound`: every partial sum of a row lies in [-128 k, 128 k], so a row
  result lies in [-8192, 8192] and a 16-bit two's-complement accumulator
  never overflows (`row_fits16`).
-/

namespace Sparkle.IP.Tang20K.MatVec

def rows : Nat := 64
def cols : Nat := 64

/-- The value of a 2-bit weight code. -/
def decode (c : Fin 4) : Int :=
  match c.val with
  | 0 => -1
  | 2 => 1
  | _ => 0

theorem decode_cases (c : Fin 4) : decode c = -1 ∨ decode c = 0 ∨ decode c = 1 := by
  unfold decode; split <;> simp

/-- For the three ternary codes, `decode` is the ternary value; code 3 is the extension. -/
theorem decode_ternary :
    decode 0 = -1 ∧ decode 1 = 0 ∧ decode 2 = 1 ∧ decode 3 = 0 := by decide

/-- The sum of the first `k` products of a row. -/
def psum (w : Fin 64 → Fin 4) (x : Fin 64 → Int) : Nat → Int
  | 0 => 0
  | k + 1 => psum w x k + (if h : k < 64 then decode (w ⟨k, h⟩) * x ⟨k, h⟩ else 0)

/-- One row result. -/
def rowSum (w : Fin 64 → Fin 4) (x : Fin 64 → Int) : Int := psum w x 64

/-- The specification: `y i = Σ_j decode (W i j) * x j`. -/
def matvecSpec (W : Fin 64 → Fin 64 → Fin 4) (x : Fin 64 → Int) (i : Fin 64) : Int :=
  rowSum (W i) x

/-- Signed-byte inputs. -/
def InputsOk (x : Fin 64 → Int) : Prop := ∀ j, -128 ≤ x j ∧ x j ≤ 127

theorem term_bound (c : Fin 4) (v : Int) (hv : -128 ≤ v ∧ v ≤ 127) :
    -128 ≤ decode c * v ∧ decode c * v ≤ 128 := by
  rcases decode_cases c with h | h | h <;> rw [h] <;> omega

theorem psum_bound (w : Fin 64 → Fin 4) (x : Fin 64 → Int) (hx : InputsOk x) :
    ∀ k : Nat, -128 * (k : Int) ≤ psum w x k ∧ psum w x k ≤ 128 * (k : Int) := by
  intro k
  induction k with
  | zero => simp [psum]
  | succ k ih =>
    simp only [psum]
    split
    · next h =>
      have := term_bound (w ⟨k, h⟩) (x ⟨k, h⟩) (hx ⟨k, h⟩)
      push_cast; omega
    · push_cast; omega

/-- A row result lies in [-8192, 8192]. -/
theorem row_bound (w : Fin 64 → Fin 4) (x : Fin 64 → Int) (hx : InputsOk x) :
    -8192 ≤ rowSum w x ∧ rowSum w x ≤ 8192 := by
  have := psum_bound w x hx 64
  unfold rowSum; omega

/-- Every partial sum, hence every accumulator value, fits in 16-bit two's complement. -/
theorem psum_fits16 (w : Fin 64 → Fin 4) (x : Fin 64 → Int) (hx : InputsOk x) (k : Nat)
    (hk : k ≤ 64) : -(2 ^ 15 : Int) ≤ psum w x k ∧ psum w x k < 2 ^ 15 := by
  have := psum_bound w x hx k
  have : (k : Int) ≤ 64 := by exact_mod_cast hk
  constructor <;> omega

/-! ### Executable reference on lists (used by the tests) -/

/-- `W` as 64 rows of 64 codes, `x` as 64 integers. -/
def matvecList (W : List (List Nat)) (x : List Int) : List Int :=
  W.map fun row =>
    (row.zip x).foldl (fun acc (c, v) => acc + decode ⟨c % 4, Nat.mod_lt _ (by decide)⟩ * v) 0

end Sparkle.IP.Tang20K.MatVec
