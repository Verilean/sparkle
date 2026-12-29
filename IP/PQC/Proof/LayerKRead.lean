/-
  IP.PQC.Proof.LayerKRead — the layer's keygen read port (layer 2: authentication path, surrogates and root read from
  keygen's kept memory) and the top's extra `kdR` register (notes section 15.10).

  In the top, the layer's `kRdData` input is the register `kdR` (`kdR <~ kg.rdData`, one edge), and keygen's idle
  read port gives `rdData` two edges after its read inputs (`k_rd_port`, KeygenResult.lean); the layer's
  `kRdLevel` / `kRdIdx` / `kRdByte` outputs are its registers `kLvR` / `kIxR` / `kBR`. So the word the layer sees at
  cycle `c + 3` is the kept word addressed at cycle `c`: three edges.

  Proved here, on the layer side:
  * `l_kRd_insens`: the layer reads `kRdData` ONLY at a capture cycle (`lCap`: state `T_RD` or `R_RD` with
    `kphR = 3`); at every other cycle the whole next state (registers, adapter, signature memory and latch, the three
    sub-units) is the same whatever `kRdData` is.
  * `l_kaddr_hold`: in `T_RD` / `R_RD` before the capture (`kphR` 0, 1, 2) the step keeps the state and the three
    address registers and advances `kphR` by one; `l_knx`: `T_NX` / `R_NX` enter `T_RD` / `R_RD` with `kphR = 0`. Hence
    at a capture cycle `c + 3` the address outputs have been constant since `c` (the cycle with `kphR = 0`): the layer
    leaves exactly the three edges the top's read path needs (`kdR` 1 + keygen 2).
  Connection OBLIGATION (not proved here): at every capture cycle `c + 3` of the layer, in both configurations,
  `kRdData` is keygen's kept word at the address `(kRdLevel, kRdIdx, kRdByte)` of cycle `c` (in the top: keygen idle,
  the top's own read path `isRD` not using keygen's read port, `kdR` one edge, `k_rd_port` two edges, and the kept
  memory the same in the two configurations, `top_keygen_result`). With `l_kRd_insens` this is the only condition on
  `kRdData` the layer's behaviour depends on.
-/
import IP.PQC.Proof.LayerInv

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Sparkle.IP.PQC.Proof.LayerKRead

open Sparkle.Core
open Sparkle.IP.PQC.Proof.LayerLink Sparkle.IP.PQC.Proof.LayerSplit Sparkle.IP.PQC.Proof.LayerPhi
open Sparkle.IP.PQC.Proof.DigestStep (vmux band_def bor_def bnot_def)
open scoped Sparkle.IP.PQC.Proof.DigestStep

/-- A capture cycle of the keygen read port. -/
def lCap (s : LSt) : Bool := (ll_isT_RD s || ll_isR_RD s) && ll_kCap s

set_option maxHeartbeats 4000000 in
/-- Outside a capture cycle the step does not read `kRdData`. -/
theorem l_kRd_insens (s : LSt) (x : LInV) (v : BitVec 8) (h : lCap s = false) :
    lP s { x with kRdData := v } = lP s x := by
  simp only [lCap, Bool.and_eq_false_iff, Bool.or_eq_false_iff] at h
  have hr : ln_rootR s { x with kRdData := v } = ln_rootR s x := by
    rcases h with ⟨h1, h2⟩ | h3
    · simp [ln_rootR, h2, vmux]
    · simp [ln_rootR, h3, vmux]
  have hw : ll_wEn s = true → ll_wData s { x with kRdData := v } = ll_wData s x := by
    intro hw
    have hk : (ll_isT_RD s && ll_kCap s) = false := by
      rcases h with ⟨h1, h2⟩ | h3
      · simp [h1]
      · simp [h3]
    simp only [ll_wEn, bor_def, Bool.or_eq_true] at hw
    simp only [ll_wData, vmux]
    rcases hw with ((h1 | h1) | h1) | h1
    · simp [h1]
    · by_cases hc : ll_isCP_C s = true <;> simp [hc, h1]
    · by_cases hc : ll_isCP_C s = true <;> by_cases hv : lr_vR s = true <;> simp [hc, hv, h1]
    · rw [band_def] at h1; rw [h1] at hk; exact absurd hk (by decide)
  unfold lP
  congr 1
  · simp only [lStepS, hr]
    rfl
  · funext a
    show (if ll_wEn s && a == lr_wAR s then ll_wData s { x with kRdData := v } else s.Msig a) =
      (if ll_wEn s && a == lr_wAR s then ll_wData s x else s.Msig a)
    by_cases hwe : ll_wEn s = true
    · rw [hw hwe]
    · simp only [Bool.not_eq_true] at hwe
      simp [hwe]

/-- In `T_RD` / `R_RD` before the capture the step keeps the state and the keygen read address and advances `kphR`. -/
theorem l_kaddr_hold (s : LSt) (x : LInV) (hT : ll_isT_RD s = true ∨ ll_isR_RD s = true) (hk : ll_kCap s = false) :
    lr_stR (lP s x) = lr_stR s ∧ lr_kphR (lP s x) = lr_kphR s + 1#2 ∧ lr_kLvR (lP s x) = lr_kLvR s ∧
    lr_kIxR (lP s x) = lr_kIxR s ∧ lr_kBR (lP s x) = lr_kBR s := by
  have hT' : lr_stR s = 17#5 ∨ lr_stR s = 19#5 := by
    rcases hT with h | h
    · left; simpa [ll_isT_RD] using h
    · right; simpa [ll_isR_RD] using h
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · show ln_stR s x = _
    rcases hT' with h | h <;> simp [ln_stR, ll_isIDLE, ll_isE_LD, ll_isE_ST, ll_isE_W, ll_isD_LD, ll_isS_ST, ll_isS_W, ll_isCP_C, ll_isCP_M, ll_isL_ST, ll_isL_W, ll_isEV, ll_isPW, ll_isEV2, ll_isND_L, ll_isND_W, ll_isT_NX, ll_isT_RD, ll_isR_NX, ll_isR_RD, ll_isFE, ll_isFAIL, ll_isPUSH, ll_isPOP, vmux, h, hk]
  · show ln_kphR s x = _
    rcases hT' with h | h <;> simp [ln_kphR, ll_isIDLE, ll_isE_LD, ll_isE_ST, ll_isE_W, ll_isD_LD, ll_isS_ST, ll_isS_W, ll_isCP_C, ll_isCP_M, ll_isL_ST, ll_isL_W, ll_isEV, ll_isPW, ll_isEV2, ll_isND_L, ll_isND_W, ll_isT_NX, ll_isT_RD, ll_isR_NX, ll_isR_RD, ll_isFE, ll_isFAIL, ll_isPUSH, ll_isPOP, vmux, h, hk]
  · show ln_kLvR s x = _
    rcases hT' with h | h <;> simp [ln_kLvR, ll_isIDLE, ll_isE_LD, ll_isE_ST, ll_isE_W, ll_isD_LD, ll_isS_ST, ll_isS_W, ll_isCP_C, ll_isCP_M, ll_isL_ST, ll_isL_W, ll_isEV, ll_isPW, ll_isEV2, ll_isND_L, ll_isND_W, ll_isT_NX, ll_isT_RD, ll_isR_NX, ll_isR_RD, ll_isFE, ll_isFAIL, ll_isPUSH, ll_isPOP, vmux, h]
  · show ln_kIxR s x = _
    rcases hT' with h | h <;> simp [ln_kIxR, ll_isIDLE, ll_isE_LD, ll_isE_ST, ll_isE_W, ll_isD_LD, ll_isS_ST, ll_isS_W, ll_isCP_C, ll_isCP_M, ll_isL_ST, ll_isL_W, ll_isEV, ll_isPW, ll_isEV2, ll_isND_L, ll_isND_W, ll_isT_NX, ll_isT_RD, ll_isR_NX, ll_isR_RD, ll_isFE, ll_isFAIL, ll_isPUSH, ll_isPOP, vmux, h]
  · show ln_kBR s x = _
    rcases hT' with h | h <;> simp [ln_kBR, ll_isIDLE, ll_isE_LD, ll_isE_ST, ll_isE_W, ll_isD_LD, ll_isS_ST, ll_isS_W, ll_isCP_C, ll_isCP_M, ll_isL_ST, ll_isL_W, ll_isEV, ll_isPW, ll_isEV2, ll_isND_L, ll_isND_W, ll_isT_NX, ll_isT_RD, ll_isR_NX, ll_isR_RD, ll_isFE, ll_isFAIL, ll_isPUSH, ll_isPOP, vmux, h, hk]

/-- `T_NX` / `R_NX` enter `T_RD` / `R_RD` with `kphR = 0`. -/
theorem l_knx (s : LSt) (x : LInV) :
    (lr_stR s = 16#5 → lr_stR (lP s x) = 17#5 ∧ lr_kphR (lP s x) = 0#2) ∧
    (lr_stR s = 18#5 → lr_stR (lP s x) = 19#5 ∧ lr_kphR (lP s x) = 0#2) := by
  refine ⟨fun h => ⟨?_, ?_⟩, fun h => ⟨?_, ?_⟩⟩
  · show ln_stR s x = _; simp [ln_stR, ll_isIDLE, ll_isE_LD, ll_isE_ST, ll_isE_W, ll_isD_LD, ll_isS_ST, ll_isS_W, ll_isCP_C, ll_isCP_M, ll_isL_ST, ll_isL_W, ll_isEV, ll_isPW, ll_isEV2, ll_isND_L, ll_isND_W, ll_isT_NX, ll_isT_RD, ll_isR_NX, ll_isR_RD, ll_isFE, ll_isFAIL, ll_isPUSH, ll_isPOP, vmux, h]
  · show ln_kphR s x = _; simp [ln_kphR, ll_isIDLE, ll_isE_LD, ll_isE_ST, ll_isE_W, ll_isD_LD, ll_isS_ST, ll_isS_W, ll_isCP_C, ll_isCP_M, ll_isL_ST, ll_isL_W, ll_isEV, ll_isPW, ll_isEV2, ll_isND_L, ll_isND_W, ll_isT_NX, ll_isT_RD, ll_isR_NX, ll_isR_RD, ll_isFE, ll_isFAIL, ll_isPUSH, ll_isPOP, vmux, h]
  · show ln_stR s x = _; simp [ln_stR, ll_isIDLE, ll_isE_LD, ll_isE_ST, ll_isE_W, ll_isD_LD, ll_isS_ST, ll_isS_W, ll_isCP_C, ll_isCP_M, ll_isL_ST, ll_isL_W, ll_isEV, ll_isPW, ll_isEV2, ll_isND_L, ll_isND_W, ll_isT_NX, ll_isT_RD, ll_isR_NX, ll_isR_RD, ll_isFE, ll_isFAIL, ll_isPUSH, ll_isPOP, vmux, h]
  · show ln_kphR s x = _; simp [ln_kphR, ll_isIDLE, ll_isE_LD, ll_isE_ST, ll_isE_W, ll_isD_LD, ll_isS_ST, ll_isS_W, ll_isCP_C, ll_isCP_M, ll_isL_ST, ll_isL_W, ll_isEV, ll_isPW, ll_isEV2, ll_isND_L, ll_isND_W, ll_isT_NX, ll_isT_RD, ll_isR_NX, ll_isR_RD, ll_isFE, ll_isFAIL, ll_isPUSH, ll_isPOP, vmux, h]

end Sparkle.IP.PQC.Proof.LayerKRead

#print axioms Sparkle.IP.PQC.Proof.LayerKRead.l_kRd_insens
#print axioms Sparkle.IP.PQC.Proof.LayerKRead.l_kaddr_hold
#print axioms Sparkle.IP.PQC.Proof.LayerKRead.l_knx
