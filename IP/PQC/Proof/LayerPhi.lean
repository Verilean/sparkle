/-
  IP.PQC.Proof.LayerPhi — the HT layer's state machine and its three sub-units' state machines written with the split
  definitions (IP/PQC/Proof/WencSplit.lean, WsgnSplit.lean, WpkSplit.lean, LayerSplit.lean, all GENERATED), and the kernel
  checks that they ARE the transcribed ones (`we_phi_split`, `ws_phi_split`, `wp_phi_split`, `l_phi_split`), as
  `k_phi_split` for keygen. Proofs about the layer unfold only the registers and lets they talk about. Notes section 15.10.
-/
import IP.PQC.Proof.WencSplit
import IP.PQC.Proof.WsgnSplit
import IP.PQC.Proof.WpkSplit
import IP.PQC.Proof.LayerSplit

set_option linter.unusedVariables false

namespace Sparkle.IP.PQC.Proof.LayerPhi

open Sparkle.Core
open Sparkle.IP.PQC.Proof.WencLink Sparkle.IP.PQC.Proof.WsgnLink Sparkle.IP.PQC.Proof.WpkLink Sparkle.IP.PQC.Proof.LayerLink
open Sparkle.IP.PQC.Proof.WencSplit Sparkle.IP.PQC.Proof.WsgnSplit Sparkle.IP.PQC.Proof.WpkSplit Sparkle.IP.PQC.Proof.LayerSplit
open Sparkle.IP.PQC.Proof.DigestStep (vmux)
open Sparkle.IP.PQC.Proof.Stutter (run)
open Sparkle.IP.PQC.Proof.SpArbiterBridge (clNext)

/-- One cycle of the encoding unit, split. -/
def weP (s : WESt) (x : WEInV) : WESt :=
  { L := weStepS s x
    C := clNext s.C (wer_launchR s) 1#8 20#16 x.dn }

/-- One cycle of the WOTS sign unit, split. -/
def wsP (s : WSSt) (x : WSInV) : WSSt :=
  { L := wsStepS s x
    C := clNext s.C (wsr_launchR s && wsq_isHash s x) (wsq_spDs s x) (wsq_spOutLen s x) x.dn
    MmemByte := fun a => if wsp_memByte_we s x && a == wsp_memByte_wa s x then wsp_memByte_wd s x else s.MmemByte a
    MpsMem := fun a => if wsp_psMem_we s x && a == wsp_psMem_wa s x then wsp_psMem_wd s x else s.MpsMem a
    DmemByte := s.MmemByte (wsp_memByte_ra s x)
    DpsMem := s.MpsMem (wsp_psMem_ra s x) }

/-- One cycle of the WOTS public-key unit, split. -/
def wpP (s : WPSt) (x : WPInV) : WPSt :=
  { L := wpStepS s x
    C := clNext s.C (wpr_launchR s && wpq_isHash s x) (wpq_spDs s x) (wpq_spOutLen s x) x.dn
    MmemByte := fun a => if wpp_memByte_we s x && a == wpp_memByte_wa s x then wpp_memByte_wd s x else s.MmemByte a
    MpsMem := fun a => if wpp_psMem_we s x && a == wpp_psMem_wa s x then wpp_psMem_wd s x else s.MpsMem a
    DmemByte := s.MmemByte (wpp_memByte_ra s x)
    DpsMem := s.MpsMem (wpp_psMem_ra s x) }

/-- The sub-units' inputs at one cycle, split. -/
def lEncU (s : LSt) (x : LInV) : WEInV := ⟨lu_enc_0 s x, lu_enc_1 s x, lu_enc_2 s x, lu_enc_3 s x, lu_enc_4 s x, lu_enc_5 s x, lu_enc_6 s x, lu_enc_7 s x, lu_enc_8 s x, lu_enc_9 s x, lu_enc_10 s x⟩
def lSgnU (s : LSt) (x : LInV) : WSInV := ⟨lu_sgn_0 s x, lu_sgn_1 s x, lu_sgn_2 s x, lu_sgn_3 s x, lu_sgn_4 s x, lu_sgn_5 s x, lu_sgn_6 s x, lu_sgn_7 s x, lu_sgn_8 s x, lu_sgn_9 s x, lu_sgn_10 s x, lu_sgn_11 s x⟩
def lPkU (s : LSt) (x : LInV) : WPInV := ⟨lu_wpk_0 s x, lu_wpk_1 s x, lu_wpk_2 s x, lu_wpk_3 s x, lu_wpk_4 s x, lu_wpk_5 s x, lu_wpk_6 s x, lu_wpk_7 s x, lu_wpk_8 s x, lu_wpk_9 s x⟩

/-- One cycle of the whole layer, split. -/
def lP (s : LSt) (x : LInV) : LSt :=
  { L := lStepS s x
    C := clNext s.C (lr_launchR s) 1#8 20#16 x.lDone
    Msig := fun a => if lp_sigByte_we s x && a == lp_sigByte_wa s x then lp_sigByte_wd s x else s.Msig a
    Dsig := s.Msig (lp_sigByte_ra s x)
    E := weP s.E (lEncU s x)
    G := wsP s.G (lSgnU s x)
    K := wpP s.K (lPkU s x) }

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem we_phi_split (s : WESt) (x : WEInV) : wePhi s x = weP s x := by kernel_rfl'
theorem ws_phi_split (s : WSSt) (x : WSInV) : wsPhi s x = wsP s x := by kernel_rfl'
theorem wp_phi_split (s : WPSt) (x : WPInV) : wpPhi s x = wpP s x := by kernel_rfl'
/-- The split layer step IS the transcribed one, the three sub-units included (kernel `rfl`). -/
theorem l_phi_split (s : LSt) (x : LInV) : lPhi s x = lP s x := by kernel_rfl'

theorem l_run_split (x : Nat → LInV) (s0 : LSt) : ∀ t, run lPhi s0 x t = run lP s0 x t
  | 0 => rfl
  | t + 1 => by
    show lPhi (run lPhi s0 x t) (x t) = lP (run lP s0 x t) (x t)
    rw [l_run_split x s0 t, l_phi_split]

end Sparkle.IP.PQC.Proof.LayerPhi

#print axioms Sparkle.IP.PQC.Proof.LayerPhi.we_phi_split
#print axioms Sparkle.IP.PQC.Proof.LayerPhi.ws_phi_split
#print axioms Sparkle.IP.PQC.Proof.LayerPhi.wp_phi_split
#print axioms Sparkle.IP.PQC.Proof.LayerPhi.l_phi_split
#print axioms Sparkle.IP.PQC.Proof.LayerPhi.l_run_split
