/-
  IP.PQC.Proof.WsgnWin — the request window of the WOTS sign unit (client 4 of the top, inside the HT layer),
  keygen-like (notes section 15.10, plan item 1).

  The relation `gNrm` keeps every register, the adapter and both memories (chain memory `MmemByte`, P || S memory
  `MpsMem`), and ignores exactly:
  * `sDataR` while no write is pending (`sWenR` low): it is read only as the chain-memory write data, under `sWenR`
    (the write-only kind `WR` writes `curR`, not `sDataR`); restored before use: a step that sets `sWenR` loads `sDataR`
    from that output byte (`capSec`), which both runs share;
  * the chain-memory read latch `DmemByte`: in a hash it is never consumed (every hash segment reads `curR`, `adrsSh` or
    the P || S memory: `g_dSrc`, the descriptor source is never 0 for a hash kind), and no register update reads it
    except the copy (`copyCur`, kind `COPY`, not a hash); outside hashes it follows `rdAddr` while idle (read by the
    layer's copy only after `rdOk`) and is refreshed by the copy's `freshR` bubble (plan item 2);
  * the P || S read latch `DpsMem`: the offered byte reads it for segments 3 / 4; `GLat` (it equals `MpsMem` at the
    current P || S address) holds after every step that does not write `MpsMem` (`g_lat_step`), in particular at every
    step of a window, so the offered byte is `gOffer` of the state (`g_off_port`).
  `settle` commits the lazy chain-memory write of the secrets (`sWenR`: an output byte of the PRF squeeze is written at
  `wptrR` one cycle later) and sets `freshR` (in a hash `freshR` is not read: the source is never 0, so `freshEff` is
  true). The waiting predicate `gWait`: a W state, the operation running, no launch pulse, a hash kind, a source
  register that is not 0, no done pulse. `gEngine_ok` instantiates the abstract window (ReqWindow.lean);
  `g_request2`: two traces of the unit (any inputs) whose windows satisfy `ClientOK` (same `F`, `ds`, `len`) and start
  in waiting states with `GLat` equal up to `gNrm` accept the same pairs, receive the same bytes and end equal up to
  `gNrm`.
-/
import IP.PQC.Proof.ReqWindow
import IP.PQC.Proof.LayerInv

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Sparkle.IP.PQC.Proof.WsgnWin

open Sparkle.Core
open Sparkle.IP.PQC.Proof.WsgnLink Sparkle.IP.PQC.Proof.WsgnSplit Sparkle.IP.PQC.Proof.LayerPhi
open Sparkle.IP.PQC.Proof.LayerInv (gIsW g_w_step g_w_noidle)
open Sparkle.IP.PQC.Proof.DigestStep (vmux band_def bor_def bnot_def)
open scoped Sparkle.IP.PQC.Proof.DigestStep
open Sparkle.IP.PQC.Proof.SpArbiterBridge (clNext)
open Sparkle.IP.PQC.Proof.ReqWindow
open Sparkle.IP.PQC.Proof.ClientContract

/-- The registers with `sDataR` cleared while no write is pending. -/
def gNrmL (s : WSSt) : HList WsgnStep.wsS :=
  (wsr_stR s, wsr_launchR s, wsr_opRunR s, wsr_freshR s, wsr_kindR s, wsr_segR s, wsr_srcR s, wsr_addrR s, wsr_remR s,
   wsr_curR s, wsr_adrsSh s, wsr_layerR s, wsr_treeR s, wsr_leafR s, wsr_typeR s, wsr_w2R s, wsr_hR s, wsr_ptrR s,
   wsr_wptrR s, wsr_sWenR s, (if wsr_sWenR s then wsr_sDataR s else 0#8), wsr_doneR s, wsr_digR s, wsr_cntR s,
   wsr_okR s, wsr_wpR s, wsr_pPR s, wsr_pSR s, ())

/-- The relation's normal form (see the header). -/
def gNrm (s : WSSt) : WSSt := ⟨gNrmL s, s.C, s.MmemByte, s.MpsMem, 0#8, 0#8⟩

/-- The pending write committed, `freshR` set. -/
def gSettleL (s : WSSt) : HList WsgnStep.wsS :=
  (wsr_stR s, wsr_launchR s, wsr_opRunR s, true, wsr_kindR s, wsr_segR s, wsr_srcR s, wsr_addrR s, wsr_remR s,
   wsr_curR s, wsr_adrsSh s, wsr_layerR s, wsr_treeR s, wsr_leafR s, wsr_typeR s, wsr_w2R s, wsr_hR s, wsr_ptrR s,
   (if wsr_sWenR s then wsr_wptrR s + 1#10 else wsr_wptrR s), false, wsr_sDataR s, wsr_doneR s, wsr_digR s,
   wsr_cntR s, wsr_okR s, wsr_wpR s, wsr_pPR s, wsr_pSR s, ())

def gSettle (s : WSSt) : WSSt :=
  ⟨gSettleL s, s.C, fun a => if wsr_sWenR s && a == wsr_wptrR s then wsr_sDataR s else s.MmemByte a, s.MpsMem,
   s.DmemByte, s.DpsMem⟩

/-- A hash of the sign unit waits on the sponge. -/
def gWait (s : WSSt) : Prop :=
  gIsW s ∧ wsr_opRunR s = true ∧ wsr_launchR s = false ∧ wsl_isHash s = true ∧ wsr_srcR s ≠ 0#3 ∧
    wsr_doneR s = false

/-- The P || S address the offered byte reads for segments 3 / 4. -/
def gPsAddr (s : WSSt) : BitVec 7 :=
  vmux (wsr_srcR s == 3#3) ((0#2 : BitVec 2) ++ wsr_pPR s) (((0#2 : BitVec 2) ++ wsr_pSR s) + 20#7)

/-- The P || S read latch holds the word at the current P || S address. -/
def GLat (s : WSSt) : Prop := s.DpsMem = s.MpsMem (gPsAddr s)

/-- The canonical offered pair: the P || S word read from the memory. -/
def gOffer (s : WSSt) : BitVec 8 × Bool :=
  (vmux (wsr_srcR s == 1#3) ((wsr_curR s).extractLsb' 152 8)
    (vmux (wsr_srcR s == 2#3) ((wsr_adrsSh s).extractLsb' 168 8) (s.MpsMem (gPsAddr s))), wsl_inLastS s)

/-- Canonical port inputs. -/
def gX (r ov : Bool) (b : BitVec 8) (dn : Bool) : WSInV :=
  ⟨false, false, 0#8, false, 0#8, 0#64, 0#32, 0#10, r, ov, b, dn⟩
def gAccX : WSInV := gX true false 0#8 false
def gOutX (b : BitVec 8) : WSInV := gX false true b false
def gOutDoneX (b : BitVec 8) : WSInV := gX false true b true

theorem clNext_quiet (c : HList Sparkle.IP.PQC.Proof.SpArbiterBridge.CS) (ds : BitVec 8) (l : BitVec 16) :
    clNext c false ds l false = c := by
  obtain ⟨a, b, d, ⟨⟩⟩ := c; rfl

/-- For a hash kind the descriptor source is never 0 (only the copy kind reads the chain memory). -/
theorem g_dSrc (s : WSSt) (h : wsl_isHash s = true) : wsl_dSrc s ≠ 0#3 := by
  have hk : wsl_kCOPY s = false := by
    simp only [wsl_isHash, band_def, bnot_def, Bool.and_eq_true, Bool.not_eq_true'] at h; exact h.1
  simp only [wsl_kCOPY] at hk
  simp only [wsl_dSrc, wsl_desc, vmux]
  by_cases h0 : wsr_kindR s = 0#3
  · simp only [h0]
    by_cases a : wsl_segSel s = 0#3 <;> by_cases b : wsl_segSel s = 1#3 <;> simp [a, b] <;> (try decide)
  · by_cases h1 : wsr_kindR s = 1#3
    · simp only [h1]
      by_cases a : wsl_segSel s = 0#3 <;> by_cases b : wsl_segSel s = 1#3 <;> simp [a, b] <;> (try decide)
    · have h2 : wsr_kindR s ≠ 2#3 := by simpa using hk
      simp [h0, h1, h2]

theorem g_wait_hash {s : WSSt} (h : gWait s) : wsl_kCOPY s = false ∧ wsl_kWR s = false := by
  have := h.2.2.2.1
  simp only [wsl_isHash, band_def, bnot_def, Bool.and_eq_true, Bool.not_eq_true'] at this; exact this

/-- In a waiting state `freshEff` is true (the source is not the chain memory). -/
theorem g_fresh {s : WSSt} (h : gWait s) : wsl_freshEff s = true := by
  have := h.2.2.2.2.1
  simp [wsl_freshEff, wsl_srcMem, this]

theorem g_wait_step (s : WSSt) (x : WSInV) (hw : gWait s) (hdn : x.dn = false) : gWait (wsP s x) := by
  obtain ⟨hW, hop, hla, hh, hsrc, hd⟩ := hw
  obtain ⟨hk, hl, hst⟩ := g_w_step s x hW
  have hod : wsl_opDone s x = false := by simp [wsl_opDone, vmux, hh, hdn]
  have hW' : gIsW (wsP s x) := by unfold gIsW; show _ ; rw [show wsr_stR (wsP s x) = wsn_stR s x from rfl, hst hod]; exact hW
  refine ⟨hW', ?_, hl, ?_, ?_, ?_⟩
  · show wsn_opRunR s x = true
    simp [wsn_opRunR, vmux, hla, hod, hop]
  · rw [g_isHash_of_kind s x hk, hh]
  · show wsn_srcR s x ≠ 0#3
    simp only [wsn_srcR, vmux, hla, Bool.false_or]
    split
    · exact g_dSrc s hh
    · exact hsrc
  · show wsn_doneR s x = false
    unfold gIsW at hW
    rcases hW with h|h|h|h <;> simp [wsn_doneR, wsl_isFE, h]
where
  g_isHash_of_kind := Sparkle.IP.PQC.Proof.LayerInv.g_isHash_of_kind

theorem gwait_settle (s : WSSt) : gWait (gSettle s) ↔ gWait s := Iff.rfl

/-- `gNrm` of two states from their parts. -/
theorem gnrm_eq {a b : WSSt} (h1 : gNrmL a = gNrmL b) (h2 : a.C = b.C) (h3 : a.MmemByte = b.MmemByte)
    (h4 : a.MpsMem = b.MpsMem) : gNrm a = gNrm b := by
  unfold gNrm; rw [h1, h2, h3, h4]

theorem gnrm_L {a b : WSSt} (h : gNrm a = gNrm b) : gNrmL a = gNrmL b := by
  have := congrArg WSSt.L h; exact this

theorem g_notidle {s : WSSt} (h : gWait s) : wsl_isIDLE s = false ∧ wsl_isSEC_L s = false ∧ wsl_isSEC_D s = false := by
  rcases h.1 with h|h|h|h <;> simp [wsl_isIDLE, wsl_isSEC_L, wsl_isSEC_D, h]

theorem g_wrA {s : WSSt} (h : gWait s) : wsl_wrActive s = false := by
  simp [wsl_wrActive, (g_wait_hash h).2]

theorem g_copy {s : WSSt} (h : gWait s) (x : WSInV) : wsl_copyCur s x = false := by
  simp [wsl_copyCur, (g_wait_hash h).1]

theorem g_accM {s : WSSt} (h : gWait s) (x : WSInV) : wsl_accM s x = wsl_acceptHash s x := by
  simp [wsl_accM, wsl_acceptHash, wsl_inValidS, band_def]

theorem g_accept {s : WSSt} (h : gWait s) (x : WSInV) : wsl_accept s x = wsl_acceptHash s x := by
  simp [wsl_accept, vmux, h.2.2.2.1]

@[simp] theorem gn_stR (s : WSSt) : wsr_stR (gNrm s) = wsr_stR s := rfl
@[simp] theorem gs_stR (s : WSSt) : wsr_stR (gSettle s) = wsr_stR s := rfl
@[simp] theorem gn_launchR (s : WSSt) : wsr_launchR (gNrm s) = wsr_launchR s := rfl
@[simp] theorem gs_launchR (s : WSSt) : wsr_launchR (gSettle s) = wsr_launchR s := rfl
@[simp] theorem gn_opRunR (s : WSSt) : wsr_opRunR (gNrm s) = wsr_opRunR s := rfl
@[simp] theorem gs_opRunR (s : WSSt) : wsr_opRunR (gSettle s) = wsr_opRunR s := rfl
@[simp] theorem gn_freshR (s : WSSt) : wsr_freshR (gNrm s) = wsr_freshR s := rfl
@[simp] theorem gs_freshR (s : WSSt) : wsr_freshR (gSettle s) = true := rfl
@[simp] theorem gn_kindR (s : WSSt) : wsr_kindR (gNrm s) = wsr_kindR s := rfl
@[simp] theorem gs_kindR (s : WSSt) : wsr_kindR (gSettle s) = wsr_kindR s := rfl
@[simp] theorem gn_segR (s : WSSt) : wsr_segR (gNrm s) = wsr_segR s := rfl
@[simp] theorem gs_segR (s : WSSt) : wsr_segR (gSettle s) = wsr_segR s := rfl
@[simp] theorem gn_srcR (s : WSSt) : wsr_srcR (gNrm s) = wsr_srcR s := rfl
@[simp] theorem gs_srcR (s : WSSt) : wsr_srcR (gSettle s) = wsr_srcR s := rfl
@[simp] theorem gn_addrR (s : WSSt) : wsr_addrR (gNrm s) = wsr_addrR s := rfl
@[simp] theorem gs_addrR (s : WSSt) : wsr_addrR (gSettle s) = wsr_addrR s := rfl
@[simp] theorem gn_remR (s : WSSt) : wsr_remR (gNrm s) = wsr_remR s := rfl
@[simp] theorem gs_remR (s : WSSt) : wsr_remR (gSettle s) = wsr_remR s := rfl
@[simp] theorem gn_curR (s : WSSt) : wsr_curR (gNrm s) = wsr_curR s := rfl
@[simp] theorem gs_curR (s : WSSt) : wsr_curR (gSettle s) = wsr_curR s := rfl
@[simp] theorem gn_adrsSh (s : WSSt) : wsr_adrsSh (gNrm s) = wsr_adrsSh s := rfl
@[simp] theorem gs_adrsSh (s : WSSt) : wsr_adrsSh (gSettle s) = wsr_adrsSh s := rfl
@[simp] theorem gn_layerR (s : WSSt) : wsr_layerR (gNrm s) = wsr_layerR s := rfl
@[simp] theorem gs_layerR (s : WSSt) : wsr_layerR (gSettle s) = wsr_layerR s := rfl
@[simp] theorem gn_treeR (s : WSSt) : wsr_treeR (gNrm s) = wsr_treeR s := rfl
@[simp] theorem gs_treeR (s : WSSt) : wsr_treeR (gSettle s) = wsr_treeR s := rfl
@[simp] theorem gn_leafR (s : WSSt) : wsr_leafR (gNrm s) = wsr_leafR s := rfl
@[simp] theorem gs_leafR (s : WSSt) : wsr_leafR (gSettle s) = wsr_leafR s := rfl
@[simp] theorem gn_typeR (s : WSSt) : wsr_typeR (gNrm s) = wsr_typeR s := rfl
@[simp] theorem gs_typeR (s : WSSt) : wsr_typeR (gSettle s) = wsr_typeR s := rfl
@[simp] theorem gn_w2R (s : WSSt) : wsr_w2R (gNrm s) = wsr_w2R s := rfl
@[simp] theorem gs_w2R (s : WSSt) : wsr_w2R (gSettle s) = wsr_w2R s := rfl
@[simp] theorem gn_hR (s : WSSt) : wsr_hR (gNrm s) = wsr_hR s := rfl
@[simp] theorem gs_hR (s : WSSt) : wsr_hR (gSettle s) = wsr_hR s := rfl
@[simp] theorem gn_ptrR (s : WSSt) : wsr_ptrR (gNrm s) = wsr_ptrR s := rfl
@[simp] theorem gs_ptrR (s : WSSt) : wsr_ptrR (gSettle s) = wsr_ptrR s := rfl
@[simp] theorem gn_wptrR (s : WSSt) : wsr_wptrR (gNrm s) = wsr_wptrR s := rfl
@[simp] theorem gs_wptrR (s : WSSt) : wsr_wptrR (gSettle s) = (if wsr_sWenR s then wsr_wptrR s + 1#10 else wsr_wptrR s) := rfl
@[simp] theorem gn_sWenR (s : WSSt) : wsr_sWenR (gNrm s) = wsr_sWenR s := rfl
@[simp] theorem gs_sWenR (s : WSSt) : wsr_sWenR (gSettle s) = false := rfl
@[simp] theorem gn_sDataR (s : WSSt) : wsr_sDataR (gNrm s) = (if wsr_sWenR s then wsr_sDataR s else 0#8) := rfl
@[simp] theorem gs_sDataR (s : WSSt) : wsr_sDataR (gSettle s) = wsr_sDataR s := rfl
@[simp] theorem gn_doneR (s : WSSt) : wsr_doneR (gNrm s) = wsr_doneR s := rfl
@[simp] theorem gs_doneR (s : WSSt) : wsr_doneR (gSettle s) = wsr_doneR s := rfl
@[simp] theorem gn_digR (s : WSSt) : wsr_digR (gNrm s) = wsr_digR s := rfl
@[simp] theorem gs_digR (s : WSSt) : wsr_digR (gSettle s) = wsr_digR s := rfl
@[simp] theorem gn_cntR (s : WSSt) : wsr_cntR (gNrm s) = wsr_cntR s := rfl
@[simp] theorem gs_cntR (s : WSSt) : wsr_cntR (gSettle s) = wsr_cntR s := rfl
@[simp] theorem gn_okR (s : WSSt) : wsr_okR (gNrm s) = wsr_okR s := rfl
@[simp] theorem gs_okR (s : WSSt) : wsr_okR (gSettle s) = wsr_okR s := rfl
@[simp] theorem gn_wpR (s : WSSt) : wsr_wpR (gNrm s) = wsr_wpR s := rfl
@[simp] theorem gs_wpR (s : WSSt) : wsr_wpR (gSettle s) = wsr_wpR s := rfl
@[simp] theorem gn_pPR (s : WSSt) : wsr_pPR (gNrm s) = wsr_pPR s := rfl
@[simp] theorem gs_pPR (s : WSSt) : wsr_pPR (gSettle s) = wsr_pPR s := rfl
@[simp] theorem gn_pSR (s : WSSt) : wsr_pSR (gNrm s) = wsr_pSR s := rfl
@[simp] theorem gs_pSR (s : WSSt) : wsr_pSR (gSettle s) = wsr_pSR s := rfl
@[simp] theorem gn_Dm (s : WSSt) : (gNrm s).DmemByte = 0#8 := rfl
@[simp] theorem gn_Dp (s : WSSt) : (gNrm s).DpsMem = 0#8 := rfl
@[simp] theorem gs_Dm (s : WSSt) : (gSettle s).DmemByte = s.DmemByte := rfl
@[simp] theorem gs_Dp (s : WSSt) : (gSettle s).DpsMem = s.DpsMem := rfl

@[simp] theorem gp_stR (s : WSSt) (x : WSInV) : wsr_stR (wsP s x) = wsn_stR s x := rfl
@[simp] theorem gp_launchR (s : WSSt) (x : WSInV) : wsr_launchR (wsP s x) = wsn_launchR s x := rfl
@[simp] theorem gp_opRunR (s : WSSt) (x : WSInV) : wsr_opRunR (wsP s x) = wsn_opRunR s x := rfl
@[simp] theorem gp_freshR (s : WSSt) (x : WSInV) : wsr_freshR (wsP s x) = wsn_freshR s x := rfl
@[simp] theorem gp_kindR (s : WSSt) (x : WSInV) : wsr_kindR (wsP s x) = wsn_kindR s x := rfl
@[simp] theorem gp_segR (s : WSSt) (x : WSInV) : wsr_segR (wsP s x) = wsn_segR s x := rfl
@[simp] theorem gp_srcR (s : WSSt) (x : WSInV) : wsr_srcR (wsP s x) = wsn_srcR s x := rfl
@[simp] theorem gp_addrR (s : WSSt) (x : WSInV) : wsr_addrR (wsP s x) = wsn_addrR s x := rfl
@[simp] theorem gp_remR (s : WSSt) (x : WSInV) : wsr_remR (wsP s x) = wsn_remR s x := rfl
@[simp] theorem gp_curR (s : WSSt) (x : WSInV) : wsr_curR (wsP s x) = wsn_curR s x := rfl
@[simp] theorem gp_adrsSh (s : WSSt) (x : WSInV) : wsr_adrsSh (wsP s x) = wsn_adrsSh s x := rfl
@[simp] theorem gp_layerR (s : WSSt) (x : WSInV) : wsr_layerR (wsP s x) = wsn_layerR s x := rfl
@[simp] theorem gp_treeR (s : WSSt) (x : WSInV) : wsr_treeR (wsP s x) = wsn_treeR s x := rfl
@[simp] theorem gp_leafR (s : WSSt) (x : WSInV) : wsr_leafR (wsP s x) = wsn_leafR s x := rfl
@[simp] theorem gp_typeR (s : WSSt) (x : WSInV) : wsr_typeR (wsP s x) = wsn_typeR s x := rfl
@[simp] theorem gp_w2R (s : WSSt) (x : WSInV) : wsr_w2R (wsP s x) = wsn_w2R s x := rfl
@[simp] theorem gp_hR (s : WSSt) (x : WSInV) : wsr_hR (wsP s x) = wsn_hR s x := rfl
@[simp] theorem gp_ptrR (s : WSSt) (x : WSInV) : wsr_ptrR (wsP s x) = wsn_ptrR s x := rfl
@[simp] theorem gp_wptrR (s : WSSt) (x : WSInV) : wsr_wptrR (wsP s x) = wsn_wptrR s x := rfl
@[simp] theorem gp_sWenR (s : WSSt) (x : WSInV) : wsr_sWenR (wsP s x) = wsn_sWenR s x := rfl
@[simp] theorem gp_sDataR (s : WSSt) (x : WSInV) : wsr_sDataR (wsP s x) = wsn_sDataR s x := rfl
@[simp] theorem gp_doneR (s : WSSt) (x : WSInV) : wsr_doneR (wsP s x) = wsn_doneR s x := rfl
@[simp] theorem gp_digR (s : WSSt) (x : WSInV) : wsr_digR (wsP s x) = wsn_digR s x := rfl
@[simp] theorem gp_cntR (s : WSSt) (x : WSInV) : wsr_cntR (wsP s x) = wsn_cntR s x := rfl
@[simp] theorem gp_okR (s : WSSt) (x : WSInV) : wsr_okR (wsP s x) = wsn_okR s x := rfl
@[simp] theorem gp_wpR (s : WSSt) (x : WSInV) : wsr_wpR (wsP s x) = wsn_wpR s x := rfl
@[simp] theorem gp_pPR (s : WSSt) (x : WSInV) : wsr_pPR (wsP s x) = wsn_pPR s x := rfl
@[simp] theorem gp_pSR (s : WSSt) (x : WSInV) : wsr_pSR (wsP s x) = wsn_pSR s x := rfl

set_option maxHeartbeats 16000000 in
/-- (U) In a waiting state the step does not read what `gNrm` clears. -/
theorem g_U (s : WSSt) (x : WSInV) (hw : gWait s) : gNrm (wsP s x) = gNrm (wsP (gNrm s) x) := by
  have hwn : gWait (gNrm s) := hw
  have hc := g_copy hw x
  have hc' := g_copy hwn x
  have hA := g_wrA hw
  apply gnrm_eq
  · show gNrmL (wsP s x) = gNrmL (wsP (gNrm s) x)
    have e : wsn_curR s x = wsn_curR (gNrm s) x := by
      simp only [wsn_curR, hc, hc', vmux, Bool.false_eq_true, ite_false]; rfl
    simp only [gNrmL, gp_stR, gp_launchR, gp_opRunR, gp_freshR, gp_kindR, gp_segR, gp_srcR, gp_addrR, gp_remR, gp_curR, gp_adrsSh, gp_layerR, gp_treeR, gp_leafR, gp_typeR, gp_w2R, gp_hR, gp_ptrR, gp_wptrR, gp_sWenR, gp_sDataR, gp_doneR, gp_digR, gp_cntR, gp_okR, gp_wpR, gp_pPR, gp_pSR]
    rw [e]
    rfl
  · rfl
  · funext a
    show (if wsl_wEn s && a == wsr_wptrR s then wsl_wData s else s.MmemByte a) =
      (if wsl_wEn (gNrm s) && a == wsr_wptrR (gNrm s) then wsl_wData (gNrm s) else s.MmemByte a)
    have hA' : wsl_wrActive (gNrm s) = false := hA
    simp only [wsl_wEn, wsl_wData, hA, hA', vmux, Bool.or_false]
    cases h : wsr_sWenR s
    · have h' : wsr_sWenR (gNrm s) = false := h
      simp [h, h']
    · simp [gNrm, gNrmL, h]
  · rfl

set_option maxHeartbeats 16000000 in
/-- (S) In a waiting state the step from `settle s` is the step from `s` up to `gNrm`. -/
theorem g_S (s : WSSt) (x : WSInV) (hw : gWait s) : gNrm (wsP s x) = gNrm (wsP (gSettle s) x) := by
  have hws : gWait (gSettle s) := hw
  have hf : wsl_freshEff s = true := g_fresh hw
  have hf' : wsl_freshEff (gSettle s) = true := g_fresh hws
  have hv : wsl_inValidS (gSettle s) = wsl_inValidS s := by simp only [wsl_inValidS, hf, hf']; rfl
  have ha : wsl_accept (gSettle s) x = wsl_accept s x := by
    rw [g_accept hws, g_accept hw]; simp only [wsl_acceptHash, hv]
  have hm : wsl_accM (gSettle s) x = wsl_accM s x := by
    rw [g_accM hws, g_accM hw]; simp only [wsl_acceptHash, hv]
  have hse : wsl_segEnd (gSettle s) x = wsl_segEnd s x := by simp only [wsl_segEnd, ha]; rfl
  have hsm : wsl_segEndM (gSettle s) x = wsl_segEndM s x := by simp only [wsl_segEndM, hm]; rfl
  have hod : wsl_opDone (gSettle s) x = wsl_opDone s x := by simp only [wsl_opDone, hse]; rfl
  have hA := g_wrA hw
  have hA' : wsl_wrActive (gSettle s) = false := hA
  obtain ⟨hi, hl, hd⟩ := g_notidle hw
  have hl' : wsl_isSEC_L (gSettle s) = false := hl
  have hd' : wsl_isSEC_D (gSettle s) = false := hd
  apply gnrm_eq
  · show gNrmL (wsP s x) = gNrmL (wsP (gSettle s) x)
    have ew : wsn_wptrR s x = wsn_wptrR (gSettle s) x := by
      simp only [wsn_wptrR, wsl_wEn, hA, hA', hl, hl', hd, hd', vmux, Bool.or_false, Bool.false_eq_true, ite_false]
      cases h : wsr_sWenR s <;> simp [gSettle, gSettleL, h]
    simp only [gNrmL, gp_stR, gp_launchR, gp_opRunR, gp_freshR, gp_kindR, gp_segR, gp_srcR, gp_addrR, gp_remR, gp_curR, gp_adrsSh, gp_layerR, gp_treeR, gp_leafR, gp_typeR, gp_w2R, gp_hR, gp_ptrR, gp_wptrR, gp_sWenR, gp_sDataR, gp_doneR, gp_digR, gp_cntR, gp_okR, gp_wpR, gp_pPR, gp_pSR]
    simp only [wsn_stR, wsn_opRunR, wsn_freshR, wsn_segR, wsn_srcR, wsn_addrR, wsn_remR, wsn_curR, wsn_adrsSh,
      wsl_copyCur, wsl_rotCur, wsl_capCur, wsn_pPR, wsn_pSR, wsl_srcN, wsl_pN, wsl_sN, ha, hm, hse, hsm, hod, ew]
    rfl
  · rfl
  · funext a
    show (if wsl_wEn s && a == wsr_wptrR s then wsl_wData s else s.MmemByte a) =
      (if wsl_wEn (gSettle s) && a == wsr_wptrR (gSettle s) then wsl_wData (gSettle s) else
        (if wsr_sWenR s && a == wsr_wptrR s then wsr_sDataR s else s.MmemByte a))
    simp only [wsl_wEn, wsl_wData, hA, hA', vmux, Bool.or_false]
    simp [gSettle, gSettleL]
  · rfl

set_option maxHeartbeats 16000000 in
/-- (V) In a waiting state the step reads the inputs only through the port events. -/
theorem g_V (r : WSSt) (x y : WSInV) (hw : gWait r) (hr : (wsl_inValidS r && x.rdy) = (wsl_inValidS r && y.rdy))
    (hov : x.ov = y.ov) (hob : x.ov = true → x.ob = y.ob) (hdn : x.dn = y.dn) :
    gNrm (wsP r x) = gNrm (wsP r y) := by
  have ha : wsl_accept r x = wsl_accept r y := by rw [g_accept hw, g_accept hw]; exact hr
  have hm : wsl_accM r x = wsl_accM r y := by rw [g_accM hw, g_accM hw]; exact hr
  have hse : wsl_segEnd r x = wsl_segEnd r y := by simp only [wsl_segEnd, ha]
  have hsm : wsl_segEndM r x = wsl_segEndM r y := by simp only [wsl_segEndM, hm]
  have hod : wsl_opDone r x = wsl_opDone r y := by simp only [wsl_opDone, hse, hdn]
  have hcc : wsl_capCur r x = wsl_capCur r y := by simp only [wsl_capCur, hov]
  have hcs : wsl_capSec r x = wsl_capSec r y := by simp only [wsl_capSec, hov]
  have hcp : wsl_copyCur r x = wsl_copyCur r y := by simp only [wsl_copyCur, ha]
  have hrc : wsl_rotCur r x = wsl_rotCur r y := by simp only [wsl_rotCur, ha]
  have hrp : wsl_rotP r x = wsl_rotP r y := by simp only [wsl_rotP, ha]
  have hrs : wsl_rotS r x = wsl_rotS r y := by simp only [wsl_rotS, ha]
  obtain ⟨hi, hl, hd⟩ := g_notidle hw
  apply gnrm_eq
  · show gNrmL (wsP r x) = gNrmL (wsP r y)
    have eob : wsl_capCur r y = true ∨ wsl_capSec r y = true → x.ob = y.ob := by
      intro h; apply hob
      rcases h with h | h
      · rw [← hcc] at h; simp only [wsl_capCur, band_def, Bool.and_eq_true] at h; exact h.1.1.1
      · rw [← hcs] at h; simp only [wsl_capSec, band_def, Bool.and_eq_true] at h; exact h.1.1
    have ec : wsr_curR (wsP r x) = wsr_curR (wsP r y) := by
      show wsn_curR r x = wsn_curR r y
      simp only [wsn_curR, hcc, hcp, hrc, vmux]
      by_cases h : wsl_capCur r y = true
      · simp only [h, ite_true, eob (Or.inl h)]
      · simp only [h, Bool.false_eq_true, ite_false]
    have ed : (if wsr_sWenR (wsP r x) then wsr_sDataR (wsP r x) else 0#8) =
        (if wsr_sWenR (wsP r y) then wsr_sDataR (wsP r y) else 0#8) := by
      show (if wsn_sWenR r x then wsn_sDataR r x else 0#8) = (if wsn_sWenR r y then wsn_sDataR r y else 0#8)
      simp only [wsn_sWenR, wsn_sDataR, hcs]
      by_cases h : wsl_capSec r y = true
      · simp only [h, ite_true, eob (Or.inr h)]
      · simp only [h, Bool.false_eq_true, ite_false]
    simp only [gNrmL]
    rw [ec, ed]
    simp only [gp_stR, gp_launchR, gp_opRunR, gp_freshR, gp_kindR, gp_segR, gp_srcR, gp_addrR, gp_remR, gp_curR, gp_adrsSh, gp_layerR, gp_treeR, gp_leafR, gp_typeR, gp_w2R, gp_hR, gp_ptrR, gp_wptrR, gp_sWenR, gp_sDataR, gp_doneR, gp_digR, gp_cntR, gp_okR, gp_wpR, gp_pPR, gp_pSR]
    simp only [wsn_stR, wsn_opRunR, wsn_freshR, wsn_segR, wsn_srcR, wsn_addrR, wsn_remR, wsn_adrsSh, wsn_layerR,
      wsn_treeR, wsn_leafR, wsn_sWenR, wsn_digR, wsn_cntR, wsn_okR, wsn_wpR, wsn_pPR, wsn_pSR, wsl_srcN, wsl_pN,
      wsl_sN, wsl_ldD, ha, hm, hse, hsm, hod, hcs, hi, vmux, band_def, Bool.false_and, Bool.false_eq_true, ite_false]
    rfl
  · show clNext r.C (wsr_launchR r && wsq_isHash r y) (wsq_spDs r y) (wsq_spOutLen r y) x.dn = _
    rw [hdn]; rfl
  · rfl
  · funext a
    show (if wsl_isIDLE r && x.loadEn && a == wsr_wpR r then x.loadData else r.MpsMem a) =
      (if wsl_isIDLE r && y.loadEn && a == wsr_wpR r then y.loadData else r.MpsMem a)
    simp [hi]

set_option maxHeartbeats 16000000 in
/-- (N) No event: the step is `settle` (up to `gNrm`). -/
theorem g_N (s : WSSt) (x : WSInV) (hw : gWait s) (hacc : (wsl_inValidS s && x.rdy) = false)
    (hov : x.ov = false) (hdn : x.dn = false) : gNrm (wsP s x) = gNrm (gSettle s) := by
  have hA : wsl_accept s x = false := by rw [g_accept hw]; exact hacc
  have hM : wsl_accM s x = false := by rw [g_accM hw]; exact hacc
  have hk := g_wait_hash hw
  have hwr := g_wrA hw
  apply gnrm_eq
  · obtain ⟨hW, hop, hla, hh, hsrc, hd⟩ := hw
    obtain ⟨⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, ⟨⟩⟩, C, M1, M2, D1, D2⟩ := s
    simp only [wsr_stR, wsr_launchR, wsr_opRunR, wsr_freshR, wsr_kindR, wsr_segR, wsr_srcR, wsr_addrR, wsr_remR, wsr_curR, wsr_adrsSh, wsr_layerR, wsr_treeR, wsr_leafR, wsr_typeR, wsr_w2R, wsr_hR, wsr_ptrR, wsr_wptrR, wsr_sWenR, wsr_sDataR, wsr_doneR, wsr_digR, wsr_cntR, wsr_okR, wsr_wpR, wsr_pPR, wsr_pSR] at hop hla hd hk hwr
    subst hop hla hd
    simp only [wsl_kCOPY, wsl_kWR, wsr_kindR] at hk
    unfold gIsW at hW
    simp only [wsr_stR] at hW
    simp only [gNrmL, gSettle, gSettleL, gp_stR, gp_launchR, gp_opRunR, gp_freshR, gp_kindR, gp_segR, gp_srcR, gp_addrR, gp_remR, gp_curR, gp_adrsSh, gp_layerR, gp_treeR, gp_leafR, gp_typeR, gp_w2R, gp_hR, gp_ptrR, gp_wptrR, gp_sWenR, gp_sDataR, gp_doneR, gp_digR, gp_cntR, gp_okR, gp_wpR, gp_pPR, gp_pSR, wsn_stR, wsn_launchR, wsn_opRunR, wsn_freshR, wsn_kindR, wsn_segR, wsn_srcR, wsn_addrR, wsn_remR, wsn_curR, wsn_adrsSh, wsn_layerR, wsn_treeR, wsn_leafR, wsn_typeR, wsn_w2R, wsn_hR, wsn_ptrR, wsn_wptrR, wsn_sWenR, wsn_sDataR, wsn_doneR, wsn_digR, wsn_cntR, wsn_okR, wsn_wpR, wsn_pPR, wsn_pSR, wsl_isIDLE, wsl_isSEC_L, wsl_isSEC_W, wsl_isSEC_D, wsl_isCC_L, wsl_isCC_W, wsl_isCC_D, wsl_isCH_C, wsl_isCH_W, wsl_isCH_D, wsl_isCW_L, wsl_isCW_W, wsl_isCW_D, wsl_isFE, wsl_kSEC, wsl_kCHAIN, wsl_kCOPY, wsl_kWR, wsl_isHash, wsl_srcMem, wsl_freshEff, wsl_adrsC, wsl_target, wsl_atTarget, wsl_segSel, wsl_desc, wsl_dSrc, wsl_dAddr, wsl_dLen, wsl_lastIdx, wsl_isLastSeg, wsl_wrActive, wsl_wEn, wsl_wData, wsl_rdSel, wsl_segEndM, wsl_srcN, wsl_sN, wsl_pN, wsl_theByte, wsl_inLastS, wsl_spDs, wsl_spOutLen, wsl_segEnd, wsl_opDone, wsl_capCur, wsl_capSec, wsl_copyCur, wsl_rotCur, wsl_rotP, wsl_rotS, wsl_ldP, wsl_ldD, hA, hM, hov, hdn, wsr_stR, wsr_launchR, wsr_opRunR, wsr_freshR, wsr_kindR, wsr_segR, wsr_srcR, wsr_addrR, wsr_remR, wsr_curR, wsr_adrsSh, wsr_layerR, wsr_treeR, wsr_leafR, wsr_typeR, wsr_w2R, wsr_hR, wsr_ptrR, wsr_wptrR, wsr_sWenR, wsr_sDataR, wsr_doneR, wsr_digR, wsr_cntR, wsr_okR, wsr_wpR, wsr_pPR, wsr_pSR]
    rcases hW with h|h|h|h <;> subst h <;> simp [vmux, hk, hwr]
  · show clNext s.C (wsr_launchR s && wsl_isHash s) (wsl_spDs s) (wsl_spOutLen s) x.dn = s.C
    rw [hw.2.2.1, hdn]; exact clNext_quiet _ _ _
  · funext a
    show (if wsl_wEn s && a == wsr_wptrR s then wsl_wData s else s.MmemByte a) =
      (if wsr_sWenR s && a == wsr_wptrR s then wsr_sDataR s else s.MmemByte a)
    simp only [wsl_wEn, wsl_wData, hwr, vmux, bor_def, Bool.or_false, Bool.false_eq_true, ite_false]
  · funext a
    show (if wsl_isIDLE s && x.loadEn && a == wsr_wpR s then x.loadData else s.MpsMem a) = s.MpsMem a
    simp [(g_notidle hw).1]

theorem g_settle_congr (s s' : WSSt) (h : gNrm s = gNrm s') : gNrm (gSettle s) = gNrm (gSettle s') := by
  have hL := gnrm_L h
  have hC : s.C = s'.C := by have := congrArg WSSt.C h; exact this
  have hM : s.MmemByte = s'.MmemByte := by have := congrArg WSSt.MmemByte h; exact this
  have hP : s.MpsMem = s'.MpsMem := by have := congrArg WSSt.MpsMem h; exact this
  simp only [gNrmL, Prod.mk.injEq] at hL
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, e16, e17, e18, e19, e20, e21, e22, e23, e24, e25, e26, e27, e28, -⟩ := hL
  apply gnrm_eq
  · simp only [gNrmL, gs_stR, gs_launchR, gs_opRunR, gs_freshR, gs_kindR, gs_segR, gs_srcR, gs_addrR, gs_remR, gs_curR, gs_adrsSh, gs_layerR, gs_treeR, gs_leafR, gs_typeR, gs_w2R, gs_hR, gs_ptrR, gs_wptrR, gs_sWenR, gs_sDataR, gs_doneR, gs_digR, gs_cntR, gs_okR, gs_wpR, gs_pPR, gs_pSR, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, e16, e17, e18, e19, e20, e22, e23, e24, e25, e26, e27, e28]
    simp only [Bool.false_eq_true, ite_false]
  · exact hC
  · funext a
    show (if wsr_sWenR s && a == wsr_wptrR s then wsr_sDataR s else s.MmemByte a) =
      (if wsr_sWenR s' && a == wsr_wptrR s' then wsr_sDataR s' else s'.MmemByte a)
    rw [← e20, ← e19, hM]
    cases hs : wsr_sWenR s
    · rfl
    · have := e21; rw [hs, ← e20, hs] at this; simp only [ite_true] at this; rw [this]
  · exact hP

theorem g_settle_idem (s : WSSt) : gNrm (gSettle (gSettle s)) = gNrm (gSettle s) := by
  apply gnrm_eq
  · simp only [gNrmL, gs_stR, gs_launchR, gs_opRunR, gs_freshR, gs_kindR, gs_segR, gs_srcR, gs_addrR, gs_remR, gs_curR, gs_adrsSh, gs_layerR, gs_treeR, gs_leafR, gs_typeR, gs_w2R, gs_hR, gs_ptrR, gs_wptrR, gs_sWenR, gs_sDataR, gs_doneR, gs_digR, gs_cntR, gs_okR, gs_wpR, gs_pPR, gs_pSR, Bool.false_eq_true, ite_false]
  · rfl
  · funext a
    show (if wsr_sWenR (gSettle s) && a == wsr_wptrR (gSettle s) then wsr_sDataR (gSettle s) else
      (gSettle s).MmemByte a) = (gSettle s).MmemByte a
    simp
  · rfl

theorem g_cOffer_nrm (s s' : WSSt) (h : gNrm s = gNrm s') : gOffer s = gOffer s' := by
  show gOffer (gNrm s) = gOffer (gNrm s')
  rw [h]

/-- At an accept the offered pair is the canonical one (`GLat`: the P || S latch is restored). -/
theorem g_off_port (s : WSSt) (hw : gWait s) (hL : GLat s) :
    (wsl_theByte s, wsl_inLastS s) = gOffer (gSettle s) := by
  have hsrc : (wsr_srcR s == 0#3) = false := by simpa using hw.2.2.2.2.1
  unfold GLat at hL
  show _ = (vmux (wsr_srcR s == 1#3) ((wsr_curR s).extractLsb' 152 8)
    (vmux (wsr_srcR s == 2#3) ((wsr_adrsSh s).extractLsb' 168 8) (s.MpsMem (gPsAddr s))), wsl_inLastS s)
  simp only [wsl_theByte, vmux, hsrc, Bool.false_eq_true, ite_false, ite_self, hL]

/-- `GLat` holds after every step of a waiting state (the P || S memory is written only while idle, and the latch
    reads the next address). -/
theorem g_lat_step (s : WSSt) (x : WSInV) (hw : gWait s) : GLat (wsP s x) := by
  have hseg : wsl_segEndM s x = wsl_segEnd s x := by
    simp only [wsl_segEndM, wsl_segEnd, g_accept hw, g_accM hw]
  have hi := (g_notidle hw).1
  show s.MpsMem (wsp_psMem_ra s x) =
    (if wsl_isIDLE s && x.loadEn && gPsAddr (wsP s x) == wsr_wpR s then x.loadData else s.MpsMem (gPsAddr (wsP s x)))
  simp only [hi, Bool.false_and, Bool.false_eq_true, ite_false]
  congr 1
  simp only [wsp_psMem_ra, gPsAddr, gp_srcR, gp_pPR, gp_pSR, wsn_srcR, wsn_pPR, wsn_pSR, wsl_srcN, hseg]

/-- The sign unit as an abstract engine (see the header). -/
def gEngine : Engine WSSt WSInV where
  P := wsP
  nrm := gNrm
  settle := gSettle
  Wait := gWait
  Inv := fun _ => True
  Aux := GLat
  inV := wsl_inValidS
  offer := fun s => (wsl_theByte s, wsl_inLastS s)
  cOffer := gOffer
  rdy := WSInV.rdy
  ov := WSInV.ov
  ob := WSInV.ob
  dn := WSInV.dn
  accX := gAccX
  outX := gOutX
  outDoneX := gOutDoneX

theorem g_inV_settle (s : WSSt) (hw : gWait s) : wsl_inValidS (gSettle s) = wsl_inValidS s := by
  have hf : wsl_freshEff s = true := g_fresh hw
  have hf' : wsl_freshEff (gSettle s) = true := g_fresh (s := gSettle s) hw
  simp only [wsl_inValidS, hf, hf']; rfl

theorem gEngine_ok : EngineOK gEngine where
  wait_step := fun s x hw hd => g_wait_step s x hw hd
  wait_settle := fun s h => h
  settle_congr := g_settle_congr
  settle_idem := g_settle_idem
  congr := fun s s' y hw h => by
    have hw' : gWait s' := by
      have e : gWait (gNrm s) := hw
      have e' : gNrm s = gNrm s' := h
      rw [e'] at e; exact e
    show gNrm (wsP s y) = gNrm (wsP s' y)
    have e' : gNrm s = gNrm s' := h
    rw [g_U s y hw, e', ← g_U s' y hw']
  noev := fun s x hw ha ho hd => g_N s x hw ha ho hd
  acc := fun s x hw hv hr ho hd => by
    simp only [gEngine] at hw hv hr ho hd
    show gNrm (wsP s x) = gNrm (wsP (gSettle s) gAccX)
    rw [g_S s x hw]
    exact g_V _ x gAccX hw (by simp [gAccX, gX, hr, hv, g_inV_settle s hw]) (by simp [gAccX, gX, ho])
      (fun h => absurd h (by simp [ho])) (by simp [gAccX, gX, hd])
  out := fun s x hw ha ho hd => by
    simp only [gEngine] at hw ha ho hd
    show gNrm (wsP s x) = gNrm (wsP (gSettle s) (gOutX x.ob))
    have ha' : (wsl_inValidS (gSettle s) && x.rdy) = false := by rw [g_inV_settle s hw]; exact ha
    rw [g_S s x hw]
    exact g_V _ x _ hw (by simp [gOutX, gX, ha']) (by simp [gOutX, gX, ho]) (fun _ => rfl)
      (by simp [gOutX, gX, hd])
  outdone := fun s x hw ha ho hd => by
    simp only [gEngine] at hw ha ho hd
    show gNrm (wsP s x) = gNrm (wsP (gSettle s) (gOutDoneX x.ob))
    have ha' : (wsl_inValidS (gSettle s) && x.rdy) = false := by rw [g_inV_settle s hw]; exact ha
    rw [g_S s x hw]
    exact g_V _ x _ hw (by simp [gOutDoneX, gX, ha']) (by simp [gOutDoneX, gX, ho]) (fun _ => rfl)
      (by simp [gOutDoneX, gX, hd])
  accX_dn := rfl
  outX_dn := fun _ => rfl
  off_port := fun s _ hw hL _ => g_off_port s hw hL
  cOffer_nrm := fun s s' _ h => g_cOffer_nrm s s' h
  aux_step := fun s x _ hw _ _ _ => g_lat_step s x hw

/-- TWO ENVIRONMENTS, ONE SIGN-UNIT HASH: two traces of the WOTS sign unit (any inputs) whose windows `w .. d`
    satisfy `ClientOK` (same `F`, `ds`, `len`) and start in waiting states with `GLat`, equal up to `gNrm`, accept the
    same pairs, receive the same bytes (`F ds len ins`) and are equal up to `gNrm` after their `done`. -/
theorem g_request2 (S1 S2 : Nat → WSSt) (X1 X2 : Nat → WSInV) (hS1 : ∀ t, S1 (t + 1) = wsP (S1 t) (X1 t))
    (hS2 : ∀ t, S2 (t + 1) = wsP (S2 t) (X2 t)) (w1 d1 w2 d2 : Nat)
    (F : BitVec 8 → BitVec 16 → List (BitVec 8 × Bool) → List (BitVec 8)) (ds : BitVec 8) (len : BitVec 16)
    (ok1 : ClientOK (gEngine.port S1 X1) F ds len w1 d1) (ok2 : ClientOK (gEngine.port S2 X2) F ds len w2 d2)
    (hw1 : gWait (S1 w1)) (hw2 : gWait (S2 w2)) (hL1 : GLat (S1 w1)) (hL2 : GLat (S2 w2))
    (heq : gNrm (S1 w1) = gNrm (S2 w2)) :
    (gEngine.port S1 X1).ins w1 (d1 + 1 - w1) = (gEngine.port S2 X2).ins w2 (d2 + 1 - w2) ∧
    (gEngine.port S1 X1).outs w1 (d1 + 1 - w1) = (gEngine.port S2 X2).outs w2 (d2 + 1 - w2) ∧
    (gEngine.port S1 X1).outs w1 (d1 + 1 - w1) = F ds len ((gEngine.port S1 X1).ins w1 (d1 + 1 - w1)) ∧
    gNrm (S1 (d1 + 1)) = gNrm (S2 (d2 + 1)) :=
  w_request2 gEngine gEngine_ok S1 S2 X1 X2 hS1 hS2 w1 d1 w2 d2 F ds len ok1 ok2
    (fun _ _ _ => trivial) (fun _ _ _ => trivial) hw1 hw2 hL1 hL2 heq

end Sparkle.IP.PQC.Proof.WsgnWin
#print axioms Sparkle.IP.PQC.Proof.WsgnWin.g_dSrc
#print axioms Sparkle.IP.PQC.Proof.WsgnWin.g_wait_step
#print axioms Sparkle.IP.PQC.Proof.WsgnWin.g_U
#print axioms Sparkle.IP.PQC.Proof.WsgnWin.g_S
#print axioms Sparkle.IP.PQC.Proof.WsgnWin.g_V
#print axioms Sparkle.IP.PQC.Proof.WsgnWin.g_N
#print axioms Sparkle.IP.PQC.Proof.WsgnWin.g_settle_congr
#print axioms Sparkle.IP.PQC.Proof.WsgnWin.g_settle_idem
#print axioms Sparkle.IP.PQC.Proof.WsgnWin.g_off_port
#print axioms Sparkle.IP.PQC.Proof.WsgnWin.g_lat_step
#print axioms Sparkle.IP.PQC.Proof.WsgnWin.gEngine_ok
#print axioms Sparkle.IP.PQC.Proof.WsgnWin.g_request2
