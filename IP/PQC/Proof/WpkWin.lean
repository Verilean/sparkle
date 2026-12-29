/-
  IP.PQC.Proof.WpkWin — the request window of the WOTS public-key unit (client 5 of the top, inside the HT layer),
  keygen-like (notes section 15.10, plan item 1). Written as IP/PQC/Proof/WsgnWin.lean; the difference is that the
  public-key hash (kind `PKH`) reads the chain memory (its third segment: 800 bytes from address 0, source 0) through
  the read latch `DmemByte` with the `freshR` bubble, like keygen's scratch reads.

  The relation `pNrm` keeps every register, the adapter and both memories, and ignores exactly:
  * `sDataR` while no write is pending (`sWenR` low): read only as the chain-memory write data under `sWenR`;
    restored before use (a step that sets `sWenR` loads it from that output byte, which both runs share);
  * the chain-memory read latch `DmemByte` and the P || S read latch `DpsMem`. They are consumed only by the offered
    byte (and `DmemByte` by the copy, not a hash). `PLat` (carried while no output byte has come): `DpsMem` is the
    P || S word at the current P || S address, no write is pending, and when `freshR` is set and the source is the
    chain memory, `DmemByte` is the chain-memory word at `addrR`. `p_lat_step`: every waiting step without an output
    byte keeps it (the chain memory is not written then; an accept from the chain memory clears `freshR`: the bubble);
    `p_off_port`: at an accept (`inValid`, so `freshR` or a non-memory source) the offered byte is `pOffer` of the state.
  `settle` commits the lazy write and sets `freshR`. The waiting predicate `pWait`: a W state, the operation running,
  no launch pulse, a hash kind, no done pulse. `pEngine_ok` instantiates the abstract window (ReqWindow.lean);
  `p_request2`: two traces of the unit (any inputs) whose windows satisfy `ClientOK` (same `F`, `ds`, `len`) and start
  in waiting states with `PLat`, equal up to `pNrm`, accept the same pairs, receive the same bytes and end equal up to
  `pNrm`.
-/
import IP.PQC.Proof.ReqWindow
import IP.PQC.Proof.LayerInv

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Sparkle.IP.PQC.Proof.WpkWin

open Sparkle.Core
open Sparkle.IP.PQC.Proof.WpkLink Sparkle.IP.PQC.Proof.WpkSplit Sparkle.IP.PQC.Proof.LayerPhi
open Sparkle.IP.PQC.Proof.LayerInv (kIsW k_w_step k_w_noidle)
open Sparkle.IP.PQC.Proof.DigestStep (vmux band_def bor_def bnot_def)
open scoped Sparkle.IP.PQC.Proof.DigestStep
open Sparkle.IP.PQC.Proof.SpArbiterBridge (clNext)
open Sparkle.IP.PQC.Proof.ReqWindow
open Sparkle.IP.PQC.Proof.ClientContract

/-- The registers with `sDataR` cleared while no write is pending. -/
def pNrmL (s : WPSt) : HList WpkStep.wpS :=
  (wpr_stR s, wpr_launchR s, wpr_opRunR s, wpr_freshR s, wpr_kindR s, wpr_segR s, wpr_srcR s, wpr_addrR s, wpr_remR s,
   wpr_curR s, wpr_adrsSh s, wpr_layerR s, wpr_treeR s, wpr_leafR s, wpr_typeR s, wpr_w2R s, wpr_hR s, wpr_ptrR s,
   wpr_wptrR s, wpr_sWenR s, (if wpr_sWenR s then wpr_sDataR s else 0#8), wpr_doneR s, wpr_wpR s,
   wpr_pPR s, wpr_pSR s, ())

/-- The relation's normal form (see the header). -/
def pNrm (s : WPSt) : WPSt := ⟨pNrmL s, s.C, s.MmemByte, s.MpsMem, 0#8, 0#8⟩

/-- The pending write committed, `freshR` set. -/
def pSettleL (s : WPSt) : HList WpkStep.wpS :=
  (wpr_stR s, wpr_launchR s, wpr_opRunR s, true, wpr_kindR s, wpr_segR s, wpr_srcR s, wpr_addrR s, wpr_remR s,
   wpr_curR s, wpr_adrsSh s, wpr_layerR s, wpr_treeR s, wpr_leafR s, wpr_typeR s, wpr_w2R s, wpr_hR s, wpr_ptrR s,
   (if wpr_sWenR s then wpr_wptrR s + 1#10 else wpr_wptrR s), false, wpr_sDataR s, wpr_doneR s, wpr_wpR s,
   wpr_pPR s, wpr_pSR s, ())

def pSettle (s : WPSt) : WPSt :=
  ⟨pSettleL s, s.C, fun a => if wpr_sWenR s && a == wpr_wptrR s then wpr_sDataR s else s.MmemByte a, s.MpsMem,
   s.DmemByte, s.DpsMem⟩

/-- A hash of the public-key unit waits on the sponge. -/
def pWait (s : WPSt) : Prop :=
  kIsW s ∧ wpr_opRunR s = true ∧ wpr_launchR s = false ∧ wpl_isHash s = true ∧
    wpr_doneR s = false

/-- The P || S address the offered byte reads for segments 3 / 4. -/
def pPsAddr (s : WPSt) : BitVec 7 :=
  vmux (wpr_srcR s == 3#3) ((0#2 : BitVec 2) ++ wpr_pPR s) (((0#2 : BitVec 2) ++ wpr_pSR s) + 20#7)

/-- The P || S read latch holds the word at the current P || S address. -/
def PLat (s : WPSt) : Prop :=
  s.DpsMem = s.MpsMem (pPsAddr s) ∧ wpr_sWenR s = false ∧
    (wpr_freshR s = true → wpr_srcR s = 0#3 → s.DmemByte = s.MmemByte (wpr_addrR s))

/-- The canonical offered pair: the P || S word read from the memory. -/
def pOffer (s : WPSt) : BitVec 8 × Bool :=
  (vmux (wpr_srcR s == 0#3) (s.MmemByte (wpr_addrR s)) (vmux (wpr_srcR s == 1#3) ((wpr_curR s).extractLsb' 152 8)
    (vmux (wpr_srcR s == 2#3) ((wpr_adrsSh s).extractLsb' 168 8) (s.MpsMem (pPsAddr s)))), wpl_inLastS s)

/-- Canonical port inputs. -/
def pX (r ov : Bool) (b : BitVec 8) (dn : Bool) : WPInV :=
  ⟨false, false, 0#8, 0#8, 0#64, 0#32, r, ov, b, dn⟩
def pAccX : WPInV := pX true false 0#8 false
def pOutX (b : BitVec 8) : WPInV := pX false true b false
def pOutDoneX (b : BitVec 8) : WPInV := pX false true b true

theorem clNext_quiet (c : HList Sparkle.IP.PQC.Proof.SpArbiterBridge.CS) (ds : BitVec 8) (l : BitVec 16) :
    clNext c false ds l false = c := by
  obtain ⟨a, b, d, ⟨⟩⟩ := c; rfl

theorem p_wait_hash {s : WPSt} (h : pWait s) : wpl_kCOPY s = false ∧ wpl_kWR s = false := by
  have := h.2.2.2.1
  simp only [wpl_isHash, band_def, bnot_def, Bool.and_eq_true, Bool.not_eq_true'] at this; exact this

theorem p_wait_step (s : WPSt) (x : WPInV) (hw : pWait s) (hdn : x.dn = false) : pWait (wpP s x) := by
  obtain ⟨hW, hop, hla, hh, hd⟩ := hw
  obtain ⟨hk, hl, hst⟩ := k_w_step s x hW
  have hod : wpl_opDone s x = false := by simp [wpl_opDone, vmux, hh, hdn]
  have hW' : kIsW (wpP s x) := by unfold kIsW; show _ ; rw [show wpr_stR (wpP s x) = wpn_stR s x from rfl, hst hod]; exact hW
  refine ⟨hW', ?_, hl, ?_, ?_⟩
  · show wpn_opRunR s x = true
    simp [wpn_opRunR, vmux, hla, hod, hop]
  · rw [k_isHash_of_kind s x hk, hh]
  · show wpn_doneR s x = false
    unfold kIsW at hW
    rcases hW with h|h|h|h|h <;> simp [wpn_doneR, wpl_isFE, h]
where
  k_isHash_of_kind := Sparkle.IP.PQC.Proof.LayerInv.k_isHash_of_kind

theorem pwait_settle (s : WPSt) : pWait (pSettle s) ↔ pWait s := Iff.rfl

/-- `pNrm` of two states from their parts. -/
theorem pnrm_eq {a b : WPSt} (h1 : pNrmL a = pNrmL b) (h2 : a.C = b.C) (h3 : a.MmemByte = b.MmemByte)
    (h4 : a.MpsMem = b.MpsMem) : pNrm a = pNrm b := by
  unfold pNrm; rw [h1, h2, h3, h4]

theorem pnrm_L {a b : WPSt} (h : pNrm a = pNrm b) : pNrmL a = pNrmL b := by
  have := congrArg WPSt.L h; exact this

theorem p_notidle {s : WPSt} (h : pWait s) : wpl_isIDLE s = false ∧ wpl_isSEC_L s = false ∧ wpl_isSEC_D s = false := by
  rcases h.1 with h|h|h|h|h <;> simp [wpl_isIDLE, wpl_isSEC_L, wpl_isSEC_D, h]

theorem p_wrA {s : WPSt} (h : pWait s) : wpl_wrActive s = false := by
  simp [wpl_wrActive, (p_wait_hash h).2]

theorem p_copy {s : WPSt} (h : pWait s) (x : WPInV) : wpl_copyCur s x = false := by
  simp [wpl_copyCur, (p_wait_hash h).1]

theorem p_accM {s : WPSt} (h : pWait s) (x : WPInV) : wpl_accM s x = wpl_acceptHash s x := by
  simp [wpl_accM, wpl_acceptHash, wpl_inValidS, band_def]

theorem p_accept {s : WPSt} (h : pWait s) (x : WPInV) : wpl_accept s x = wpl_acceptHash s x := by
  simp [wpl_accept, vmux, h.2.2.2.1]

@[simp] theorem pn_stR (s : WPSt) : wpr_stR (pNrm s) = wpr_stR s := rfl
@[simp] theorem ps_stR (s : WPSt) : wpr_stR (pSettle s) = wpr_stR s := rfl
@[simp] theorem pn_launchR (s : WPSt) : wpr_launchR (pNrm s) = wpr_launchR s := rfl
@[simp] theorem ps_launchR (s : WPSt) : wpr_launchR (pSettle s) = wpr_launchR s := rfl
@[simp] theorem pn_opRunR (s : WPSt) : wpr_opRunR (pNrm s) = wpr_opRunR s := rfl
@[simp] theorem ps_opRunR (s : WPSt) : wpr_opRunR (pSettle s) = wpr_opRunR s := rfl
@[simp] theorem pn_freshR (s : WPSt) : wpr_freshR (pNrm s) = wpr_freshR s := rfl
@[simp] theorem ps_freshR (s : WPSt) : wpr_freshR (pSettle s) = true := rfl
@[simp] theorem pn_kindR (s : WPSt) : wpr_kindR (pNrm s) = wpr_kindR s := rfl
@[simp] theorem ps_kindR (s : WPSt) : wpr_kindR (pSettle s) = wpr_kindR s := rfl
@[simp] theorem pn_segR (s : WPSt) : wpr_segR (pNrm s) = wpr_segR s := rfl
@[simp] theorem ps_segR (s : WPSt) : wpr_segR (pSettle s) = wpr_segR s := rfl
@[simp] theorem pn_srcR (s : WPSt) : wpr_srcR (pNrm s) = wpr_srcR s := rfl
@[simp] theorem ps_srcR (s : WPSt) : wpr_srcR (pSettle s) = wpr_srcR s := rfl
@[simp] theorem pn_addrR (s : WPSt) : wpr_addrR (pNrm s) = wpr_addrR s := rfl
@[simp] theorem ps_addrR (s : WPSt) : wpr_addrR (pSettle s) = wpr_addrR s := rfl
@[simp] theorem pn_remR (s : WPSt) : wpr_remR (pNrm s) = wpr_remR s := rfl
@[simp] theorem ps_remR (s : WPSt) : wpr_remR (pSettle s) = wpr_remR s := rfl
@[simp] theorem pn_curR (s : WPSt) : wpr_curR (pNrm s) = wpr_curR s := rfl
@[simp] theorem ps_curR (s : WPSt) : wpr_curR (pSettle s) = wpr_curR s := rfl
@[simp] theorem pn_adrsSh (s : WPSt) : wpr_adrsSh (pNrm s) = wpr_adrsSh s := rfl
@[simp] theorem ps_adrsSh (s : WPSt) : wpr_adrsSh (pSettle s) = wpr_adrsSh s := rfl
@[simp] theorem pn_layerR (s : WPSt) : wpr_layerR (pNrm s) = wpr_layerR s := rfl
@[simp] theorem ps_layerR (s : WPSt) : wpr_layerR (pSettle s) = wpr_layerR s := rfl
@[simp] theorem pn_treeR (s : WPSt) : wpr_treeR (pNrm s) = wpr_treeR s := rfl
@[simp] theorem ps_treeR (s : WPSt) : wpr_treeR (pSettle s) = wpr_treeR s := rfl
@[simp] theorem pn_leafR (s : WPSt) : wpr_leafR (pNrm s) = wpr_leafR s := rfl
@[simp] theorem ps_leafR (s : WPSt) : wpr_leafR (pSettle s) = wpr_leafR s := rfl
@[simp] theorem pn_typeR (s : WPSt) : wpr_typeR (pNrm s) = wpr_typeR s := rfl
@[simp] theorem ps_typeR (s : WPSt) : wpr_typeR (pSettle s) = wpr_typeR s := rfl
@[simp] theorem pn_w2R (s : WPSt) : wpr_w2R (pNrm s) = wpr_w2R s := rfl
@[simp] theorem ps_w2R (s : WPSt) : wpr_w2R (pSettle s) = wpr_w2R s := rfl
@[simp] theorem pn_hR (s : WPSt) : wpr_hR (pNrm s) = wpr_hR s := rfl
@[simp] theorem ps_hR (s : WPSt) : wpr_hR (pSettle s) = wpr_hR s := rfl
@[simp] theorem pn_ptrR (s : WPSt) : wpr_ptrR (pNrm s) = wpr_ptrR s := rfl
@[simp] theorem ps_ptrR (s : WPSt) : wpr_ptrR (pSettle s) = wpr_ptrR s := rfl
@[simp] theorem pn_wptrR (s : WPSt) : wpr_wptrR (pNrm s) = wpr_wptrR s := rfl
@[simp] theorem ps_wptrR (s : WPSt) : wpr_wptrR (pSettle s) = (if wpr_sWenR s then wpr_wptrR s + 1#10 else wpr_wptrR s) := rfl
@[simp] theorem pn_sWenR (s : WPSt) : wpr_sWenR (pNrm s) = wpr_sWenR s := rfl
@[simp] theorem ps_sWenR (s : WPSt) : wpr_sWenR (pSettle s) = false := rfl
@[simp] theorem pn_sDataR (s : WPSt) : wpr_sDataR (pNrm s) = (if wpr_sWenR s then wpr_sDataR s else 0#8) := rfl
@[simp] theorem ps_sDataR (s : WPSt) : wpr_sDataR (pSettle s) = wpr_sDataR s := rfl
@[simp] theorem pn_doneR (s : WPSt) : wpr_doneR (pNrm s) = wpr_doneR s := rfl
@[simp] theorem ps_doneR (s : WPSt) : wpr_doneR (pSettle s) = wpr_doneR s := rfl
@[simp] theorem pn_wpR (s : WPSt) : wpr_wpR (pNrm s) = wpr_wpR s := rfl
@[simp] theorem ps_wpR (s : WPSt) : wpr_wpR (pSettle s) = wpr_wpR s := rfl
@[simp] theorem pn_pPR (s : WPSt) : wpr_pPR (pNrm s) = wpr_pPR s := rfl
@[simp] theorem ps_pPR (s : WPSt) : wpr_pPR (pSettle s) = wpr_pPR s := rfl
@[simp] theorem pn_pSR (s : WPSt) : wpr_pSR (pNrm s) = wpr_pSR s := rfl
@[simp] theorem ps_pSR (s : WPSt) : wpr_pSR (pSettle s) = wpr_pSR s := rfl
@[simp] theorem pn_Dm (s : WPSt) : (pNrm s).DmemByte = 0#8 := rfl
@[simp] theorem pn_Dp (s : WPSt) : (pNrm s).DpsMem = 0#8 := rfl
@[simp] theorem ps_Dm (s : WPSt) : (pSettle s).DmemByte = s.DmemByte := rfl
@[simp] theorem ps_Dp (s : WPSt) : (pSettle s).DpsMem = s.DpsMem := rfl

@[simp] theorem pp_stR (s : WPSt) (x : WPInV) : wpr_stR (wpP s x) = wpn_stR s x := rfl
@[simp] theorem pp_launchR (s : WPSt) (x : WPInV) : wpr_launchR (wpP s x) = wpn_launchR s x := rfl
@[simp] theorem pp_opRunR (s : WPSt) (x : WPInV) : wpr_opRunR (wpP s x) = wpn_opRunR s x := rfl
@[simp] theorem pp_freshR (s : WPSt) (x : WPInV) : wpr_freshR (wpP s x) = wpn_freshR s x := rfl
@[simp] theorem pp_kindR (s : WPSt) (x : WPInV) : wpr_kindR (wpP s x) = wpn_kindR s x := rfl
@[simp] theorem pp_segR (s : WPSt) (x : WPInV) : wpr_segR (wpP s x) = wpn_segR s x := rfl
@[simp] theorem pp_srcR (s : WPSt) (x : WPInV) : wpr_srcR (wpP s x) = wpn_srcR s x := rfl
@[simp] theorem pp_addrR (s : WPSt) (x : WPInV) : wpr_addrR (wpP s x) = wpn_addrR s x := rfl
@[simp] theorem pp_remR (s : WPSt) (x : WPInV) : wpr_remR (wpP s x) = wpn_remR s x := rfl
@[simp] theorem pp_curR (s : WPSt) (x : WPInV) : wpr_curR (wpP s x) = wpn_curR s x := rfl
@[simp] theorem pp_adrsSh (s : WPSt) (x : WPInV) : wpr_adrsSh (wpP s x) = wpn_adrsSh s x := rfl
@[simp] theorem pp_layerR (s : WPSt) (x : WPInV) : wpr_layerR (wpP s x) = wpn_layerR s x := rfl
@[simp] theorem pp_treeR (s : WPSt) (x : WPInV) : wpr_treeR (wpP s x) = wpn_treeR s x := rfl
@[simp] theorem pp_leafR (s : WPSt) (x : WPInV) : wpr_leafR (wpP s x) = wpn_leafR s x := rfl
@[simp] theorem pp_typeR (s : WPSt) (x : WPInV) : wpr_typeR (wpP s x) = wpn_typeR s x := rfl
@[simp] theorem pp_w2R (s : WPSt) (x : WPInV) : wpr_w2R (wpP s x) = wpn_w2R s x := rfl
@[simp] theorem pp_hR (s : WPSt) (x : WPInV) : wpr_hR (wpP s x) = wpn_hR s x := rfl
@[simp] theorem pp_ptrR (s : WPSt) (x : WPInV) : wpr_ptrR (wpP s x) = wpn_ptrR s x := rfl
@[simp] theorem pp_wptrR (s : WPSt) (x : WPInV) : wpr_wptrR (wpP s x) = wpn_wptrR s x := rfl
@[simp] theorem pp_sWenR (s : WPSt) (x : WPInV) : wpr_sWenR (wpP s x) = wpn_sWenR s x := rfl
@[simp] theorem pp_sDataR (s : WPSt) (x : WPInV) : wpr_sDataR (wpP s x) = wpn_sDataR s x := rfl
@[simp] theorem pp_doneR (s : WPSt) (x : WPInV) : wpr_doneR (wpP s x) = wpn_doneR s x := rfl
@[simp] theorem pp_wpR (s : WPSt) (x : WPInV) : wpr_wpR (wpP s x) = wpn_wpR s x := rfl
@[simp] theorem pp_pPR (s : WPSt) (x : WPInV) : wpr_pPR (wpP s x) = wpn_pPR s x := rfl
@[simp] theorem pp_pSR (s : WPSt) (x : WPInV) : wpr_pSR (wpP s x) = wpn_pSR s x := rfl

set_option maxHeartbeats 16000000 in
/-- (U) In a waiting state the step does not read what `pNrm` clears. -/
theorem p_U (s : WPSt) (x : WPInV) (hw : pWait s) : pNrm (wpP s x) = pNrm (wpP (pNrm s) x) := by
  have hwn : pWait (pNrm s) := hw
  have hc := p_copy hw x
  have hc' := p_copy hwn x
  have hA := p_wrA hw
  apply pnrm_eq
  · show pNrmL (wpP s x) = pNrmL (wpP (pNrm s) x)
    have e : wpn_curR s x = wpn_curR (pNrm s) x := by
      simp only [wpn_curR, hc, hc', vmux, Bool.false_eq_true, ite_false]; rfl
    simp only [pNrmL, pp_stR, pp_launchR, pp_opRunR, pp_freshR, pp_kindR, pp_segR, pp_srcR, pp_addrR, pp_remR, pp_curR, pp_adrsSh, pp_layerR, pp_treeR, pp_leafR, pp_typeR, pp_w2R, pp_hR, pp_ptrR, pp_wptrR, pp_sWenR, pp_sDataR, pp_doneR, pp_wpR, pp_pPR, pp_pSR]
    rw [e]
    rfl
  · rfl
  · funext a
    show (if wpl_wEn s && a == wpr_wptrR s then wpl_wData s else s.MmemByte a) =
      (if wpl_wEn (pNrm s) && a == wpr_wptrR (pNrm s) then wpl_wData (pNrm s) else s.MmemByte a)
    have hA' : wpl_wrActive (pNrm s) = false := hA
    simp only [wpl_wEn, wpl_wData, hA, hA', vmux, Bool.or_false]
    cases h : wpr_sWenR s
    · have h' : wpr_sWenR (pNrm s) = false := h
      simp [h, h']
    · simp [pNrm, pNrmL, h]
  · rfl

set_option maxHeartbeats 16000000 in
/-- (S) In a waiting state the step from `settle s` is the step from `s` up to `pNrm`. -/
theorem p_S (s : WPSt) (x : WPInV) (hw : pWait s)
    (hacc : (wpl_inValidS s && x.rdy) = (wpl_inValidS (pSettle s) && x.rdy)) :
    pNrm (wpP s x) = pNrm (wpP (pSettle s) x) := by
  have hws : pWait (pSettle s) := hw
  have ha : wpl_accept (pSettle s) x = wpl_accept s x := by
    rw [p_accept hws, p_accept hw]; simp only [wpl_acceptHash]; exact hacc.symm
  have hm : wpl_accM (pSettle s) x = wpl_accM s x := by
    rw [p_accM hws, p_accM hw]; simp only [wpl_acceptHash]; exact hacc.symm
  have hse : wpl_segEnd (pSettle s) x = wpl_segEnd s x := by simp only [wpl_segEnd, ha]; rfl
  have hsm : wpl_segEndM (pSettle s) x = wpl_segEndM s x := by simp only [wpl_segEndM, hm]; rfl
  have hod : wpl_opDone (pSettle s) x = wpl_opDone s x := by simp only [wpl_opDone, hse]; rfl
  have hA := p_wrA hw
  have hA' : wpl_wrActive (pSettle s) = false := hA
  obtain ⟨hi, hl, hd⟩ := p_notidle hw
  have hl' : wpl_isSEC_L (pSettle s) = false := hl
  have hd' : wpl_isSEC_D (pSettle s) = false := hd
  apply pnrm_eq
  · show pNrmL (wpP s x) = pNrmL (wpP (pSettle s) x)
    have ew : wpn_wptrR s x = wpn_wptrR (pSettle s) x := by
      simp only [wpn_wptrR, wpl_wEn, hA, hA', hl, hl', hd, hd', vmux, Bool.or_false, Bool.false_eq_true, ite_false]
      cases h : wpr_sWenR s <;> simp [pSettle, pSettleL, h]
    simp only [pNrmL, pp_stR, pp_launchR, pp_opRunR, pp_freshR, pp_kindR, pp_segR, pp_srcR, pp_addrR, pp_remR, pp_curR, pp_adrsSh, pp_layerR, pp_treeR, pp_leafR, pp_typeR, pp_w2R, pp_hR, pp_ptrR, pp_wptrR, pp_sWenR, pp_sDataR, pp_doneR, pp_wpR, pp_pPR, pp_pSR]
    simp only [wpn_stR, wpn_opRunR, wpn_freshR, wpn_segR, wpn_srcR, wpn_addrR, wpn_remR, wpn_curR, wpn_adrsSh, wpl_copyCur, wpl_rotCur, wpl_capCur, wpn_pPR, wpn_pSR, wpl_srcN, wpl_pN, wpl_sN, ha, hm, hse, hsm, hod, ew]
    rfl
  · rfl
  · funext a
    show (if wpl_wEn s && a == wpr_wptrR s then wpl_wData s else s.MmemByte a) =
      (if wpl_wEn (pSettle s) && a == wpr_wptrR (pSettle s) then wpl_wData (pSettle s) else
        (if wpr_sWenR s && a == wpr_wptrR s then wpr_sDataR s else s.MmemByte a))
    simp only [wpl_wEn, wpl_wData, hA, hA', vmux, Bool.or_false]
    simp [pSettle, pSettleL]
  · rfl

set_option maxHeartbeats 16000000 in
/-- (V) In a waiting state the step reads the inputs only through the port events. -/
theorem p_V (r : WPSt) (x y : WPInV) (hw : pWait r) (hr : (wpl_inValidS r && x.rdy) = (wpl_inValidS r && y.rdy))
    (hov : x.ov = y.ov) (hob : x.ov = true → x.ob = y.ob) (hdn : x.dn = y.dn) :
    pNrm (wpP r x) = pNrm (wpP r y) := by
  have ha : wpl_accept r x = wpl_accept r y := by rw [p_accept hw, p_accept hw]; exact hr
  have hm : wpl_accM r x = wpl_accM r y := by rw [p_accM hw, p_accM hw]; exact hr
  have hse : wpl_segEnd r x = wpl_segEnd r y := by simp only [wpl_segEnd, ha]
  have hsm : wpl_segEndM r x = wpl_segEndM r y := by simp only [wpl_segEndM, hm]
  have hod : wpl_opDone r x = wpl_opDone r y := by simp only [wpl_opDone, hse, hdn]
  have hcc : wpl_capCur r x = wpl_capCur r y := by simp only [wpl_capCur, hov]
  have hcs : wpl_capSec r x = wpl_capSec r y := by simp only [wpl_capSec, hov]
  have hcp : wpl_copyCur r x = wpl_copyCur r y := by simp only [wpl_copyCur, ha]
  have hrc : wpl_rotCur r x = wpl_rotCur r y := by simp only [wpl_rotCur, ha]
  have hrp : wpl_rotP r x = wpl_rotP r y := by simp only [wpl_rotP, ha]
  have hrs : wpl_rotS r x = wpl_rotS r y := by simp only [wpl_rotS, ha]
  obtain ⟨hi, hl, hd⟩ := p_notidle hw
  apply pnrm_eq
  · show pNrmL (wpP r x) = pNrmL (wpP r y)
    have eob : wpl_capCur r y = true ∨ wpl_capSec r y = true → x.ob = y.ob := by
      intro h; apply hob
      rcases h with h | h
      · rw [← hcc] at h; simp only [wpl_capCur, band_def, Bool.and_eq_true] at h; exact h.1.1.1
      · rw [← hcs] at h; simp only [wpl_capSec, band_def, Bool.and_eq_true] at h; exact h.1.1
    have ec : wpr_curR (wpP r x) = wpr_curR (wpP r y) := by
      show wpn_curR r x = wpn_curR r y
      simp only [wpn_curR, hcc, hcp, hrc, vmux]
      by_cases h : wpl_capCur r y = true
      · simp only [h, ite_true, eob (Or.inl h)]
      · simp only [h, Bool.false_eq_true, ite_false]
    have ed : (if wpr_sWenR (wpP r x) then wpr_sDataR (wpP r x) else 0#8) =
        (if wpr_sWenR (wpP r y) then wpr_sDataR (wpP r y) else 0#8) := by
      show (if wpn_sWenR r x then wpn_sDataR r x else 0#8) = (if wpn_sWenR r y then wpn_sDataR r y else 0#8)
      simp only [wpn_sWenR, wpn_sDataR, hcs]
      by_cases h : wpl_capSec r y = true
      · simp only [h, ite_true, eob (Or.inr h)]
      · simp only [h, Bool.false_eq_true, ite_false]
    simp only [pNrmL]
    rw [ec, ed]
    simp only [pp_stR, pp_launchR, pp_opRunR, pp_freshR, pp_kindR, pp_segR, pp_srcR, pp_addrR, pp_remR, pp_curR, pp_adrsSh, pp_layerR, pp_treeR, pp_leafR, pp_typeR, pp_w2R, pp_hR, pp_ptrR, pp_wptrR, pp_sWenR, pp_sDataR, pp_doneR, pp_wpR, pp_pPR, pp_pSR]
    simp only [wpn_stR, wpn_opRunR, wpn_freshR, wpn_segR, wpn_srcR, wpn_addrR, wpn_remR, wpn_adrsSh, wpn_layerR, wpn_treeR, wpn_leafR, wpn_sWenR, wpn_wpR, wpn_pPR, wpn_pSR, wpl_srcN, wpl_pN, wpl_sN, ha, hm, hse, hsm, hod, hcs, hi, vmux, band_def, Bool.false_and, Bool.false_eq_true, ite_false]
    rfl
  · show clNext r.C (wpr_launchR r && wpq_isHash r y) (wpq_spDs r y) (wpq_spOutLen r y) x.dn = _
    rw [hdn]; rfl
  · rfl
  · funext a
    show (if wpl_isIDLE r && x.loadEn && a == wpr_wpR r then x.loadData else r.MpsMem a) =
      (if wpl_isIDLE r && y.loadEn && a == wpr_wpR r then y.loadData else r.MpsMem a)
    simp [hi]

set_option maxHeartbeats 16000000 in
/-- (N) No event: the step is `settle` (up to `pNrm`). -/
theorem p_N (s : WPSt) (x : WPInV) (hw : pWait s) (hacc : (wpl_inValidS s && x.rdy) = false)
    (hov : x.ov = false) (hdn : x.dn = false) : pNrm (wpP s x) = pNrm (pSettle s) := by
  have hA : wpl_accept s x = false := by rw [p_accept hw]; exact hacc
  have hM : wpl_accM s x = false := by rw [p_accM hw]; exact hacc
  have hk := p_wait_hash hw
  have hwr := p_wrA hw
  apply pnrm_eq
  · obtain ⟨hW, hop, hla, hh, hd⟩ := hw
    obtain ⟨⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24, a25, ⟨⟩⟩, C, M1, M2, D1, D2⟩ := s
    simp only [wpr_stR, wpr_launchR, wpr_opRunR, wpr_freshR, wpr_kindR, wpr_segR, wpr_srcR, wpr_addrR, wpr_remR, wpr_curR, wpr_adrsSh, wpr_layerR, wpr_treeR, wpr_leafR, wpr_typeR, wpr_w2R, wpr_hR, wpr_ptrR, wpr_wptrR, wpr_sWenR, wpr_sDataR, wpr_doneR, wpr_wpR, wpr_pPR, wpr_pSR] at hop hla hd hk hwr
    subst hop hla hd
    simp only [wpl_kCOPY, wpl_kWR, wpr_kindR] at hk
    unfold kIsW at hW
    simp only [wpr_stR] at hW
    simp only [pNrmL, pSettle, pSettleL, pp_stR, pp_launchR, pp_opRunR, pp_freshR, pp_kindR, pp_segR, pp_srcR, pp_addrR, pp_remR, pp_curR, pp_adrsSh, pp_layerR, pp_treeR, pp_leafR, pp_typeR, pp_w2R, pp_hR, pp_ptrR, pp_wptrR, pp_sWenR, pp_sDataR, pp_doneR, pp_wpR, pp_pPR, pp_pSR, wpn_stR, wpn_launchR, wpn_opRunR, wpn_freshR, wpn_kindR, wpn_segR, wpn_srcR, wpn_addrR, wpn_remR, wpn_curR, wpn_adrsSh, wpn_layerR, wpn_treeR, wpn_leafR, wpn_typeR, wpn_w2R, wpn_hR, wpn_ptrR, wpn_wptrR, wpn_sWenR, wpn_sDataR, wpn_doneR, wpn_wpR, wpn_pPR, wpn_pSR, wpl_isIDLE, wpl_isSEC_L, wpl_isSEC_W, wpl_isSEC_D, wpl_isCC_L, wpl_isCC_W, wpl_isCC_D, wpl_isCH_C, wpl_isCH_W, wpl_isCH_D, wpl_isCW_L, wpl_isCW_W, wpl_isCW_D, wpl_isFE, wpl_kSEC, wpl_kCHAIN, wpl_kCOPY, wpl_kWR, wpl_isHash, wpl_srcMem, wpl_freshEff, wpl_adrsC, wpl_segSel, wpl_desc, wpl_dSrc, wpl_dAddr, wpl_dLen, wpl_lastIdx, wpl_isLastSeg, wpl_wrActive, wpl_wEn, wpl_wData, wpl_segEndM, wpl_srcN, wpl_sN, wpl_pN, wpl_theByte, wpl_inLastS, wpl_spDs, wpl_spOutLen, wpl_segEnd, wpl_opDone, wpl_capCur, wpl_capSec, wpl_copyCur, wpl_rotCur, wpl_rotP, wpl_rotS, wpl_ldP, hA, hM, hov, hdn, wpr_stR, wpr_launchR, wpr_opRunR, wpr_freshR, wpr_kindR, wpr_segR, wpr_srcR, wpr_addrR, wpr_remR, wpr_curR, wpr_adrsSh, wpr_layerR, wpr_treeR, wpr_leafR, wpr_typeR, wpr_w2R, wpr_hR, wpr_ptrR, wpr_wptrR, wpr_sWenR, wpr_sDataR, wpr_doneR, wpr_wpR, wpr_pPR, wpr_pSR, wpl_isPK_L, wpl_isPK_W, wpl_isPK_D, wpl_kPKH]
    rcases hW with h|h|h|h|h <;> subst h <;> simp [vmux, hk, hwr]
  · show clNext s.C (wpr_launchR s && wpl_isHash s) (wpl_spDs s) (wpl_spOutLen s) x.dn = s.C
    rw [hw.2.2.1, hdn]; exact clNext_quiet _ _ _
  · funext a
    show (if wpl_wEn s && a == wpr_wptrR s then wpl_wData s else s.MmemByte a) =
      (if wpr_sWenR s && a == wpr_wptrR s then wpr_sDataR s else s.MmemByte a)
    simp only [wpl_wEn, wpl_wData, hwr, vmux, bor_def, Bool.or_false, Bool.false_eq_true, ite_false]
  · funext a
    show (if wpl_isIDLE s && x.loadEn && a == wpr_wpR s then x.loadData else s.MpsMem a) = s.MpsMem a
    simp [(p_notidle hw).1]

theorem p_settle_congr (s s' : WPSt) (h : pNrm s = pNrm s') : pNrm (pSettle s) = pNrm (pSettle s') := by
  have hL := pnrm_L h
  have hC : s.C = s'.C := by have := congrArg WPSt.C h; exact this
  have hM : s.MmemByte = s'.MmemByte := by have := congrArg WPSt.MmemByte h; exact this
  have hP : s.MpsMem = s'.MpsMem := by have := congrArg WPSt.MpsMem h; exact this
  simp only [pNrmL, Prod.mk.injEq] at hL
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, e16, e17, e18, e19, e20, e21, e22, e23, e24, e25, -⟩ := hL
  apply pnrm_eq
  · simp only [pNrmL, ps_stR, ps_launchR, ps_opRunR, ps_freshR, ps_kindR, ps_segR, ps_srcR, ps_addrR, ps_remR, ps_curR, ps_adrsSh, ps_layerR, ps_treeR, ps_leafR, ps_typeR, ps_w2R, ps_hR, ps_ptrR, ps_wptrR, ps_sWenR, ps_sDataR, ps_doneR, ps_wpR, ps_pPR, ps_pSR, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, e16, e17, e18, e19, e20, e22, e23, e24, e25]
    simp only [Bool.false_eq_true, ite_false]
  · exact hC
  · funext a
    show (if wpr_sWenR s && a == wpr_wptrR s then wpr_sDataR s else s.MmemByte a) =
      (if wpr_sWenR s' && a == wpr_wptrR s' then wpr_sDataR s' else s'.MmemByte a)
    rw [← e20, ← e19, hM]
    cases hs : wpr_sWenR s
    · rfl
    · have := e21; rw [hs, ← e20, hs] at this; simp only [ite_true] at this; rw [this]
  · exact hP

theorem p_settle_idem (s : WPSt) : pNrm (pSettle (pSettle s)) = pNrm (pSettle s) := by
  apply pnrm_eq
  · simp only [pNrmL, ps_stR, ps_launchR, ps_opRunR, ps_freshR, ps_kindR, ps_segR, ps_srcR, ps_addrR, ps_remR, ps_curR, ps_adrsSh, ps_layerR, ps_treeR, ps_leafR, ps_typeR, ps_w2R, ps_hR, ps_ptrR, ps_wptrR, ps_sWenR, ps_sDataR, ps_doneR, ps_wpR, ps_pPR, ps_pSR, Bool.false_eq_true, ite_false]
  · rfl
  · funext a
    show (if wpr_sWenR (pSettle s) && a == wpr_wptrR (pSettle s) then wpr_sDataR (pSettle s) else
      (pSettle s).MmemByte a) = (pSettle s).MmemByte a
    simp
  · rfl

theorem p_cOffer_nrm (s s' : WPSt) (h : pNrm s = pNrm s') : pOffer s = pOffer s' := by
  show pOffer (pNrm s) = pOffer (pNrm s')
  rw [h]

/-- At an accept the offered pair is the canonical one (`PLat`: the P || S latch is restored). -/
theorem p_off_port (s : WPSt) (hw : pWait s) (hL : PLat s) (hv : wpl_inValidS s = true) :
    (wpl_theByte s, wpl_inLastS s) = pOffer (pSettle s) := by
  obtain ⟨hP, hsw, hD⟩ := hL
  have hM : (pSettle s).MmemByte = s.MmemByte := by
    funext a; show (if wpr_sWenR s && a == wpr_wptrR s then wpr_sDataR s else s.MmemByte a) = _; simp [hsw]
  show _ = (vmux (wpr_srcR s == 0#3) ((pSettle s).MmemByte (wpr_addrR s)) (vmux (wpr_srcR s == 1#3)
    ((wpr_curR s).extractLsb' 152 8) (vmux (wpr_srcR s == 2#3) ((wpr_adrsSh s).extractLsb' 168 8)
    (s.MpsMem (pPsAddr s)))), wpl_inLastS s)
  rw [hM]
  by_cases h0 : wpr_srcR s = 0#3
  · have hf : wpr_freshR s = true := by
      simp only [wpl_inValidS, wpl_freshEff, wpl_srcMem, h0, band_def, bor_def, bnot_def, Bool.and_eq_true] at hv
      simpa using hv.2
    simp only [wpl_theByte, vmux, h0, beq_self_eq_true, ite_true, hD hf h0]
  · have h0' : (wpr_srcR s == 0#3) = false := by simpa using h0
    simp only [wpl_theByte, vmux, h0', Bool.false_eq_true, ite_false, ite_self, hP]

/-- `PLat` holds after every step of a waiting state (the P || S memory is written only while idle, and the latch
    reads the next address). -/
theorem p_lat_step (s : WPSt) (x : WPInV) (hw : pWait s) (hL : PLat s) (hov : x.ov = false) : PLat (wpP s x) := by
  have hseg : wpl_segEndM s x = wpl_segEnd s x := by
    simp only [wpl_segEndM, wpl_segEnd, p_accept hw, p_accM hw]
  have hi := (p_notidle hw).1
  have hwr := p_wrA hw
  have hwe : wpl_wEn s = false := by simp [wpl_wEn, hL.2.1, hwr]
  refine ⟨?_, ?_, ?_⟩
  · show s.MpsMem (wpp_psMem_ra s x) =
      (if wpl_isIDLE s && x.loadEn && pPsAddr (wpP s x) == wpr_wpR s then x.loadData else s.MpsMem (pPsAddr (wpP s x)))
    simp only [hi, Bool.false_and, Bool.false_eq_true, ite_false]
    congr 1
    simp only [wpp_psMem_ra, pPsAddr, pp_srcR, pp_pPR, pp_pSR, wpn_srcR, wpn_pPR, wpn_pSR, wpl_srcN, hseg]
  · show wpl_capSec s x = false
    simp [wpl_capSec, hov]
  · intro hf _
    show s.MmemByte (wpp_memByte_ra s x) =
      (if wpl_wEn s && wpr_addrR (wpP s x) == wpr_wptrR s then wpl_wData s else s.MmemByte (wpr_addrR (wpP s x)))
    simp only [hwe, Bool.false_and, Bool.false_eq_true, ite_false]
    congr 1
    have hla : wpr_launchR s = false := hw.2.2.1
    have hf' : wpn_freshR s x = true := hf
    show wpr_addrR s = wpn_addrR s x
    cases ha : wpl_accept s x
    · have hse : wpl_segEnd s x = false := by simp [wpl_segEnd, ha]
      simp [wpn_addrR, vmux, hla, hse, ha]
    · simp only [wpn_freshR, hla, ha, bor_def, band_def, bnot_def, Bool.false_or, Bool.true_and,
        Bool.not_eq_true', Bool.or_eq_false_iff] at hf'
      simp [wpn_addrR, vmux, hla, hf'.1, hf'.2, ha]

/-- The public-key unit as an abstract engine (see the header). -/
def pEngine : Engine WPSt WPInV where
  P := wpP
  nrm := pNrm
  settle := pSettle
  Wait := pWait
  Inv := fun _ => True
  Aux := PLat
  inV := wpl_inValidS
  offer := fun s => (wpl_theByte s, wpl_inLastS s)
  cOffer := pOffer
  rdy := WPInV.rdy
  ov := WPInV.ov
  ob := WPInV.ob
  dn := WPInV.dn
  accX := pAccX
  outX := pOutX
  outDoneX := pOutDoneX

theorem p_inV_settle (s : WPSt) (hv : wpl_inValidS s = true) : wpl_inValidS (pSettle s) = true := by
  simp only [wpl_inValidS, wpl_freshEff, band_def, bor_def, Bool.and_eq_true] at hv ⊢
  exact ⟨hv.1, by simp⟩

theorem pEngine_ok : EngineOK pEngine where
  wait_step := fun s x hw hd => p_wait_step s x hw hd
  wait_settle := fun s h => h
  settle_congr := p_settle_congr
  settle_idem := p_settle_idem
  congr := fun s s' y hw h => by
    have hw' : pWait s' := by
      have e : pWait (pNrm s) := hw
      have e' : pNrm s = pNrm s' := h
      rw [e'] at e; exact e
    show pNrm (wpP s y) = pNrm (wpP s' y)
    have e' : pNrm s = pNrm s' := h
    rw [p_U s y hw, e', ← p_U s' y hw']
  noev := fun s x hw ha ho hd => p_N s x hw ha ho hd
  acc := fun s x hw hv hr ho hd => by
    simp only [pEngine] at hw hv hr ho hd
    show pNrm (wpP s x) = pNrm (wpP (pSettle s) pAccX)
    have hv' := p_inV_settle s hv
    rw [p_S s x hw (by rw [hv, hv'])]
    exact p_V _ x pAccX hw (by simp [pAccX, pX, hr, hv']) (by simp [pAccX, pX, ho])
      (fun h => absurd h (by simp [ho])) (by simp [pAccX, pX, hd])
  out := fun s x hw ha ho hd => by
    simp only [pEngine] at hw ha ho hd
    show pNrm (wpP s x) = pNrm (wpP (pSettle s) (pOutX x.ob))
    rw [p_V s x (pOutX x.ob) hw (by simp [pOutX, pX, ha]) (by simp [pOutX, pX, ho]) (fun _ => rfl)
      (by simp [pOutX, pX, hd])]
    exact p_S s _ hw (by simp [pOutX, pX])
  outdone := fun s x hw ha ho hd => by
    simp only [pEngine] at hw ha ho hd
    show pNrm (wpP s x) = pNrm (wpP (pSettle s) (pOutDoneX x.ob))
    rw [p_V s x (pOutDoneX x.ob) hw (by simp [pOutDoneX, pX, ha]) (by simp [pOutDoneX, pX, ho]) (fun _ => rfl)
      (by simp [pOutDoneX, pX, hd])]
    exact p_S s _ hw (by simp [pOutDoneX, pX])
  accX_dn := rfl
  outX_dn := fun _ => rfl
  off_port := fun s _ hw hL hv => p_off_port s hw hL hv
  cOffer_nrm := fun s s' _ h => p_cOffer_nrm s s' h
  aux_step := fun s x _ hw hL ho _ => p_lat_step s x hw hL ho

/-- TWO ENVIRONMENTS, ONE PUBLIC-KEY-UNIT HASH: two traces of the WOTS public-key unit (any inputs) whose windows `w .. d`
    satisfy `ClientOK` (same `F`, `ds`, `len`) and start in waiting states with `PLat`, equal up to `pNrm`, accept the
    same pairs, receive the same bytes (`F ds len ins`) and are equal up to `pNrm` after their `done`. -/
theorem p_request2 (S1 S2 : Nat → WPSt) (X1 X2 : Nat → WPInV) (hS1 : ∀ t, S1 (t + 1) = wpP (S1 t) (X1 t))
    (hS2 : ∀ t, S2 (t + 1) = wpP (S2 t) (X2 t)) (w1 d1 w2 d2 : Nat)
    (F : BitVec 8 → BitVec 16 → List (BitVec 8 × Bool) → List (BitVec 8)) (ds : BitVec 8) (len : BitVec 16)
    (ok1 : ClientOK (pEngine.port S1 X1) F ds len w1 d1) (ok2 : ClientOK (pEngine.port S2 X2) F ds len w2 d2)
    (hw1 : pWait (S1 w1)) (hw2 : pWait (S2 w2)) (hL1 : PLat (S1 w1)) (hL2 : PLat (S2 w2))
    (heq : pNrm (S1 w1) = pNrm (S2 w2)) :
    (pEngine.port S1 X1).ins w1 (d1 + 1 - w1) = (pEngine.port S2 X2).ins w2 (d2 + 1 - w2) ∧
    (pEngine.port S1 X1).outs w1 (d1 + 1 - w1) = (pEngine.port S2 X2).outs w2 (d2 + 1 - w2) ∧
    (pEngine.port S1 X1).outs w1 (d1 + 1 - w1) = F ds len ((pEngine.port S1 X1).ins w1 (d1 + 1 - w1)) ∧
    pNrm (S1 (d1 + 1)) = pNrm (S2 (d2 + 1)) :=
  w_request2 pEngine pEngine_ok S1 S2 X1 X2 hS1 hS2 w1 d1 w2 d2 F ds len ok1 ok2
    (fun _ _ _ => trivial) (fun _ _ _ => trivial) hw1 hw2 hL1 hL2 heq

end Sparkle.IP.PQC.Proof.WpkWin
#print axioms Sparkle.IP.PQC.Proof.WpkWin.p_wait_step
#print axioms Sparkle.IP.PQC.Proof.WpkWin.p_U
#print axioms Sparkle.IP.PQC.Proof.WpkWin.p_S
#print axioms Sparkle.IP.PQC.Proof.WpkWin.p_V
#print axioms Sparkle.IP.PQC.Proof.WpkWin.p_N
#print axioms Sparkle.IP.PQC.Proof.WpkWin.p_settle_congr
#print axioms Sparkle.IP.PQC.Proof.WpkWin.p_settle_idem
#print axioms Sparkle.IP.PQC.Proof.WpkWin.p_off_port
#print axioms Sparkle.IP.PQC.Proof.WpkWin.p_lat_step
#print axioms Sparkle.IP.PQC.Proof.WpkWin.pEngine_ok
#print axioms Sparkle.IP.PQC.Proof.WpkWin.p_request2
