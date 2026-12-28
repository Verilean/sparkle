/-
  IP.PQC.Proof.KeygenResult — keygen's own outputs after a request (notes/pqc/shared-sponge.md, section 15.9), the
  analogue of IP/PQC/Proof/ForsResult.lean.

  After the `n`-th `done` of the sponge port (`top_keygen_chain`: `KSim`), keygen goes on without its port: every step
  that is not idle and not a hash launch reads no input (`k_det`; this includes the copy and write operations, the D /
  LF / ND_I / CH_C / FE states and the launch cycles of non-hash operations) until it launches the next hash operation
  or becomes idle. `k_after`: the two runs stay equal up to `nrm` in lock step over that stretch, with the same done
  pulse; it includes the first idle cycle, where `done` (= `doneR`) is pulsed after the last root fold. `k_outs`:
  keygen's outputs `busy`, `done`, `stage`, `pLo`, `pMid`, `pHi`, `rootLo`, `rootMid`, `rootHi` at a cycle are functions
  of its registers there, and `rdData` is the kept read (`kBankR` selects one of the three bank latches) (kernel `rfl`).
  `k_rd_port`: while idle, `rdData` two cycles after the read inputs is the kept memory word at the address they name.
  `top_keygen_result`: keygen in the top and a dedicated keygen circuit are `KSim` and show the same nine outputs at
  every cycle of that stretch (in particular `done` and the public key P || root at the done pulse), and hold the same
  kept memory there (all tree nodes, surrogates, P, prf and root, which the idle read port shows).
  `top_keygen_idle` / `top_keygen_idle_rddata`: from the first idle cycle, while neither side is given a command
  (`start`, `loadEn` low), the states stay equal up to `nrm` (`k_idle_run`, iterating `k_idle_hold`; no write is pending
  at an idle cycle, so no bank changes), so the kept banks one cycle after a read agree and `rdData` agrees two cycles
  after equal read inputs `rdLevel` / `rdIdx` / `rdByte`. Left to the sequencer side (not proved here): the same read
  inputs on both sides, and no keygen command between the first idle cycle and the last read.
  As in `top_keygen_chain`, the comparison is between completions of the same rank and the command sequences need only
  be prefix-compatible.
-/
import IP.PQC.Proof.TopKeygenChain

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Sparkle.IP.PQC.Proof.KeygenSplit

open Sparkle.Core
open Sparkle.IP.PQC.Proof.KeygenStep Sparkle.IP.PQC.Proof.KeygenModel
open Sparkle.IP.PQC.Proof.DigestStep (vmux band_def bor_def bxor_def bnot_def)
open Sparkle.IP.PQC.Proof.Stutter (run)

/-- After a request (no request running), the two runs stay equal up to `nrm`, with the same done pulse, while
    neither is idle nor launches a hash operation. -/
theorem k_after (x1 x2 : Nat → KInV) (F : BitVec 8 → BitVec 16 → List (BitVec 8 × Bool) → List (BitVec 8))
    (ok1 : KRunOK x1 F) (ok2 : KRunOK x2 F) (a1 a2 : Nat) (heq : nrm (R x1 a1) = nrm (R x2 a2))
    (hd : kr_doneR (R x1 a1) = kr_doneR (R x2 a2)) (hrq : kReq (R x1 a1) = false) :
    ∀ k, (∀ j, j < k → kr_stR (R x1 (a1 + j)) ≠ 0#6 ∧ kLaunchH (R x1 (a1 + j)) = false) →
      nrm (R x1 (a1 + k)) = nrm (R x2 (a2 + k)) ∧ kr_doneR (R x1 (a1 + k)) = kr_doneR (R x2 (a2 + k)) ∧
      kReq (R x1 (a1 + k)) = false := by
  have hq1 : ∀ t, kReq (R x1 t) = false → (x1 t).dn = false := fun t h => (ok1.quiet t h).2
  have hq2 : ∀ t, kReq (R x2 t) = false → (x2 t).dn = false := fun t h => (ok2.quiet t h).2
  intro k
  induction k with
  | zero => intro _; exact ⟨heq, hd, hrq⟩
  | succ k ih =>
    intro h
    obtain ⟨e, -, r⟩ := ih (fun j hj => h j (by omega))
    obtain ⟨hs, hl⟩ := h k (by omega)
    have r2 : kReq (R x2 (a2 + k)) = false := by
      have h' : kReq (R x1 (a1 + k)) = kReq (R x2 (a2 + k)) := by have := congrArg kReq e; exact this
      rw [← h']; exact r
    have hst : kr_stR (R x1 (a1 + k)) = kr_stR (R x2 (a2 + k)) := by have := congrArg kr_stR e; exact this
    have hr1 : (kr_opRunR (R x1 (a1 + k)) && kl_isHash (R x1 (a1 + k))) = false := by
      rw [← (run_invK x1 hq1 _).req]; exact r
    have hr2 : (kr_opRunR (R x2 (a2 + k)) && kl_isHash (R x2 (a2 + k))) = false := by
      rw [← (run_invK x2 hq2 _).req]; exact r2
    have s1 : R x1 (a1 + (k + 1)) = kP (R x1 (a1 + k)) (x1 (a1 + k)) := rfl
    have s2 : R x2 (a2 + (k + 1)) = kP (R x2 (a2 + k)) (x2 (a2 + k)) := rfl
    refine ⟨?_, ?_, ?_⟩
    · rw [s1, s2, k_det _ _ hs hr1 (hq1 _ r),
        congr_run (run_invK x1 hq1 _) (run_lat x1 hq1 _) (run_lat x2 hq2 _) e noX,
        ← k_det _ _ (hst ▸ hs) hr2 (hq2 _ r2)]
    · rw [s1, s2, kr_doneR_kP, kr_doneR_kP]
      simp only [kn_doneR, kl_isFE, hst]
    · rw [s1, req_step]; simp only [kLaunchH] at hl; rw [hl, r]; simp

/-! ## What the relation ignores is not read (explicit statements) -/

/-- `sDataR` replaced. -/
def setSData (s : KSt) (v : BitVec 8) : KSt := { s with L := (kr_stR s, kr_launchR s, kr_opRunR s, kr_freshR s, kr_kindR s, kr_segR s, kr_srcR s, kr_addrR s, kr_remR s, kr_curR s, kr_pR s, kr_adrsSh s, kr_layerR s, kr_leafR s, kr_typeR s, kr_w2R s, kr_hR s, kr_ptrR s, kr_wptrR s, kr_wptr2R s, kr_rd2R s, kr_prevR s, kr_cntR s, kr_bR s, kr_ocntR s, kr_sWenR s, kr_sWen2R s, v, kr_doneR s, kr_kBankR s, kr_kWBankR s, kr_wpR s, kr_pSR s, ()) }


@[simp] theorem kr_stR_sd (s : KSt) (v : BitVec 8) : kr_stR (setSData s v) = kr_stR s := rfl
@[simp] theorem kr_launchR_sd (s : KSt) (v : BitVec 8) : kr_launchR (setSData s v) = kr_launchR s := rfl
@[simp] theorem kr_opRunR_sd (s : KSt) (v : BitVec 8) : kr_opRunR (setSData s v) = kr_opRunR s := rfl
@[simp] theorem kr_freshR_sd (s : KSt) (v : BitVec 8) : kr_freshR (setSData s v) = kr_freshR s := rfl
@[simp] theorem kr_kindR_sd (s : KSt) (v : BitVec 8) : kr_kindR (setSData s v) = kr_kindR s := rfl
@[simp] theorem kr_segR_sd (s : KSt) (v : BitVec 8) : kr_segR (setSData s v) = kr_segR s := rfl
@[simp] theorem kr_srcR_sd (s : KSt) (v : BitVec 8) : kr_srcR (setSData s v) = kr_srcR s := rfl
@[simp] theorem kr_addrR_sd (s : KSt) (v : BitVec 8) : kr_addrR (setSData s v) = kr_addrR s := rfl
@[simp] theorem kr_remR_sd (s : KSt) (v : BitVec 8) : kr_remR (setSData s v) = kr_remR s := rfl
@[simp] theorem kr_curR_sd (s : KSt) (v : BitVec 8) : kr_curR (setSData s v) = kr_curR s := rfl
@[simp] theorem kr_pR_sd (s : KSt) (v : BitVec 8) : kr_pR (setSData s v) = kr_pR s := rfl
@[simp] theorem kr_adrsSh_sd (s : KSt) (v : BitVec 8) : kr_adrsSh (setSData s v) = kr_adrsSh s := rfl
@[simp] theorem kr_layerR_sd (s : KSt) (v : BitVec 8) : kr_layerR (setSData s v) = kr_layerR s := rfl
@[simp] theorem kr_leafR_sd (s : KSt) (v : BitVec 8) : kr_leafR (setSData s v) = kr_leafR s := rfl
@[simp] theorem kr_typeR_sd (s : KSt) (v : BitVec 8) : kr_typeR (setSData s v) = kr_typeR s := rfl
@[simp] theorem kr_w2R_sd (s : KSt) (v : BitVec 8) : kr_w2R (setSData s v) = kr_w2R s := rfl
@[simp] theorem kr_hR_sd (s : KSt) (v : BitVec 8) : kr_hR (setSData s v) = kr_hR s := rfl
@[simp] theorem kr_ptrR_sd (s : KSt) (v : BitVec 8) : kr_ptrR (setSData s v) = kr_ptrR s := rfl
@[simp] theorem kr_wptrR_sd (s : KSt) (v : BitVec 8) : kr_wptrR (setSData s v) = kr_wptrR s := rfl
@[simp] theorem kr_wptr2R_sd (s : KSt) (v : BitVec 8) : kr_wptr2R (setSData s v) = kr_wptr2R s := rfl
@[simp] theorem kr_rd2R_sd (s : KSt) (v : BitVec 8) : kr_rd2R (setSData s v) = kr_rd2R s := rfl
@[simp] theorem kr_prevR_sd (s : KSt) (v : BitVec 8) : kr_prevR (setSData s v) = kr_prevR s := rfl
@[simp] theorem kr_cntR_sd (s : KSt) (v : BitVec 8) : kr_cntR (setSData s v) = kr_cntR s := rfl
@[simp] theorem kr_bR_sd (s : KSt) (v : BitVec 8) : kr_bR (setSData s v) = kr_bR s := rfl
@[simp] theorem kr_ocntR_sd (s : KSt) (v : BitVec 8) : kr_ocntR (setSData s v) = kr_ocntR s := rfl
@[simp] theorem kr_sWenR_sd (s : KSt) (v : BitVec 8) : kr_sWenR (setSData s v) = kr_sWenR s := rfl
@[simp] theorem kr_sWen2R_sd (s : KSt) (v : BitVec 8) : kr_sWen2R (setSData s v) = kr_sWen2R s := rfl
@[simp] theorem kr_sDataR_sd (s : KSt) (v : BitVec 8) : kr_sDataR (setSData s v) = v := rfl
@[simp] theorem kr_doneR_sd (s : KSt) (v : BitVec 8) : kr_doneR (setSData s v) = kr_doneR s := rfl
@[simp] theorem kr_kBankR_sd (s : KSt) (v : BitVec 8) : kr_kBankR (setSData s v) = kr_kBankR s := rfl
@[simp] theorem kr_kWBankR_sd (s : KSt) (v : BitVec 8) : kr_kWBankR (setSData s v) = kr_kWBankR s := rfl
@[simp] theorem kr_wpR_sd (s : KSt) (v : BitVec 8) : kr_wpR (setSData s v) = kr_wpR s := rfl
@[simp] theorem kr_pSR_sd (s : KSt) (v : BitVec 8) : kr_pSR (setSData s v) = kr_pSR s := rfl
@[simp] theorem sd_C (s : KSt) (v : BitVec 8) : (setSData s v).C = s.C := rfl
@[simp] theorem sd_Mscr (s : KSt) (v : BitVec 8) : (setSData s v).Mscr = s.Mscr := rfl
@[simp] theorem sd_Mk0 (s : KSt) (v : BitVec 8) : (setSData s v).Mk0 = s.Mk0 := rfl
@[simp] theorem sd_Mk1 (s : KSt) (v : BitVec 8) : (setSData s v).Mk1 = s.Mk1 := rfl
@[simp] theorem sd_Mk2 (s : KSt) (v : BitVec 8) : (setSData s v).Mk2 = s.Mk2 := rfl
@[simp] theorem sd_Mps (s : KSt) (v : BitVec 8) : (setSData s v).Mps = s.Mps := rfl
@[simp] theorem sd_Dscr (s : KSt) (v : BitVec 8) : (setSData s v).Dscr = s.Dscr := rfl
theorem clrA_sd (s : KSt) (v : BitVec 8) : clrA (setSData s v) = clrA s := rfl
theorem isIDLE_sd (s : KSt) (v : BitVec 8) : kl_isIDLE (setSData s v) = kl_isIDLE s := rfl

/-- WHILE NO WRITE IS PENDING, `sDataR` IS NOT READ: the state with `sDataR` replaced is equal to the original up to
    `nrm`, and the step from it is the same up to `nrm` (registers, adapter, all five memories; the latches of every
    state after a step are given by `Lat` / `LatK`); keygen's port and result outputs do not read it either (`kOffer`,
    `k_outs`). Equality is restored before use: every step loads `sDataR` from `outByte`, and a step that sets `sWenR`
    or `sWen2R` (an output byte of a secret / kept squeeze) loads it from that byte, which the two runs share. -/
theorem k_sdata_insens (s : KSt) (v : BitVec 8) (x : KInV) (hI : InvK s) (h1 : kr_sWenR s = false)
    (h2 : kr_sWen2R s = false) : nrm (setSData s v) = nrm s ∧ nrm (kP (setSData s v) x) = nrm (kP s x) := by
  have hn : nrm (setSData s v) = nrm s := by
    apply nrm_eq
    · simp only [nrmL, kr_stR_sd, kr_launchR_sd, kr_opRunR_sd, kr_freshR_sd, kr_kindR_sd, kr_segR_sd, kr_srcR_sd, kr_addrR_sd, kr_remR_sd, kr_curR_sd, kr_pR_sd, kr_adrsSh_sd, kr_layerR_sd, kr_leafR_sd, kr_typeR_sd, kr_w2R_sd, kr_hR_sd, kr_ptrR_sd, kr_wptrR_sd, kr_wptr2R_sd, kr_rd2R_sd, kr_prevR_sd, kr_cntR_sd, kr_bR_sd, kr_ocntR_sd, kr_sWenR_sd, kr_sWen2R_sd, kr_sDataR_sd, kr_doneR_sd, kr_kBankR_sd, kr_kWBankR_sd, kr_wpR_sd, kr_pSR_sd, clrA_sd, isIDLE_sd, h1, h2, Bool.or_false, Bool.false_eq_true, ite_false]
      rfl
    all_goals rfl
  refine ⟨hn, k_congr _ _ x hn (fun h0 => ?_) (fun _ => rfl)⟩
  have hW : ¬ kIsW s := fun hW => w_noidle hW (by simpa using h0)
  refine ⟨?_, ?_⟩
  · simp only [kr_launchR_sd]
    cases hx : kr_launchR s
    · rfl
    · exact absurd (hI.la hx).1 hW
  · simp only [kr_opRunR_sd]
    cases hx : kr_opRunR s
    · rfl
    · exact absurd (hI.op hx).1 hW

/-- The read latches replaced. -/
def setLat (s : KSt) (a b c d e : BitVec 8) : KSt := { s with Dscr := a, Dk0 := b, Dk1 := c, Dk2 := d, Dps := e }

/-- THE READ LATCHES ARE READ BY A STEP ONLY AS THE COPY'S SCRATCH BYTE: whatever the latches hold, the next state is
    the same up to `nrm` unless the step is a copy accept (`copyCur`), where `Lat` gives the restored value. The offered
    byte (`theByte`, the port's `inByte`) reads them; when keygen offers a byte they are restored (`theByte_fresh`, with
    `LatK` for the kept banks); the kept latches feed `rdData` (`k_rd_port`). -/
theorem k_latch_insens (s : KSt) (a b c d e : BitVec 8) (x : KInV) (hI : InvK s) (hc : kl_copyCur s x = false) :
    nrm (kP (setLat s a b c d e) x) = nrm (kP s x) := by
  apply k_congr
  · rfl
  · intro h0
    have hW : ¬ kIsW s := fun hW => w_noidle hW h0
    refine ⟨?_, ?_⟩
    · show kr_launchR s = false
      cases hx : kr_launchR s
      · rfl
      · exact absurd (hI.la hx).1 hW
    · show kr_opRunR s = false
      cases hx : kr_opRunR s
      · rfl
      · exact absurd (hI.op hx).1 hW
  · intro h; exact absurd (show kl_copyCur s x = true from h) (by rw [hc]; decide)

/-- `kBankR` and, while `clrA`, `addrR` replaced. -/
def setAK (s : KSt) (a : BitVec 16) (k : BitVec 2) : KSt :=
  { s with L := (kr_stR s, kr_launchR s, kr_opRunR s, kr_freshR s, kr_kindR s, kr_segR s, kr_srcR s, a, kr_remR s, kr_curR s, kr_pR s, kr_adrsSh s, kr_layerR s, kr_leafR s, kr_typeR s, kr_w2R s, kr_hR s, kr_ptrR s, kr_wptrR s, kr_wptr2R s, kr_rd2R s, kr_prevR s, kr_cntR s, kr_bR s, kr_ocntR s, kr_sWenR s, kr_sWen2R s, kr_sDataR s, kr_doneR s, k, kr_kWBankR s, kr_wpR s, kr_pSR s, ()) }

/-- `kBankR` IS READ BY NO STEP, and `addrR` IS READ BY NO STEP while `clrA` (idle, a launch state, a launch pulse) —
    except into `kBankR` and the latches, which are refreshed before use: the next state is the same up to `nrm`. -/
theorem k_addr_insens (s : KSt) (a : BitVec 16) (k : BitVec 2) (x : KInV) (hI : InvK s)
    (hc : clrA s = false → a = kr_addrR s) : nrm (kP (setAK s a k) x) = nrm (kP s x) := by
  apply k_congr
  · apply nrm_eq
    · have hcl : clrA (setAK s a k) = clrA s := rfl
      cases h : clrA s
      · obtain rfl := hc h; rfl
      · simp only [nrmL, hcl, h, ite_true]; rfl
    all_goals rfl
  · intro h0
    have hW : ¬ kIsW s := fun hW => w_noidle hW (show kr_stR s = 0#6 from h0)
    refine ⟨?_, ?_⟩
    · show kr_launchR s = false
      cases hx : kr_launchR s
      · rfl
      · exact absurd (hI.la hx).1 hW
    · show kr_opRunR s = false
      cases hx : kr_opRunR s
      · rfl
      · exact absurd (hI.op hx).1 hW
  · intro _; rfl

/-- The kept read at a byte address `a` of the 16-bit kept space (bank `a[15:14]`, word `a[13:0]`). -/
def keptRdAt (s : KSt) (a : BitVec 16) : BitVec 8 :=
  vmux (a.extractLsb' 14 2 == 0#2) (s.Mk0 (a.extractLsb' 0 14))
    (vmux (a.extractLsb' 14 2 == 1#2) (s.Mk1 (a.extractLsb' 0 14)) (s.Mk2 (a.extractLsb' 0 14)))

/-- THE IDLE READ PORT: from an idle state (no launch pulse, nothing running) at `t`, the kept read at `t + 2`
    (`rdData`) is the kept memory at `t + 1` at the address the read inputs of cycle `t` name (`rdAddr`, which reads
    `rdLevel`, `rdIdx`, `rdByte` and `bR`). -/
theorem k_rd_port (x : Nat → KInV) (t : Nat) (hst : kr_stR (R x t) = 0#6) (hla : kr_launchR (R x t) = false)
    (hop : kr_opRunR (R x t) = false) :
    kl_memByte2 (R x (t + 2)) = keptRdAt (R x (t + 1)) (kl_rdAddr (R x t) (x t)) := by
  have ha : kr_addrR (R x (t + 1)) = kl_rdAddr (R x t) (x t) := by
    show kn_addrR (R x t) (x t) = _
    obtain ⟨h1, -, -, h4⟩ := accept_idle (R x t) (x t) hop
    rw [addr_step, hla, h4, h1]
    simp [kl_isIDLE, hst]
  show kl_memByte2 (kP (R x (t + 1)) (x (t + 1))) = _
  simp only [kl_memByte2, kr_kBankR_kP, kn_kBankR, kP_Dk0, kP_Dk1, kP_Dk2, kl_kRA, ha, and3]
  rfl

end Sparkle.IP.PQC.Proof.KeygenSplit

namespace Sparkle.IP.PQC.Proof.KeygenResult

open Sparkle.Core Sparkle.Core.Domain Sparkle.Core.Signal
open Sparkle.IP.PQC.Proof.KeygenStep Sparkle.IP.PQC.Proof.KeygenModel Sparkle.IP.PQC.Proof.KeygenSplit
open Sparkle.IP.PQC.Proof.KeygenLink (KIn kU kV kLoop kState kInAt k_run_eq k_out)
open Sparkle.IP.PQC.Proof.TopKeygenChain (k_R top_keygen_runOK)
open Sparkle.IP.PQC.Proof.ClientContract Sparkle.IP.PQC.Proof.SpArbiter
open Sparkle.IP.PQC.Proof.Stutter (run)

set_option maxHeartbeats 0
set_option maxRecDepth 1000000

variable {dom : DomainConfig}

/-- The nine register-only outputs of keygen at cycle `t`. -/
def kOuts (o : Sparkle.IP.PQC.KeygenHWKept3PortMem.KeygenOut dom) (t : Nat) :=
  (o.busy.val t, o.done.val t, o.stage.val t, o.pLo.val t, o.pMid.val t, o.pHi.val t, o.rootLo.val t,
   o.rootMid.val t, o.rootHi.val t)

/-- The same read from a state: `busy = !isIDLE`, `done = doneR`, `stage = stR`, P = `pR`, root = `curR`. -/
def kOutsS (s : KSt) :=
  (!kl_isIDLE s, kr_doneR s, kr_stR s, (kr_pR s).extractLsb' 0 64, (kr_pR s).extractLsb' 64 64,
   (kr_pR s).extractLsb' 128 32, (kr_curR s).extractLsb' 0 64, (kr_curR s).extractLsb' 64 64,
   (kr_curR s).extractLsb' 128 32)

/-- Keygen's outputs at cycle `t` are read from its state (kernel `rfl`); `rdData` is the kept read. -/
theorem k_outs (i : KIn dom) (t : Nat) :
    kOuts (kU i) t = kOutsS (kState i t) ∧ (kU i).rdData.val t = kl_memByte2 (kState i t) := by
  refine ⟨?_, ?_⟩ <;> kernel_rfl'

/-- The body of `top_keygen_result` for any keygen run `i` satisfying the run contract. -/
theorem k_result_core (i : KIn dom) (F : BitVec 8 → BitVec 16 → List (BitVec 8 × Bool) → List (BitVec 8))
    (hok2 : KRunOK (kInAt i) F) :
    ∀ (i1 : KIn dom) (S' : Svc dom), S'.OK → SvcOrdered S' → KDedWired (kInAt i1) S' → S'.F = F →
      (∀ T1 T2, kcmds (kInAt i1) T1 <+: kcmds (kInAt i) T2 ∨ kcmds (kInAt i) T2 <+: kcmds (kInAt i1) T1) →
      ∀ d1 d2, (kInAt i1 d1).dn = true → (kInAt i d2).dn = true → kndone (kInAt i1) d1 = kndone (kInAt i) d2 →
      ∀ k, (∀ j, j < k → kr_stR (kState i1 (d1 + 1 + j)) ≠ 0#6 ∧ kLaunchH (kState i1 (d1 + 1 + j)) = false) →
        KSim (kState i1 (d1 + 1 + k)) (kState i (d2 + 1 + k)) ∧
        kOuts (kU i1) (d1 + 1 + k) = kOuts (kU i) (d2 + 1 + k) ∧
        (kState i1 (d1 + 1 + k)).Mk0 = (kState i (d2 + 1 + k)).Mk0 ∧
        (kState i1 (d1 + 1 + k)).Mk1 = (kState i (d2 + 1 + k)).Mk1 ∧
        (kState i1 (d1 + 1 + k)).Mk2 = (kState i (d2 + 1 + k)).Mk2 := by
  intro i1 S' hS' hO' hW hF hext d1 d2 hd1 hd2 hn k hk
  have hok1 : KRunOK (kInAt i1) F := hF ▸ k_ded_runOK (kInAt i1) S' hS' hO' hW
  have hq1 : ∀ t, kReq (R (kInAt i1) t) = false → (kInAt i1 t).dn = false := fun t h => (hok1.quiet t h).2
  have hq2 : ∀ t, kReq (R (kInAt i) t) = false → (kInAt i t).dn = false := fun t h => (hok2.quiet t h).2
  obtain ⟨hsim, hrq, -, -, -⟩ := k_chain (kInAt i1) (kInAt i) F hok1 hok2 hext d1 d2 hd1 hd2 hn
  -- the done pulse right after a port `done` is low on both sides (the state at the `done` is a W state)
  have hdn0 : ∀ (j : KIn dom) (d : Nat), KRunOK (kInAt j) F → (kInAt j d).dn = true →
      kr_doneR (R (kInAt j) (d + 1)) = false := by
    intro j d ok hd
    have hq : ∀ t, kReq (R (kInAt j) t) = false → (kInAt j t).dn = false := fun t h => (ok.quiet t h).2
    have hr : kReq (R (kInAt j) d) = true := by
      cases h : kReq (R (kInAt j) d)
      · rw [hq d h] at hd; exact absurd hd (by decide)
      · rfl
    have hop : kr_opRunR (R (kInAt j) d) = true := by
      have h1 := (run_invK _ hq d).req; rw [hr] at h1
      have h2 := h1.symm
      simp only [Bool.and_eq_true] at h2; exact h2.1
    exact (w_step _ (kInAt j d) ((run_invK _ hq d).op hop).1).2.2.1
  have hk' : ∀ j, j < k → kr_stR (R (kInAt i1) (d1 + 1 + j)) ≠ 0#6 ∧ kLaunchH (R (kInAt i1) (d1 + 1 + j)) = false := by
    intro j hj; rw [k_R]; exact hk j hj
  obtain ⟨e, ed, er⟩ := k_after (kInAt i1) (kInAt i) F hok1 hok2 (d1 + 1) (d2 + 1) hsim.1
    (by rw [hdn0 i1 d1 hok1 hd1, hdn0 i d2 hok2 hd2]) hrq k hk'
  have er2 : kReq (R (kInAt i) (d2 + 1 + k)) = false := by
    have := congrArg kReq e; simp only [kReq, nrm_C] at this; simp only [kReq]; rw [← this]; exact er
  have hS1 : KSim (kState i1 (d1 + 1 + k)) (kState i (d2 + 1 + k)) := by
    rw [← k_R, ← k_R]
    exact ksim_of_lat e (run_invK _ hq1 _) (run_lat _ hq1 _) (run_lat _ hq2 _)
      (latK_noreq _ (run_invK _ hq1 _) er) (latK_noreq _ (run_invK _ hq2 _) er2)
  rw [k_R, k_R] at e ed
  refine ⟨hS1, ?_, ?_, ?_, ?_⟩
  · rw [(k_outs i1 _).1, (k_outs i _).1]
    have hst : kr_stR (kState i1 (d1 + 1 + k)) = kr_stR (kState i (d2 + 1 + k)) := by
      have := congrArg kr_stR e; exact this
    have hcur : kr_curR (kState i1 (d1 + 1 + k)) = kr_curR (kState i (d2 + 1 + k)) := by
      have := congrArg kr_curR e; exact this
    have hp : kr_pR (kState i1 (d1 + 1 + k)) = kr_pR (kState i (d2 + 1 + k)) := by
      have := congrArg kr_pR e; exact this
    simp only [kOutsS, kl_isIDLE, hst, hcur, hp, ed]
  · have := congrArg KSt.Mk0 e; exact this
  · have := congrArg KSt.Mk1 e; exact this
  · have := congrArg KSt.Mk2 e; exact this

/-- KEYGEN'S RESULTS: keygen in the top and a dedicated keygen circuit `i1` (wired to a dedicated sponge as in
    `top_keygen_chain`), after their `n`-th port `done`s, are `KSim` and show the same nine outputs (`busy`, `done`,
    `stage`, `pLo`, `pMid`, `pHi`, `rootLo`, `rootMid`, `rootHi`) and hold the same kept memory (the three banks) at every
    cycle until either launches a hash operation again or becomes idle (included: the first idle cycle, which carries
    `done` after the last root fold). -/
theorem top_keygen_result (x : SpArbiterTop.TIn dom) (busy : Nat → Bool)
    (F : BitVec 8 → BitVec 16 → List (BitVec 8 × Bool) → List (BitVec 8))
    (hS : (SpArbiterTopArb.tArb (SpArbiterTop.tInt x) busy F).S.OK)
    (hO : SvcOrdered (SpArbiterTopArb.tArb (SpArbiterTop.tInt x) busy F).S) :
    ∃ i : KIn dom, (SpArbiterTop.tInt x).kg = kU i ∧
    ∀ (i1 : KIn dom) (S' : Svc dom), S'.OK → SvcOrdered S' → KDedWired (kInAt i1) S' → S'.F = F →
      (∀ T1 T2, kcmds (kInAt i1) T1 <+: kcmds (kInAt i) T2 ∨ kcmds (kInAt i) T2 <+: kcmds (kInAt i1) T1) →
      ∀ d1 d2, (kInAt i1 d1).dn = true → (kInAt i d2).dn = true → kndone (kInAt i1) d1 = kndone (kInAt i) d2 →
      ∀ k, (∀ j, j < k → kr_stR (kState i1 (d1 + 1 + j)) ≠ 0#6 ∧ kLaunchH (kState i1 (d1 + 1 + j)) = false) →
        KSim (kState i1 (d1 + 1 + k)) (kState i (d2 + 1 + k)) ∧
        kOuts (kU i1) (d1 + 1 + k) = kOuts (kU i) (d2 + 1 + k) ∧
        (kState i1 (d1 + 1 + k)).Mk0 = (kState i (d2 + 1 + k)).Mk0 ∧
        (kState i1 (d1 + 1 + k)).Mk1 = (kState i (d2 + 1 + k)).Mk1 ∧
        (kState i1 (d1 + 1 + k)).Mk2 = (kState i (d2 + 1 + k)).Mk2 := by
  obtain ⟨i, hkg, hok2⟩ := top_keygen_runOK x busy F hS hO
  exact ⟨i, hkg, k_result_core i F hok2⟩

/-- No keygen command at an input: `start` and `loadEn` low (the only inputs an idle step reads besides the read
    port, `k_idle_det`). -/
def kNoCmd (y : KInV) : Prop := y.start = false ∧ y.loadEn = false

/-- At a reachable idle state no launch pulse, no operation and no request are pending, and no write is pending
    (`sWenR`, `sWen2R` low: a write enable is never set into an idle state, `run_sw` / `run_sw2`). -/
theorem idle_ctl (x : Nat → KInV) (hq : ∀ t, kReq (R x t) = false → (x t).dn = false) (t : Nat)
    (h0 : kr_stR (R x t) = 0#6) :
    kr_launchR (R x t) = false ∧ kr_opRunR (R x t) = false ∧ kReq (R x t) = false ∧
      kr_sWenR (R x t) = false ∧ kr_sWen2R (R x t) = false := by
  have hI := run_invK x hq t
  have hW : ¬ kIsW (R x t) := fun hW => w_noidle hW h0
  have hla : kr_launchR (R x t) = false := by
    cases hx : kr_launchR (R x t)
    · rfl
    · exact absurd (hI.la hx).1 hW
  have hop : kr_opRunR (R x t) = false := by
    cases hx : kr_opRunR (R x t)
    · rfl
    · exact absurd (hI.op hx).1 hW
  exact ⟨hla, hop, by rw [hI.req, hop]; rfl, run_sw x hq t h0, run_sw2 x hq t h0⟩

/-- The read address depends on the state only through what `nrm` keeps (`bR`). -/
theorem rdAddr_nrm (s : KSt) (y : KInV) : kl_rdAddr (nrm s) y = kl_rdAddr s y := rfl

/-- The read address depends on the inputs only through `rdLevel`, `rdIdx`, `rdByte`. -/
theorem rdAddr_in (s : KSt) (y y' : KInV) (h1 : y.rdLevel = y'.rdLevel) (h2 : y.rdIdx = y'.rdIdx)
    (h3 : y.rdByte = y'.rdByte) : kl_rdAddr s y = kl_rdAddr s y' := by
  cases y; cases y'; simp only at h1 h2 h3; subst h1 h2 h3; rfl

/-- IDLE HOLD ON A RUN: from an idle cycle `t` of a run whose port gives no `done` outside requests, as long as no
    command is presented the state holds up to `nrm` (registers, adapter, all five memories, in particular the kept
    banks `Mk0`..`Mk2`; `k_idle_hold`). No write is pending at an idle cycle (`idle_ctl`), so each idle step commits no
    write: the kept banks at `t + m + 1` are those at `t` whenever the inputs of `t`..`t + m` carry no command. -/
theorem k_idle_run (x : Nat → KInV) (hq : ∀ t, kReq (R x t) = false → (x t).dn = false) (t : Nat)
    (h0 : kr_stR (R x t) = 0#6) :
    ∀ m, (∀ j, j < m → kNoCmd (x (t + j))) → nrm (R x (t + m)) = nrm (R x t) := by
  intro m
  induction m with
  | zero => intro _; rfl
  | succ m ih =>
    intro h
    have e := ih (fun j hj => h j (by omega))
    obtain ⟨hs, hl⟩ := h m (by omega)
    have hst : kr_stR (R x (t + m)) = 0#6 := by
      have := congrArg kr_stR e; rw [← h0]; exact this
    obtain ⟨hla, hop, hrq, hsw, hsw2⟩ := idle_ctl x hq _ hst
    have s1 : R x (t + (m + 1)) = kP (R x (t + m)) (x (t + m)) := rfl
    rw [s1, k_idle_hold _ _ hst hla hop hsw hsw2 (run_invK x hq _).kwb hrq hs hl (hq _ hrq), e]

/-- The body of `top_keygen_idle` for any keygen run `i` satisfying the run contract. -/
theorem k_idle_core (i : KIn dom) (F : BitVec 8 → BitVec 16 → List (BitVec 8 × Bool) → List (BitVec 8))
    (hok2 : KRunOK (kInAt i) F) :
    ∀ (i1 : KIn dom) (S' : Svc dom), S'.OK → SvcOrdered S' → KDedWired (kInAt i1) S' → S'.F = F →
      (∀ T1 T2, kcmds (kInAt i1) T1 <+: kcmds (kInAt i) T2 ∨ kcmds (kInAt i) T2 <+: kcmds (kInAt i1) T1) →
      ∀ d1 d2, (kInAt i1 d1).dn = true → (kInAt i d2).dn = true → kndone (kInAt i1) d1 = kndone (kInAt i) d2 →
      ∀ k, (∀ j, j < k → kr_stR (kState i1 (d1 + 1 + j)) ≠ 0#6 ∧ kLaunchH (kState i1 (d1 + 1 + j)) = false) →
        kr_stR (kState i1 (d1 + 1 + k)) = 0#6 →
      ∀ m, (∀ j, j < m → kNoCmd (kInAt i1 (d1 + 1 + k + j)) ∧ kNoCmd (kInAt i (d2 + 1 + k + j))) →
        nrm (kState i1 (d1 + 1 + k + m)) = nrm (kState i (d2 + 1 + k + m)) ∧
        kr_stR (kState i1 (d1 + 1 + k + m)) = 0#6 ∧
        (kState i1 (d1 + 1 + k + m)).Mk0 = (kState i (d2 + 1 + k + m)).Mk0 ∧
        (kState i1 (d1 + 1 + k + m)).Mk1 = (kState i (d2 + 1 + k + m)).Mk1 ∧
        (kState i1 (d1 + 1 + k + m)).Mk2 = (kState i (d2 + 1 + k + m)).Mk2 := by
  have H := k_result_core i F hok2
  intro i1 S' hS' hO' hW hF hext d1 d2 hd1 hd2 hn k hk h0 m hm
  have hok1 : KRunOK (kInAt i1) F := hF ▸ k_ded_runOK (kInAt i1) S' hS' hO' hW
  have hq1 : ∀ t, kReq (R (kInAt i1) t) = false → (kInAt i1 t).dn = false := fun t h => (hok1.quiet t h).2
  have hq2 : ∀ t, kReq (R (kInAt i) t) = false → (kInAt i t).dn = false := fun t h => (hok2.quiet t h).2
  have e0 := (H i1 S' hS' hO' hW hF hext d1 d2 hd1 hd2 hn k hk).1.1
  have h0' : kr_stR (kState i (d2 + 1 + k)) = 0#6 := by
    have := congrArg kr_stR e0; rw [← h0]; exact this.symm
  have e1 := k_idle_run (kInAt i1) hq1 (d1 + 1 + k) (by rw [k_R]; exact h0) m (fun j hj => (hm j hj).1)
  have e2 := k_idle_run (kInAt i) hq2 (d2 + 1 + k) (by rw [k_R]; exact h0') m (fun j hj => (hm j hj).2)
  rw [k_R, k_R] at e1 e2
  have e : nrm (kState i1 (d1 + 1 + k + m)) = nrm (kState i (d2 + 1 + k + m)) := by rw [e1, e2, e0]
  refine ⟨e, ?_, ?_, ?_, ?_⟩
  · have := congrArg kr_stR e1; rw [← h0]; exact this
  · have := congrArg KSt.Mk0 e; exact this
  · have := congrArg KSt.Mk1 e; exact this
  · have := congrArg KSt.Mk2 e; exact this

/-- KEYGEN IDLE AFTER ITS RESULT: in the setting of `top_keygen_result`, from the first idle cycle `d1 + 1 + k` /
    `d2 + 1 + k`, as long as neither side is given a command (`start`, `loadEn` low; the port gives no `done` there by
    the run contract), the two keygen states stay equal up to `nrm` and idle; in particular the kept banks `Mk0`..`Mk2`
    agree. No write is pending at an idle cycle, so nothing is committed after the first idle cycle: with no command
    at `d + 1 + k + m` the banks agree at `d + 1 + k + m + 1` too (take `m + 1`). -/
theorem top_keygen_idle (x : SpArbiterTop.TIn dom) (busy : Nat → Bool)
    (F : BitVec 8 → BitVec 16 → List (BitVec 8 × Bool) → List (BitVec 8))
    (hS : (SpArbiterTopArb.tArb (SpArbiterTop.tInt x) busy F).S.OK)
    (hO : SvcOrdered (SpArbiterTopArb.tArb (SpArbiterTop.tInt x) busy F).S) :
    ∃ i : KIn dom, (SpArbiterTop.tInt x).kg = kU i ∧
    ∀ (i1 : KIn dom) (S' : Svc dom), S'.OK → SvcOrdered S' → KDedWired (kInAt i1) S' → S'.F = F →
      (∀ T1 T2, kcmds (kInAt i1) T1 <+: kcmds (kInAt i) T2 ∨ kcmds (kInAt i) T2 <+: kcmds (kInAt i1) T1) →
      ∀ d1 d2, (kInAt i1 d1).dn = true → (kInAt i d2).dn = true → kndone (kInAt i1) d1 = kndone (kInAt i) d2 →
      ∀ k, (∀ j, j < k → kr_stR (kState i1 (d1 + 1 + j)) ≠ 0#6 ∧ kLaunchH (kState i1 (d1 + 1 + j)) = false) →
        kr_stR (kState i1 (d1 + 1 + k)) = 0#6 →
      ∀ m, (∀ j, j < m → kNoCmd (kInAt i1 (d1 + 1 + k + j)) ∧ kNoCmd (kInAt i (d2 + 1 + k + j))) →
        nrm (kState i1 (d1 + 1 + k + m)) = nrm (kState i (d2 + 1 + k + m)) ∧
        kr_stR (kState i1 (d1 + 1 + k + m)) = 0#6 ∧
        (kState i1 (d1 + 1 + k + m)).Mk0 = (kState i (d2 + 1 + k + m)).Mk0 ∧
        (kState i1 (d1 + 1 + k + m)).Mk1 = (kState i (d2 + 1 + k + m)).Mk1 ∧
        (kState i1 (d1 + 1 + k + m)).Mk2 = (kState i (d2 + 1 + k + m)).Mk2 := by
  obtain ⟨i, hkg, hok2⟩ := top_keygen_runOK x busy F hS hO
  exact ⟨i, hkg, k_idle_core i F hok2⟩

/-- `rdData` WHILE KEYGEN IS IDLE AFTER ITS RESULT: in the setting of `top_keygen_idle`, a read presented at
    `d1 + 1 + k + m` / `d2 + 1 + k + m` (with no command on either side from the first idle cycle up to and including
    the read cycle) with the same read inputs `rdLevel`, `rdIdx`, `rdByte` on both sides gives the same `rdData` two
    cycles later (`k_rd_port`: the kept banks one cycle after the read, which agree because the read cycle carries no
    command, at the address the read inputs name with the shared `bR`). `m = 0` is a read at the first idle cycle. -/
theorem top_keygen_idle_rddata (x : SpArbiterTop.TIn dom) (busy : Nat → Bool)
    (F : BitVec 8 → BitVec 16 → List (BitVec 8 × Bool) → List (BitVec 8))
    (hS : (SpArbiterTopArb.tArb (SpArbiterTop.tInt x) busy F).S.OK)
    (hO : SvcOrdered (SpArbiterTopArb.tArb (SpArbiterTop.tInt x) busy F).S) :
    ∃ i : KIn dom, (SpArbiterTop.tInt x).kg = kU i ∧
    ∀ (i1 : KIn dom) (S' : Svc dom), S'.OK → SvcOrdered S' → KDedWired (kInAt i1) S' → S'.F = F →
      (∀ T1 T2, kcmds (kInAt i1) T1 <+: kcmds (kInAt i) T2 ∨ kcmds (kInAt i) T2 <+: kcmds (kInAt i1) T1) →
      ∀ d1 d2, (kInAt i1 d1).dn = true → (kInAt i d2).dn = true → kndone (kInAt i1) d1 = kndone (kInAt i) d2 →
      ∀ k, (∀ j, j < k → kr_stR (kState i1 (d1 + 1 + j)) ≠ 0#6 ∧ kLaunchH (kState i1 (d1 + 1 + j)) = false) →
        kr_stR (kState i1 (d1 + 1 + k)) = 0#6 →
      ∀ m, (∀ j, j < m + 1 → kNoCmd (kInAt i1 (d1 + 1 + k + j)) ∧ kNoCmd (kInAt i (d2 + 1 + k + j))) →
        (kInAt i1 (d1 + 1 + k + m)).rdLevel = (kInAt i (d2 + 1 + k + m)).rdLevel →
        (kInAt i1 (d1 + 1 + k + m)).rdIdx = (kInAt i (d2 + 1 + k + m)).rdIdx →
        (kInAt i1 (d1 + 1 + k + m)).rdByte = (kInAt i (d2 + 1 + k + m)).rdByte →
        (kU i1).rdData.val (d1 + 1 + k + m + 2) = (kU i).rdData.val (d2 + 1 + k + m + 2) := by
  obtain ⟨i, hkg, hok2⟩ := top_keygen_runOK x busy F hS hO
  have H := k_idle_core i F hok2
  refine ⟨i, hkg, fun i1 S' hS' hO' hW hF hext d1 d2 hd1 hd2 hn k hk h0 m hm hL hI hB => ?_⟩
  have hok1 : KRunOK (kInAt i1) F := hF ▸ k_ded_runOK (kInAt i1) S' hS' hO' hW
  have hq1 : ∀ t, kReq (R (kInAt i1) t) = false → (kInAt i1 t).dn = false := fun t h => (hok1.quiet t h).2
  have hq2 : ∀ t, kReq (R (kInAt i) t) = false → (kInAt i t).dn = false := fun t h => (hok2.quiet t h).2
  have h0m := H i1 S' hS' hO' hW hF hext d1 d2 hd1 hd2 hn k hk h0 m (fun j hj => hm j (by omega))
  have h1m := H i1 S' hS' hO' hW hF hext d1 d2 hd1 hd2 hn k hk h0 (m + 1) hm
  have ha : d1 + 1 + k + (m + 1) = d1 + 1 + k + m + 1 := by omega
  have hb : d2 + 1 + k + (m + 1) = d2 + 1 + k + m + 1 := by omega
  rw [ha, hb] at h1m
  obtain ⟨e, hst1, -, -, -⟩ := h0m
  obtain ⟨-, -, m0, m1, m2⟩ := h1m
  have hst2 : kr_stR (kState i (d2 + 1 + k + m)) = 0#6 := by
    have := congrArg kr_stR e; rw [← hst1]; exact this.symm
  simp only [← k_R] at e hst1 hst2 m0 m1 m2
  obtain ⟨hla1, hop1, -⟩ := idle_ctl _ hq1 _ hst1
  obtain ⟨hla2, hop2, -⟩ := idle_ctl _ hq2 _ hst2
  -- the same read address: the same read inputs and the same `bR`
  have hA : kl_rdAddr (R (kInAt i1) (d1 + 1 + k + m)) (kInAt i1 (d1 + 1 + k + m)) =
      kl_rdAddr (R (kInAt i) (d2 + 1 + k + m)) (kInAt i (d2 + 1 + k + m)) := by
    rw [← rdAddr_nrm (R (kInAt i1) _), e, rdAddr_nrm]; exact rdAddr_in _ _ _ hL hI hB
  rw [(k_outs i1 _).2, (k_outs i _).2]
  simp only [← k_R]
  rw [k_rd_port _ _ hst1 hla1 hop1, k_rd_port _ _ hst2 hla2 hop2, hA]
  simp only [keptRdAt, m0, m1, m2]

end Sparkle.IP.PQC.Proof.KeygenResult

#print axioms Sparkle.IP.PQC.Proof.KeygenSplit.k_after
#print axioms Sparkle.IP.PQC.Proof.KeygenSplit.k_sdata_insens
#print axioms Sparkle.IP.PQC.Proof.KeygenSplit.k_latch_insens
#print axioms Sparkle.IP.PQC.Proof.KeygenSplit.k_addr_insens
#print axioms Sparkle.IP.PQC.Proof.KeygenSplit.k_rd_port
#print axioms Sparkle.IP.PQC.Proof.KeygenResult.k_outs
#print axioms Sparkle.IP.PQC.Proof.KeygenResult.top_keygen_result
#print axioms Sparkle.IP.PQC.Proof.KeygenResult.k_idle_run
#print axioms Sparkle.IP.PQC.Proof.KeygenResult.top_keygen_idle
#print axioms Sparkle.IP.PQC.Proof.KeygenResult.top_keygen_idle_rddata
