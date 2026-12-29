/-
  IP.PQC.Proof.TopLayerInv — the HT layer INSIDE THE GENERATED TOP (`signerTopHWSharedAllKept3Tm`, clients 3..6 of the
  arbiter: 3 = encoding `e`, 4 = WOTS sign `s`, 5 = WOTS public key `p`, 6 = the layer's own node hash `l`) satisfies the
  layer's control invariant `LInv` at every cycle, with no hypothesis (notes section 15.10).

  `l_ports_state`: the layer's four sponge-request outputs are the four adapters' request registers in its state
  (kernel `rfl`). `l_state_step`: the generated layer's state at `t + 1` is `lP` of the state and inputs at `t`.
  `top_layer_quiet`: in the top each of the four layer ports gives `done` only while its own adapter requests (a client
  owns the grant only while it requests, `ArbInv.req_of_own`, and `dn` is the owner's `done`). `top_layer_inv`: hence
  `LInv` holds at every cycle, so (`l_excl`) the four layer clients never request at the same cycle, their
  completions are totally ordered in time, the signature memory is not written while a port waits, and the other
  sub-units are idle without commands while one port waits.
-/
import IP.PQC.Proof.LayerInv
import IP.PQC.Proof.TopKeygenChain

set_option linter.unusedVariables false

namespace Sparkle.IP.PQC.Proof.TopLayerInv

open Sparkle.Core Sparkle.Core.Domain Sparkle.Core.Signal
open Sparkle.IP.PQC.Proof.WencLink Sparkle.IP.PQC.Proof.WsgnLink Sparkle.IP.PQC.Proof.WpkLink Sparkle.IP.PQC.Proof.LayerLink
open Sparkle.IP.PQC.Proof.WencSplit Sparkle.IP.PQC.Proof.WsgnSplit Sparkle.IP.PQC.Proof.WpkSplit Sparkle.IP.PQC.Proof.LayerSplit
open Sparkle.IP.PQC.Proof.LayerPhi Sparkle.IP.PQC.Proof.LayerInv
open Sparkle.IP.PQC.Proof.ArbInv
open Sparkle.IP.PQC.Proof.SpArbiter Sparkle.IP.PQC.Proof.SpArbiter.Arb
open Sparkle.IP.PQC.Proof.Stutter (run)
open Sparkle.IP.PQC.Proof.SpArbiterBridge (clNext)

variable {dom : DomainConfig}

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
/-- The layer's four sponge-request outputs at cycle `t` are its four adapters' request registers (kernel `rfl`). -/
theorem l_ports_state (i : LIn dom) (t : Nat) :
    (lU i).eReq.val t = eReq (lState i t).E ∧ (lU i).sReq.val t = gReq (lState i t).G ∧
    (lU i).pReq.val t = kReq (lState i t).K ∧ (lU i).lReq.val t = lReq (lState i t) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> kernel_rfl'

/-- The generated layer's whole state is the run of `lP`. -/
theorem l_R (i : LIn dom) (t : Nat) : run lP lS0 (lInAt i) t = lState i t := by
  rw [← l_run_split, l_run_eq]

theorem l_state_step (i : LIn dom) (t : Nat) : lState i (t + 1) = lP (lState i t) (lInAt i t) := by
  rw [← l_R, ← l_R]; rfl

/-- An adapter request is kept until a `done`. -/
theorem clNext_req (c : HList SpArbiterBridge.CS) (st : Bool) (ds : BitVec 8) (ln : BitVec 16) (dn : Bool)
    (h : c.1 = true) : (clNext c st ds ln dn).1 = true ∨ dn = true := by
  simp only [clNext]
  cases st <;> cases dn <;> simp [h]

/-- A client of the arbiter whose request is kept until its `done` gets `done` only while it requests. -/
theorem quiet_of_arb {w : Nat} (A : Arb dom w) (hA : A.Spec) (k : BitVec w)
    (hsr : ∀ g, A.cg.val g = true → (A.req (A.sel.val g)).val g = true)
    (hreq : ∀ t, (A.req k).val t = true → (A.req k).val (t + 1) = true ∨ A.dn k t = true) :
    ∀ t, (A.req k).val t = false → A.dn k t = false := by
  intro t h
  have ho : A.own_ k t = false := by
    cases hx : A.own_ k t
    · rfl
    · rw [req_of_own A hA k hreq hsr t hx] at h; exact absurd h (by decide)
  simp [dn, ho]

open Sparkle.IP.PQC.Proof.SpArbiterTop Sparkle.IP.PQC.Proof.SpArbiterTopArb Sparkle.IP.PQC.Proof.SpArbiterCausal in
/-- In the top, each of the layer's four ports gives `done` only while its own adapter requests (for ANY input record
    `i` of the layer instance whose port arguments are the arbiter's views of clients 3..6). -/
theorem top_layer_quiet_of (x : TIn dom) (busy : Nat → Bool)
    (F : BitVec 8 → BitVec 16 → List (BitVec 8 × Bool) → List (BitVec 8)) (i : LIn dom) (hlay : (tInt x).lay = lU i)
    (hp3 : PortOK (tInt x) 3#3 i.eInReady i.eOutValid i.eDone i.eOutByte)
    (hp4 : PortOK (tInt x) 4#3 i.sInReady i.sOutValid i.sDone i.sOutByte)
    (hp5 : PortOK (tInt x) 5#3 i.pInReady i.pOutValid i.pDone i.pOutByte)
    (hp6 : PortOK (tInt x) 6#3 i.lInReady i.lOutValid i.lDone i.lOutByte) :
    ∀ t, LQuiet (lState i t) (lInAt i t) := by
  let A := tArb (tInt x) busy F
  have hA : A.Spec := top_spec' x busy F
  have hsr : ∀ g, A.cg.val g = true → (A.req (A.sel.val g)).val g = true :=
    sel_req A hA 7 (by decide) (by decide) (fun t j hj => top_none x busy F t j hj) (fun t => top_sel' x busy F t)
  obtain ⟨-, -, -, hc3, hc4, hc5, hc6⟩ := tArb_clients (tInt x) busy F
  have hd3 : ∀ t, (lInAt i t).eDone = A.dn 3#3 t := fun t => (port_eq (tInt x) busy F 3#3 i.eInReady i.eOutValid i.eDone i.eOutByte hp3 t).2.2.2
  have hd4 : ∀ t, (lInAt i t).sDone = A.dn 4#3 t := fun t => (port_eq (tInt x) busy F 4#3 i.sInReady i.sOutValid i.sDone i.sOutByte hp4 t).2.2.2
  have hd5 : ∀ t, (lInAt i t).pDone = A.dn 5#3 t := fun t => (port_eq (tInt x) busy F 5#3 i.pInReady i.pOutValid i.pDone i.pOutByte hp5 t).2.2.2
  have hd6 : ∀ t, (lInAt i t).lDone = A.dn 6#3 t := fun t => (port_eq (tInt x) busy F 6#3 i.lInReady i.lOutValid i.lDone i.lOutByte hp6 t).2.2.2
  have R3 : ∀ t, (A.req 3#3).val t = eReq (lState i t).E := fun t => by
    show (A.req 3#3).val t = _; rw [hc3.1, hlay]; exact (l_ports_state i t).1
  have R4 : ∀ t, (A.req 4#3).val t = gReq (lState i t).G := fun t => by
    show (A.req 4#3).val t = _; rw [hc4.1, hlay]; exact (l_ports_state i t).2.1
  have R5 : ∀ t, (A.req 5#3).val t = kReq (lState i t).K := fun t => by
    show (A.req 5#3).val t = _; rw [hc5.1, hlay]; exact (l_ports_state i t).2.2.1
  have R6 : ∀ t, (A.req 6#3).val t = lReq (lState i t) := fun t => by
    show (A.req 6#3).val t = _; rw [hc6.1, hlay]; exact (l_ports_state i t).2.2.2
  have q3 := quiet_of_arb A hA 3#3 hsr (fun t hr => by
    rw [R3] at hr; rw [R3, ← hd3, l_state_step]; exact clNext_req _ _ _ _ _ hr)
  have q4 := quiet_of_arb A hA 4#3 hsr (fun t hr => by
    rw [R4] at hr; rw [R4, ← hd4, l_state_step]; exact clNext_req _ _ _ _ _ hr)
  have q5 := quiet_of_arb A hA 5#3 hsr (fun t hr => by
    rw [R5] at hr; rw [R5, ← hd5, l_state_step]; exact clNext_req _ _ _ _ _ hr)
  have q6 := quiet_of_arb A hA 6#3 hsr (fun t hr => by
    rw [R6] at hr; rw [R6, ← hd6, l_state_step]; exact clNext_req _ _ _ _ _ hr)
  intro t
  refine ⟨fun hr => ?_, fun hr => ?_, fun hr => ?_, fun hr => ?_⟩
  · rw [hd3]; exact q3 t (by rw [R3]; exact hr)
  · rw [hd4]; exact q4 t (by rw [R4]; exact hr)
  · rw [hd5]; exact q5 t (by rw [R5]; exact hr)
  · rw [hd6]; exact q6 t (by rw [R6]; exact hr)

open Sparkle.IP.PQC.Proof.SpArbiterTop Sparkle.IP.PQC.Proof.SpArbiterTopArb in
/-- `top_layer_quiet_of` for the layer instance's input record read from `top_units`. -/
theorem top_layer_quiet (x : TIn dom) (busy : Nat → Bool)
    (F : BitVec 8 → BitVec 16 → List (BitVec 8 × Bool) → List (BitVec 8)) :
    ∃ i : LIn dom, (tInt x).lay = lU i ∧ ∀ t, LQuiet (lState i t) (lInAt i t) := by
  obtain ⟨-, -, -, -, ⟨a, b, c, d, e, f, g, h, i0, j, k, r1, o1, b1, d1, r2, o2, b2, d2, r3, o3, b3, d3, r4, o4, b4, d4,
    hlay, hp3, hp4, hp5, hp6⟩⟩ := top_units x
  let i : LIn dom := ⟨a, b, c, d, e, f, g, h, i0, j, k, r1, o1, b1, d1, r2, o2, b2, d2, r3, o3, b3, d3, r4, o4, b4, d4⟩
  exact ⟨i, hlay, top_layer_quiet_of x busy F i hlay hp3 hp4 hp5 hp6⟩

open Sparkle.IP.PQC.Proof.SpArbiterTop in
/-- THE LAYER IN THE TOP: at every cycle the layer instance of the generated top satisfies `LInv` (no hypothesis), so
    at most one of its four ports requests (`l_excl`), no port wait sees a signature-memory write (`l_sig_nowrite`),
    and while one port waits the other sub-units are idle and get no command (`l_wait_cmds`). -/
theorem top_layer_inv (x : TIn dom) :
    ∃ i : LIn dom, (tInt x).lay = lU i ∧ ∀ t, LInv (lState i t) := by
  obtain ⟨i, hlay, hq⟩ := top_layer_quiet x (fun _ => false) (fun _ _ _ => [])
  exact ⟨i, hlay, l_inv_circuit i hq⟩

end Sparkle.IP.PQC.Proof.TopLayerInv

#print axioms Sparkle.IP.PQC.Proof.TopLayerInv.l_ports_state
#print axioms Sparkle.IP.PQC.Proof.TopLayerInv.l_state_step
#print axioms Sparkle.IP.PQC.Proof.TopLayerInv.top_layer_quiet_of
#print axioms Sparkle.IP.PQC.Proof.TopLayerInv.top_layer_quiet
#print axioms Sparkle.IP.PQC.Proof.TopLayerInv.top_layer_inv
