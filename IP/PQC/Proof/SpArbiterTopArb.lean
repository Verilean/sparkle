/-
  IP.PQC.Proof.SpArbiterTopArb — the 7-client arbiter of the signer top as an `Arb dom 3`, generic in the view
  `V : TInt dom` of the top's internal signals (notes/pqc/shared-sponge.md, section 14). Nothing here reads the
  generated circuit: IP/PQC/Proof/SpArbiterTop.lean proves `TF V` and the port facts for the generated top.

  * `tArb V busy F`: registers, sponge ports, clients 0..6 = keygen, digest, FORS, layer e/s/p/l (index 7 unused).
  * `tArb_spec_of : TF V → (tArb V busy F).Spec`, `tArb_sel` / `tArb_none` (`hsel` / `hnone` for n = 7),
    `tArb_transparency` (`Arb.transparency_N`, n = 7, w = 3).
  * Per unit: `tArb_clients` (client k reads the unit's own request outputs), `port_eq` (the unit's port = the
    arbiter's view of client k), `port_wait` (nothing while waiting), `port_outs` / `port_ins` (the response and
    accepted bytes are those on the unit's own port), `client_transparency` (each answered request returns
    `F ds len ins` of its own request, the same list as any dedicated sponge with the same contract).
  Hypotheses that remain are explicit arguments: `hS : _.S.OK` (the abstract sponge contract), the per-request
  premises of `transparency`.
-/
import IP.PQC.SignerTopHWSharedAllKept3Tm
import IP.PQC.Proof.SpArbiter

set_option linter.unusedVariables false

namespace Sparkle.IP.PQC.Proof.SpArbiterTopArb

open Sparkle.Core Sparkle.Core.Domain Sparkle.Core.Signal
open Sparkle.IP.PQC.Proof.SpArbiter
open Sparkle.IP.PQC.SignerTopHWSharedAllKept3Tm (SignerOut)

/-- The internal signals of the signer top that the arbiter bridge reads (filled from the generated top's own
    body by `#cdo_widen`, IP/PQC/Proof/SpArbiterTop.lean). -/
structure TInt (dom : DomainConfig) where
  act : Signal dom Bool
  own : Signal dom (BitVec 3)
  stR : Signal dom Bool
  std : Signal dom Bool
  aDs : Signal dom (BitVec 8)
  aLen : Signal dom (BitVec 16)
  bufV : Signal dom Bool
  bufB : Signal dom (BitVec 8)
  bufL : Signal dom Bool
  endR : Signal dom Bool
  sp : Sparkle.IP.PQC.SpongeHWNarrow.SpongeOut dom
  kg : Sparkle.IP.PQC.KeygenHWKept3PortMem.KeygenOut dom
  dig : Sparkle.IP.PQC.DigestHWPortMem.DigestOut dom
  fors : Sparkle.IP.PQC.ForsSignHWPortMem.ForsSignOut dom
  lay : Sparkle.IP.PQC.HtLayerHWPortMem.HtLayerOut dom
  canGrant : Signal dom Bool
  selIdx : Signal dom (BitVec 3)
  out : SignerOut dom

instance instHasDomainTInt {dom : DomainConfig} : Sparkle.Core.HasDomain (TInt dom) dom := ⟨⟩

variable {dom : DomainConfig}

/-- Client `k` owns the grant. -/
def ownB (V : TInt dom) (k : BitVec 3) (t : Nat) : Bool := V.act.val t && (V.own.val t == k)
/-- The values the arbiter text reads (`selDs`, `selLen`, `pushV`, the owner's byte and last flag). -/
def selDsV (V : TInt dom) (t : Nat) : BitVec 8 :=
  if V.kg.spReq.val t then V.kg.spDs.val t else if V.dig.spReq.val t then V.dig.spDs.val t
  else if V.fors.spReq.val t then V.fors.spDs.val t else if V.lay.eReq.val t then V.lay.eDs.val t
  else if V.lay.sReq.val t then V.lay.sDs.val t else if V.lay.pReq.val t then V.lay.pDs.val t else V.lay.lDs.val t
def selLenV (V : TInt dom) (t : Nat) : BitVec 16 :=
  if V.kg.spReq.val t then V.kg.spLen.val t else if V.dig.spReq.val t then V.dig.spLen.val t
  else if V.fors.spReq.val t then V.fors.spLen.val t else if V.lay.eReq.val t then V.lay.eLen.val t
  else if V.lay.sReq.val t then V.lay.sLen.val t else if V.lay.pReq.val t then V.lay.pLen.val t else V.lay.lLen.val t
def pushT (V : TInt dom) (t : Nat) : Bool :=
  ((((((((((ownB V 0#3 t && V.kg.spInValid.val t) || (ownB V 1#3 t && V.dig.spInValid.val t)) ||
    (ownB V 2#3 t && V.fors.spInValid.val t)) || (ownB V 3#3 t && V.lay.eInValid.val t)) ||
    (ownB V 4#3 t && V.lay.sInValid.val t)) || (ownB V 5#3 t && V.lay.pInValid.val t)) ||
    (ownB V 6#3 t && V.lay.lInValid.val t)) && V.std.val t) && !V.endR.val t) && (!V.bufV.val t || V.sp.inReady.val t))
def byteSel (V : TInt dom) (t : Nat) : BitVec 8 :=
  if ownB V 0#3 t then V.kg.spInByte.val t else if ownB V 1#3 t then V.dig.spInByte.val t
  else if ownB V 2#3 t then V.fors.spInByte.val t else if ownB V 3#3 t then V.lay.eInByte.val t
  else if ownB V 4#3 t then V.lay.sInByte.val t else if ownB V 5#3 t then V.lay.pInByte.val t else V.lay.lInByte.val t
def lastSel (V : TInt dom) (t : Nat) : Bool :=
  if ownB V 0#3 t then V.kg.spInLast.val t else if ownB V 1#3 t then V.dig.spInLast.val t
  else if ownB V 2#3 t then V.fors.spInLast.val t else if ownB V 3#3 t then V.lay.eInLast.val t
  else if ownB V 4#3 t then V.lay.sInLast.val t else if ownB V 5#3 t then V.lay.pInLast.val t else V.lay.lInLast.val t
def reqAny (V : TInt dom) (t : Nat) : Bool :=
  ((((((V.kg.spReq.val t || V.dig.spReq.val t) || V.fors.spReq.val t) || V.lay.eReq.val t) || V.lay.sReq.val t) ||
    V.lay.pReq.val t) || V.lay.lReq.val t)
def selV (V : TInt dom) (t : Nat) : BitVec 3 :=
  if V.kg.spReq.val t then 0#3 else if V.dig.spReq.val t then 1#3 else if V.fors.spReq.val t then 2#3
  else if V.lay.eReq.val t then 3#3 else if V.lay.sReq.val t then 4#3 else if V.lay.pReq.val t then 5#3 else 6#3

/-- The four sponge-port signals a unit receives for client `k`: the generated `rdyX`, `ovX`, `shByte`, `dnX`. -/
def PortOK (V : TInt dom) (k : BitVec 3) (r o dn : Signal dom Bool) (b : Signal dom (BitVec 8)) : Prop :=
  ∀ t, r.val t = (((ownB V k t && V.std.val t) && !V.endR.val t) && (!V.bufV.val t || V.sp.inReady.val t)) ∧
    o.val t = (ownB V k t && V.sp.outValid.val t) ∧ b.val t = V.sp.outByte.val t ∧ dn.val t = (ownB V k t && V.sp.done.val t)


/-- Client index `i` (0 K, 1 D, 2 F, 3 E, 4 S, 5 P, 6 L); index 7 has no client. -/
def pick7 {α : Type} (i : BitVec 3) (a0 a1 a2 a3 a4 a5 a6 a7 : α) : α :=
  if i = 0#3 then a0 else if i = 1#3 then a1 else if i = 2#3 then a2 else if i = 3#3 then a3
  else if i = 4#3 then a4 else if i = 5#3 then a5 else if i = 6#3 then a6 else a7

theorem pick7_val {α : Type} (i : BitVec 3) (a0 a1 a2 a3 a4 a5 a6 a7 : Signal dom α) (t : Nat) :
    (pick7 i a0 a1 a2 a3 a4 a5 a6 a7).val t =
      pick7 i (a0.val t) (a1.val t) (a2.val t) (a3.val t) (a4.val t) (a5.val t) (a6.val t) (a7.val t) := by
  unfold pick7
  repeat' split
  all_goals rfl

theorem bv3_cases (o : BitVec 3) :
    o = 0#3 ∨ o = 1#3 ∨ o = 2#3 ∨ o = 3#3 ∨ o = 4#3 ∨ o = 5#3 ∨ o = 6#3 ∨ o = 7#3 := by
  revert o; decide

/-- The arbiter of a view `V` of the top: its ten registers, the sponge ports (`S`), the seven clients (the units'
    request outputs, index 0..6; index 7 never requests), `sel = selIdx`, `cg = canGrant`. `busy` and `F` are the ghost
    parts of the abstract sponge contract `Svc` (not signals of the circuit). -/
def tArb (V : TInt dom) (busy : Nat → Bool) (F : BitVec 8 → BitVec 16 → List (BitVec 8 × Bool) → List (BitVec 8)) :
    Arb dom 3 :=
  { S := { start := V.stR, ds := V.aDs, len := V.aLen, inV := V.bufV, inB := V.bufB, inL := V.bufL,
           inReady := V.sp.inReady, outValid := V.sp.outValid, outByte := V.sp.outByte, done := V.sp.done,
           busy := busy, F := F }
    act := V.act, own := V.own, stR := V.stR, std := V.std, aDs := V.aDs, aLen := V.aLen,
    bufV := V.bufV, bufB := V.bufB, bufL := V.bufL, endR := V.endR
    req := fun i => pick7 i V.kg.spReq V.dig.spReq V.fors.spReq V.lay.eReq V.lay.sReq V.lay.pReq V.lay.lReq (Signal.pure false)
    cDs := fun i => pick7 i V.kg.spDs V.dig.spDs V.fors.spDs V.lay.eDs V.lay.sDs V.lay.pDs V.lay.lDs (Signal.pure 0#8)
    cLen := fun i => pick7 i V.kg.spLen V.dig.spLen V.fors.spLen V.lay.eLen V.lay.sLen V.lay.pLen V.lay.lLen (Signal.pure 0#16)
    cInValid := fun i => pick7 i V.kg.spInValid V.dig.spInValid V.fors.spInValid V.lay.eInValid V.lay.sInValid
      V.lay.pInValid V.lay.lInValid (Signal.pure false)
    cInByte := fun i => pick7 i V.kg.spInByte V.dig.spInByte V.fors.spInByte V.lay.eInByte V.lay.sInByte
      V.lay.pInByte V.lay.lInByte (Signal.pure 0#8)
    cInLast := fun i => pick7 i V.kg.spInLast V.dig.spInLast V.fors.spInLast V.lay.eInLast V.lay.sInLast
      V.lay.pInLast V.lay.lInLast (Signal.pure false)
    sel := V.selIdx
    cg := V.canGrant }

/-- The register equations of the arbiter part of a view, as the generated text states them (section 4). -/
structure TF (V : TInt dom) : Prop where
  act0 : V.act.val 0 = false
  stR0 : V.stR.val 0 = false
  std0 : V.std.val 0 = false
  bufV0 : V.bufV.val 0 = false
  actS : ∀ t, V.act.val (t + 1) = (if V.canGrant.val t then true else if V.sp.done.val t then false else V.act.val t)
  ownS : ∀ t, V.own.val (t + 1) = (if V.canGrant.val t then V.selIdx.val t else V.own.val t)
  stRS : ∀ t, V.stR.val (t + 1) = V.canGrant.val t
  stdS : ∀ t, V.std.val (t + 1) = (if V.stR.val t then true else if V.sp.done.val t then false else V.std.val t)
  dsS : ∀ t, V.aDs.val (t + 1) = (if V.canGrant.val t then selDsV V t else V.aDs.val t)
  lenS : ∀ t, V.aLen.val (t + 1) = (if V.canGrant.val t then selLenV V t else V.aLen.val t)
  bufVS : ∀ t, V.bufV.val (t + 1) = (if pushT V t then true else (V.bufV.val t && !V.sp.inReady.val t))
  bufBS : ∀ t, V.bufB.val (t + 1) = (if pushT V t then byteSel V t else V.bufB.val t)
  bufLS : ∀ t, V.bufL.val (t + 1) = (if pushT V t then lastSel V t else V.bufL.val t)
  endS : ∀ t, V.endR.val (t + 1) = (if V.canGrant.val t then false else if (pushT V t && lastSel V t) then true else V.endR.val t)
  cg : ∀ t, V.canGrant.val t = (!V.act.val t && reqAny V t)
  sel : ∀ t, V.selIdx.val t = selV V t

/-! ## Algebra of the 7-way selection -/

theorem push_eq7 (o : BitVec 3) (act std e bv r v0 v1 v2 v3 v4 v5 v6 : Bool) :
    ((((act && pick7 o v0 v1 v2 v3 v4 v5 v6 false) && std) && !e) && (!bv || r)) =
      (((((((((((act && (o == 0#3)) && v0) || ((act && (o == 1#3)) && v1)) || ((act && (o == 2#3)) && v2)) ||
        ((act && (o == 3#3)) && v3)) || ((act && (o == 4#3)) && v4)) || ((act && (o == 5#3)) && v5)) ||
        ((act && (o == 6#3)) && v6)) && std) && !e) && (!bv || r)) := by
  rcases bv3_cases o with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> cases act <;> simp [pick7]

theorem sel_eq7 {α : Type} (o : BitVec 3) (act p : Bool) (a0 a1 a2 a3 a4 a5 a6 a7 z : α)
    (hp : p = true → act = true ∧ o ≠ 7#3) :
    (if p = true then pick7 o a0 a1 a2 a3 a4 a5 a6 a7 else z) =
      (if p = true then (if (act && (o == 0#3)) = true then a0 else if (act && (o == 1#3)) = true then a1
        else if (act && (o == 2#3)) = true then a2 else if (act && (o == 3#3)) = true then a3
        else if (act && (o == 4#3)) = true then a4 else if (act && (o == 5#3)) = true then a5 else a6) else z) := by
  by_cases h : p = true
  · obtain ⟨ha, ho⟩ := hp h
    simp only [h, ↓reduceIte, ha]
    rcases bv3_cases o with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [pick7] at ho ⊢
  · simp [h]

theorem cg_iff7 (a r0 r1 r2 r3 r4 r5 r6 : Bool) :
    (!a && ((((((r0 || r1) || r2) || r3) || r4) || r5) || r6)) = true ↔
      (a = false ∧ ∃ i : BitVec 3, pick7 i r0 r1 r2 r3 r4 r5 r6 false = true) := by
  constructor
  · intro h
    simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h
    obtain ⟨ha, h⟩ := h
    refine ⟨ha, ?_⟩
    rcases h with (((((h | h) | h) | h) | h) | h) | h
    · exact ⟨0#3, by simp [pick7, h]⟩
    · exact ⟨1#3, by simp [pick7, h]⟩
    · exact ⟨2#3, by simp [pick7, h]⟩
    · exact ⟨3#3, by simp [pick7, h]⟩
    · exact ⟨4#3, by simp [pick7, h]⟩
    · exact ⟨5#3, by simp [pick7, h]⟩
    · exact ⟨6#3, by simp [pick7, h]⟩
  · rintro ⟨ha, i, hi⟩
    rcases bv3_cases i with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [pick7] at hi <;> simp [ha, hi]

theorem selv_pick {α : Type} (r0 r1 r2 r3 r4 r5 : Bool) (a0 a1 a2 a3 a4 a5 a6 z : α) :
    pick7 (if r0 then 0#3 else if r1 then 1#3 else if r2 then 2#3 else if r3 then 3#3 else if r4 then 4#3
      else if r5 then 5#3 else 6#3) a0 a1 a2 a3 a4 a5 a6 z =
    (if r0 then a0 else if r1 then a1 else if r2 then a2 else if r3 then a3 else if r4 then a4 else if r5 then a5 else a6) := by
  cases r0 <;> cases r1 <;> cases r2 <;> cases r3 <;> cases r4 <;> cases r5 <;> rfl

theorem prio7 (r0 r1 r2 r3 r4 r5 : Bool) (r6 r7 : Bool) :
    (if r0 then 0#3 else if r1 then 1#3 else if r2 then 2#3 else if r3 then 3#3 else if r4 then 4#3
      else if r5 then 5#3 else 6#3) =
    BitVec.ofNat 3 (Arb.prioAux
      (fun j => pick7 (BitVec.ofNat 3 j) r0 r1 r2 r3 r4 r5 r6 r7) 0 (7 - 1)) := by
  simp only [Arb.prioAux]
  cases r0 <;> cases r1 <;> cases r2 <;> cases r3 <;> cases r4 <;> cases r5 <;> rfl

/-! ## 6. `Arb.Spec` for the arbiter of the top (generic in the view: any view satisfying `TF`) -/

/-- From the register equations of the generated text (`TF`) to the register equations `Arb.Spec` of the arbiter
    proof, for the 7-client arbiter. -/
theorem tArb_spec_of (V : TInt dom) (hf : TF V) (busy : Nat → Bool)
    (F : BitVec 8 → BitVec 16 → List (BitVec 8 × Bool) → List (BitVec 8)) : (tArb V busy F).Spec := by
  have hpush : ∀ t, (tArb V busy F).pushV t = pushT V t := by
    intro t
    simp only [Arb.pushV, Arb.shRdy, tArb, pick7_val]
    exact push_eq7 _ _ _ _ _ _ _ _ _ _ _ _ _
  have hpush' : ∀ t, (tArb V busy F).pushV t = true → V.act.val t = true ∧ V.own.val t ≠ 7#3 := by
    intro t hp
    simp only [Arb.pushV, Arb.shRdy, tArb, pick7_val, Bool.and_eq_true] at hp
    obtain ⟨⟨⟨⟨ha, hv⟩, _⟩, _⟩, _⟩ := hp
    refine ⟨ha, fun ho => ?_⟩
    rw [ho] at hv
    exact Bool.false_ne_true hv
  refine
    { wStart := fun t => rfl, wDs := fun t => rfl, wLen := fun t => rfl, wInV := fun t => rfl, wInB := fun t => rfl,
      wInL := fun t => rfl, cgDef := ?_, act0 := hf.act0, stR0 := hf.stR0, std0 := hf.std0, bufV0 := hf.bufV0,
      actS := hf.actS, ownS := hf.ownS, stRS := hf.stRS, stdS := hf.stdS, dsS := ?_, lenS := ?_, bufVS := ?_,
      bufBS := ?_, bufLS := ?_, endS := ?_ }
  · intro t
    show V.canGrant.val t = true ↔ (V.act.val t = false ∧ ∃ i, (pick7 i V.kg.spReq V.dig.spReq V.fors.spReq V.lay.eReq
      V.lay.sReq V.lay.pReq V.lay.lReq (Signal.pure false)).val t = true)
    simp only [hf.cg t, reqAny, pick7_val]
    exact cg_iff7 _ _ _ _ _ _ _ _
  · intro t
    show V.aDs.val (t + 1) = (if V.canGrant.val t = true then (pick7 (V.selIdx.val t) V.kg.spDs V.dig.spDs V.fors.spDs
      V.lay.eDs V.lay.sDs V.lay.pDs V.lay.lDs (Signal.pure 0#8)).val t else V.aDs.val t)
    rw [hf.dsS t, pick7_val, hf.sel t, selV, selv_pick]
    rfl
  · intro t
    show V.aLen.val (t + 1) = (if V.canGrant.val t = true then (pick7 (V.selIdx.val t) V.kg.spLen V.dig.spLen V.fors.spLen
      V.lay.eLen V.lay.sLen V.lay.pLen V.lay.lLen (Signal.pure 0#16)).val t else V.aLen.val t)
    rw [hf.lenS t, pick7_val, hf.sel t, selV, selv_pick]
    rfl
  · intro t
    show V.bufV.val (t + 1) = (if (tArb V busy F).pushV t = true then true else (V.bufV.val t && !V.sp.inReady.val t))
    rw [hpush t, hf.bufVS t]
  · intro t
    show V.bufB.val (t + 1) = (if (tArb V busy F).pushV t = true then (pick7 (V.own.val t) V.kg.spInByte V.dig.spInByte
      V.fors.spInByte V.lay.eInByte V.lay.sInByte V.lay.pInByte V.lay.lInByte (Signal.pure 0#8)).val t else V.bufB.val t)
    rw [pick7_val, sel_eq7 _ (V.act.val t) _ _ _ _ _ _ _ _ _ _ (hpush' t), hpush t, hf.bufBS t]
    rfl
  · intro t
    show V.bufL.val (t + 1) = (if (tArb V busy F).pushV t = true then (pick7 (V.own.val t) V.kg.spInLast V.dig.spInLast
      V.fors.spInLast V.lay.eInLast V.lay.sInLast V.lay.pInLast V.lay.lInLast (Signal.pure false)).val t else V.bufL.val t)
    rw [pick7_val, sel_eq7 _ (V.act.val t) _ _ _ _ _ _ _ _ _ _ (hpush' t), hpush t, hf.bufLS t]
    rfl
  · intro t
    show V.endR.val (t + 1) = (if V.canGrant.val t = true then false else if ((tArb V busy F).pushV t && (pick7 (V.own.val t)
      V.kg.spInLast V.dig.spInLast V.fors.spInLast V.lay.eInLast V.lay.sInLast V.lay.pInLast V.lay.lInLast
      (Signal.pure false)).val t) = true then true else V.endR.val t)
    have hl : ((tArb V busy F).pushV t && (pick7 (V.own.val t) V.kg.spInLast V.dig.spInLast V.fors.spInLast V.lay.eInLast
        V.lay.sInLast V.lay.pInLast V.lay.lInLast (Signal.pure false)).val t) = (pushT V t && lastSel V t) := by
      have := sel_eq7 (V.own.val t) (V.act.val t) ((tArb V busy F).pushV t) (V.kg.spInLast.val t) (V.dig.spInLast.val t)
        (V.fors.spInLast.val t) (V.lay.eInLast.val t) (V.lay.sInLast.val t) (V.lay.pInLast.val t) (V.lay.lInLast.val t)
        false false (hpush' t)
      rw [pick7_val, ← hpush t]
      cases hp : (tArb V busy F).pushV t
      · rfl
      · rw [hp] at this
        simp only [↓reduceIte] at this
        exact this
    rw [hl, hf.endS t]

/-- The `hsel` hypothesis of `Arb.transparency_N` for `n = 7`: the generated select is the priority chain. -/
theorem tArb_sel (V : TInt dom) (hf : TF V) busy F (t : Nat) :
    (tArb V busy F).sel.val t =
      BitVec.ofNat 3 (Arb.prioAux (fun j => ((tArb V busy F).req (BitVec.ofNat 3 j)).val t) 0 (7 - 1)) := by
  show V.selIdx.val t = _
  rw [hf.sel t]
  simp only [tArb, pick7_val]
  exact prio7 _ _ _ _ _ _ _ _

/-- No client index `≥ 7` ever requests (the `hnone` hypothesis of `Arb.transparency_N`). -/
theorem tArb_none (V : TInt dom) busy F (t : Nat) (j : BitVec 3) (hj : 7 ≤ j.toNat) :
    ((tArb V busy F).req j).val t = false := by
  rcases bv3_cases j with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | rfl | (simp at hj)

/-! ## 7. What each unit sees: its client index, its port, its wait, and its responses -/

/-- The client of index `k` reads exactly the unit's own request outputs (definitional). -/
theorem tArb_clients (V : TInt dom) busy F :
    let A := tArb V busy F
    (A.req 0#3 = V.kg.spReq ∧ A.cDs 0#3 = V.kg.spDs ∧ A.cLen 0#3 = V.kg.spLen ∧ A.cInValid 0#3 = V.kg.spInValid ∧
      A.cInByte 0#3 = V.kg.spInByte ∧ A.cInLast 0#3 = V.kg.spInLast) ∧
    (A.req 1#3 = V.dig.spReq ∧ A.cDs 1#3 = V.dig.spDs ∧ A.cLen 1#3 = V.dig.spLen ∧ A.cInValid 1#3 = V.dig.spInValid ∧
      A.cInByte 1#3 = V.dig.spInByte ∧ A.cInLast 1#3 = V.dig.spInLast) ∧
    (A.req 2#3 = V.fors.spReq ∧ A.cDs 2#3 = V.fors.spDs ∧ A.cLen 2#3 = V.fors.spLen ∧ A.cInValid 2#3 = V.fors.spInValid ∧
      A.cInByte 2#3 = V.fors.spInByte ∧ A.cInLast 2#3 = V.fors.spInLast) ∧
    (A.req 3#3 = V.lay.eReq ∧ A.cDs 3#3 = V.lay.eDs ∧ A.cLen 3#3 = V.lay.eLen ∧ A.cInValid 3#3 = V.lay.eInValid ∧
      A.cInByte 3#3 = V.lay.eInByte ∧ A.cInLast 3#3 = V.lay.eInLast) ∧
    (A.req 4#3 = V.lay.sReq ∧ A.cDs 4#3 = V.lay.sDs ∧ A.cLen 4#3 = V.lay.sLen ∧ A.cInValid 4#3 = V.lay.sInValid ∧
      A.cInByte 4#3 = V.lay.sInByte ∧ A.cInLast 4#3 = V.lay.sInLast) ∧
    (A.req 5#3 = V.lay.pReq ∧ A.cDs 5#3 = V.lay.pDs ∧ A.cLen 5#3 = V.lay.pLen ∧ A.cInValid 5#3 = V.lay.pInValid ∧
      A.cInByte 5#3 = V.lay.pInByte ∧ A.cInLast 5#3 = V.lay.pInLast) ∧
    (A.req 6#3 = V.lay.lReq ∧ A.cDs 6#3 = V.lay.lDs ∧ A.cLen 6#3 = V.lay.lLen ∧ A.cInValid 6#3 = V.lay.lInValid ∧
      A.cInByte 6#3 = V.lay.lInByte ∧ A.cInLast 6#3 = V.lay.lInLast) := by
  intro A
  and_intros <;> rfl

/-- (a) The four sponge-port signals a unit is called with (`PortOK`) ARE the arbiter's views of client `k`:
    `inReady = A.rdy k`, `outValid = A.ov k`, `outByte = A.S.outByte`, `done = A.dn k`, at every cycle. -/
theorem port_eq (V : TInt dom) busy F (k : BitVec 3) (r o dn : Signal dom Bool) (b : Signal dom (BitVec 8))
    (h : PortOK V k r o dn b) (t : Nat) :
    r.val t = (tArb V busy F).rdy k t ∧ o.val t = (tArb V busy F).ov k t ∧
    b.val t = (tArb V busy F).S.outByte.val t ∧ dn.val t = (tArb V busy F).dn k t := by
  obtain ⟨h1, h2, h3, h4⟩ := h t
  refine ⟨?_, ?_, h3, ?_⟩
  · rw [h1]; rfl
  · rw [h2]; rfl
  · rw [h4]; rfl

/-- (b) The wait: a unit whose client does not own the grant sees no `inReady`, no `outValid`, no `done` on its
    port (and at most one unit sees each of them in any cycle: `Arb.excl_rdy`, `excl_ov`, `excl_dn`). -/
theorem port_wait (V : TInt dom) busy F (k : BitVec 3) (r o dn : Signal dom Bool) (b : Signal dom (BitVec 8))
    (h : PortOK V k r o dn b) (t : Nat) (hw : (tArb V busy F).own_ k t = false) :
    r.val t = false ∧ o.val t = false ∧ dn.val t = false := by
  obtain ⟨e1, e2, -, e4⟩ := port_eq V busy F k r o dn b h t
  obtain ⟨w1, w2, w3⟩ := Arb.waiting_silent (A := tArb V busy F) k t hw
  exact ⟨e1.trans w1, e2.trans w2, e4.trans w3⟩

/-- The response bytes of client `k` over a window are the bytes on the unit's own port (`o`, `b`). -/
theorem port_outs (V : TInt dom) busy F (k : BitVec 3) (r o dn : Signal dom Bool) (b : Signal dom (BitVec 8))
    (h : PortOK V k r o dn b) (a n : Nat) :
    (tArb V busy F).cOuts k a n = acc (fun t => o.val t) (fun t => b.val t) a n := by
  apply acc_congr
  intro j hj
  obtain ⟨-, e2, e3, -⟩ := port_eq V busy F k r o dn b h (a + j)
  exact ⟨e2.symm, fun _ => e3.symm⟩

/-- The accepted input bytes of client `k` over a window are those the unit offered while its own port's `inReady`
    (`r`) was high. -/
theorem port_ins (V : TInt dom) busy F (k : BitVec 3) (r o dn : Signal dom Bool) (b : Signal dom (BitVec 8))
    (h : PortOK V k r o dn b) (a n : Nat) :
    (tArb V busy F).cIns k a n = acc (fun t => r.val t && ((tArb V busy F).cInValid k).val t)
      (fun t => (((tArb V busy F).cInByte k).val t, ((tArb V busy F).cInLast k).val t)) a n := by
  apply acc_congr
  intro j hj
  obtain ⟨e1, -, -, -⟩ := port_eq V busy F k r o dn b h (a + j)
  exact ⟨by rw [e1], fun _ => rfl⟩

/-- `Arb.transparency_N` for the 7-client arbiter of any view satisfying `TF`. -/
theorem tArb_transparency (V : TInt dom) (hf : TF V) (busy : Nat → Bool)
    (F : BitVec 8 → BitVec 16 → List (BitVec 8 × Bool) → List (BitVec 8)) (hS : (tArb V busy F).S.OK)
    (g d : Nat) (hg : (tArb V busy F).cg.val g = true) (hclean : (tArb V busy F).bufV.val g = false)
    (hge : g + 1 ≤ d) (hd : (tArb V busy F).S.done.val d = true)
    (hfirst : ∀ t, g + 1 ≤ t → t < d → (tArb V busy F).S.done.val t = false)
    (hwf : Svc.WF ((tArb V busy F).cIns ((tArb V busy F).sel.val g) (g + 1) (d - g))) :
    let A := tArb V busy F
    (A.req (A.sel.val g)).val g = true ∧
    (∀ j : BitVec 3, j.toNat < (A.sel.val g).toNat → (A.req j).val g = false) ∧
    A.cOuts (A.sel.val g) (g + 1) (d - g)
        = A.S.F ((A.cDs (A.sel.val g)).val g) ((A.cLen (A.sel.val g)).val g) (A.cIns (A.sel.val g) (g + 1) (d - g)) ∧
    A.S.ins (g + 1) (d - g) = A.cIns (A.sel.val g) (g + 1) (d - g) ∧
    A.bufV.val (d + 1) = false :=
  Arb.transparency_N (tArb_spec_of V hf busy F) hS 7 (by decide) (by decide)
    (fun t j hj => tArb_none V busy F t j hj) (fun t => tArb_sel V hf busy F t) g d hg hclean hge hd hfirst hwf

/-- (c) Per client: a request of client `k` granted at `g` (the arbiter selects `k`) and answered by the first `done`
    at `d` returns to `k` exactly `F ds len ins` of `k`'s OWN latched domain byte / length and of the bytes `k` itself
    got accepted; and it is the same list a DEDICATED sponge `S'` returns for the same request, for any `S'` that
    satisfies the same contract (`Svc.OK`, same result function `F`) and is given the same `ds`, `len` and accepted
    input list (whatever its latency or wait states). -/
theorem client_transparency (V : TInt dom) (hf : TF V) (busy : Nat → Bool)
    (F : BitVec 8 → BitVec 16 → List (BitVec 8 × Bool) → List (BitVec 8)) (hS : (tArb V busy F).S.OK)
    (k : BitVec 3) (g d : Nat) (hg : (tArb V busy F).cg.val g = true) (hk : (tArb V busy F).sel.val g = k)
    (hclean : (tArb V busy F).bufV.val g = false)
    (hge : g + 1 ≤ d) (hd : (tArb V busy F).S.done.val d = true)
    (hfirst : ∀ t, g + 1 ≤ t → t < d → (tArb V busy F).S.done.val t = false)
    (hwf : Svc.WF ((tArb V busy F).cIns k (g + 1) (d - g))) :
    let A := tArb V busy F
    (A.req k).val g = true ∧
    A.cOuts k (g + 1) (d - g) = F ((A.cDs k).val g) ((A.cLen k).val g) (A.cIns k (g + 1) (d - g)) ∧
    A.S.ins (g + 1) (d - g) = A.cIns k (g + 1) (d - g) ∧
    (∀ (S' : Svc dom) (t0 d' : Nat), S'.OK → S'.F = F → S'.start.val t0 = true → S'.busy t0 = false → t0 ≤ d' →
      S'.done.val d' = true → (∀ t, t0 ≤ t → t < d' → S'.done.val t = false) →
      S'.ds.val t0 = (A.cDs k).val g → S'.len.val t0 = (A.cLen k).val g →
      S'.ins t0 (d' + 1 - t0) = A.cIns k (g + 1) (d - g) →
      S'.outs t0 (d' + 1 - t0) = A.cOuts k (g + 1) (d - g)) := by
  subst hk
  obtain ⟨h1, -, h3, h4, -⟩ := tArb_transparency V hf busy F hS g d hg hclean hge hd hfirst hwf
  refine ⟨h1, h3, h4, ?_⟩
  intro S' t0 d' hS' hF hst hbz hle hdn hfr hds hln hins
  have := hS'.func t0 d' hst hbz hle hdn hfr (by rw [hins]; exact hwf)
  rw [this, hF, hds, hln, hins, h3]
  rfl

end Sparkle.IP.PQC.Proof.SpArbiterTopArb

#print axioms Sparkle.IP.PQC.Proof.SpArbiterTopArb.tArb_spec_of
#print axioms Sparkle.IP.PQC.Proof.SpArbiterTopArb.tArb_sel
#print axioms Sparkle.IP.PQC.Proof.SpArbiterTopArb.tArb_none
#print axioms Sparkle.IP.PQC.Proof.SpArbiterTopArb.tArb_transparency
#print axioms Sparkle.IP.PQC.Proof.SpArbiterTopArb.tArb_clients
#print axioms Sparkle.IP.PQC.Proof.SpArbiterTopArb.port_eq
#print axioms Sparkle.IP.PQC.Proof.SpArbiterTopArb.port_wait
#print axioms Sparkle.IP.PQC.Proof.SpArbiterTopArb.port_outs
#print axioms Sparkle.IP.PQC.Proof.SpArbiterTopArb.port_ins
#print axioms Sparkle.IP.PQC.Proof.SpArbiterTopArb.client_transparency
