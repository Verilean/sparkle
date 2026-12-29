/-
  IP.PQC.Proof.TopSeqView — a SECOND widened view of the generated 7-client signer top
  (`signerTopHWSharedAllKept3Tm`), exposing the top's own SEQUENCER (notes/pqc/shared-sponge.md, section 15.11).

  The first view `TInt` (IP/PQC/Proof/SpArbiterTop.lean) exposes the arbiter registers and the unit instances. This
  one (`TSeq`) exposes, read BY NAME from the binders in scope at the generated `return` (no text copied for them):
  the sequencer registers `stR`, `segR`, `cR`, `aR`, `lyR`, `kdR`, `bkR`, `capR`, `keyValidR`, `outValidR`; the lets
  the sequencer's next state and the units' command / read-port arguments are built from (`idle`, `isKG_S`, `isKG_W`,
  `isRD`, `isL_S`, `stNew`, `sweepEnd`, the command lets, `stEnd`, `cpEnd`, `outLastV`, `doneLast`, `seedFull`, the
  layer's load lets, the eleven port lets of keygen and the layer, `shByte`); the unit instances `kg`, `dig`, `fors`,
  `lay`. Every fact below is `Eq.refl`, checked by the kernel (`kernel_rfl`) against the generated register writes.

  * `sq_regs`, `sq_next`, `sq_init`: the registers `stR`, `kdR`, `keyValidR` of the view are state slots 0, 14, 21;
    the next state of those slots is `stNew`, `kg.rdData`, the generated `keyValidR` line; reset values 0 / false.
  * `sq_comb`: the state-decode lets (`idle` = `stR == 1`, `isKG_S` = 2, `isKG_W` = 3, `isRD` = 4, `isL_S` = 15), the
    command lets, `doneLast`, and `stNew` = `stNext` (a value-level transcription of the generated `stNew` mux chain).
  * `sq_kg`, `sq_lay`: the view's keygen and layer instances ARE `kU (kIn0 ..)` / `lU (lIn0 ..)`, with EXPLICIT input
    records built from the view's fields: keygen's `start` = `isKG_S`, `loadEn` = `idle &&& loadEn`, its read inputs
    `Signal.mux isRD .. lay.kRdLevel` (etc.); the layer's `start` = `isL_S`, its `kRdData` = `kdR` (15.10.3 (c)).
  * `sq_ports`: the port arguments satisfy `PortOK` for clients 0 and 3..6 (as `tunits`, but for these explicit
    records), and `sq_same`: the two views agree on `kg`, `lay` (the same lets of the same body).
  NOT PROVED HERE: anything about the units' behaviour (see TopSeqInv.lean).
-/
import IP.PQC.Proof.SpArbiterCausal
import IP.PQC.Proof.KeygenLink
import IP.PQC.Proof.LayerLink
import IP.PQC.Proof.ForsLink

set_option linter.unusedVariables false

namespace Sparkle.IP.PQC.Proof.TopSeqView

open Sparkle.Core Sparkle.Core.Domain Sparkle.Core.Signal
open Sparkle.IP.PQC.Proof.SpArbiterTopArb Sparkle.IP.PQC.Proof.SpArbiterTop
open Sparkle.IP.PQC.Proof.SpArbiterBridge (nextOf viewOf)
open Sparkle.IP.PQC.Proof.KeygenLink (KIn kU)
open Sparkle.IP.PQC.Proof.LayerLink (LIn lU)

noncomputable section

/-- The sequencer view of the top. -/
structure TSeq (dom : DomainConfig) where
  stR : Signal dom (BitVec 5)
  segR : Signal dom (BitVec 3)
  cR : Signal dom (BitVec 8)
  aR : Signal dom (BitVec 12)
  lyR : Signal dom (BitVec 2)
  kdR : Signal dom (BitVec 8)
  bkR : Signal dom (BitVec 4)
  capR : Signal dom (BitVec 33)
  idxSh : Signal dom (BitVec 176)
  nTR : Signal dom (BitVec 5)
  keyValidR : Signal dom Bool
  outValidR : Signal dom Bool
  idle : Signal dom Bool
  isKG_S : Signal dom Bool
  isKG_W : Signal dom Bool
  isRD : Signal dom Bool
  isL_S : Signal dom Bool
  isLD_F : Signal dom Bool
  isLD_I : Signal dom Bool
  isF_S : Signal dom Bool
  isCP_F : Signal dom Bool
  forsByte : Signal dom (BitVec 8)
  treeF : Signal dom (BitVec 64)
  leafF : Signal dom (BitVec 32)
  rdyF : Signal dom Bool
  ovF : Signal dom Bool
  dnF : Signal dom Bool
  stNew : Signal dom (BitVec 5)
  sweepEnd : Signal dom Bool
  cmdClr : Signal dom Bool
  cmdKgAny : Signal dom Bool
  cmdKg : Signal dom Bool
  cmdKgNo : Signal dom Bool
  cmdSign : Signal dom Bool
  cmdSignOk : Signal dom Bool
  cmdSignNo : Signal dom Bool
  stEnd : Signal dom Bool
  cpEnd : Signal dom Bool
  outLastV : Signal dom Bool
  doneLast : Signal dom Bool
  seedFull : Signal dom Bool
  layLd : Signal dom Bool
  layByte : Signal dom (BitVec 8)
  layMLd : Signal dom Bool
  treeL : Signal dom (BitVec 64)
  leafL : Signal dom (BitVec 32)
  hL : Signal dom (BitVec 5)
  shByte : Signal dom (BitVec 8)
  rdyK : Signal dom Bool
  ovK : Signal dom Bool
  dnK : Signal dom Bool
  rdyE : Signal dom Bool
  ovE : Signal dom Bool
  dnE : Signal dom Bool
  rdyS : Signal dom Bool
  ovS : Signal dom Bool
  dnS : Signal dom Bool
  rdyP : Signal dom Bool
  ovP : Signal dom Bool
  dnP : Signal dom Bool
  rdyL : Signal dom Bool
  ovL : Signal dom Bool
  dnL : Signal dom Bool
  kg : Sparkle.IP.PQC.KeygenHWKept3PortMem.KeygenOut dom
  dig : Sparkle.IP.PQC.DigestHWPortMem.DigestOut dom
  fors : Sparkle.IP.PQC.ForsSignHWPortMem.ForsSignOut dom
  lay : Sparkle.IP.PQC.HtLayerHWPortMem.HtLayerOut dom
  out : Sparkle.IP.PQC.SignerTopHWSharedAllKept3Tm.SignerOut dom

instance instHasDomainTSeq {dom : DomainConfig} : Sparkle.Core.HasDomain (TSeq dom) dom := ⟨⟩

/-! ## 1. `#cdo_widen_rl`: the widening command of CdoRead.lean with register fields

Identical to `#cdo_widen_into` (IP/PQC/Proof/CdoRead.lean) except that the fields listed before `|` are REGISTER
binders (`let r ← Signal.reg ..`), whose live signal is the first projection of the binder (as `#cdo_widen` in
SpArbiterTop.lean does for the arbiter registers). Nothing is copied: a renamed or removed binder is an error. -/

open Lean Elab Command Meta

private def bidx (names : List Name) (n : Name) : Option Nat :=
  names.findIdx? (fun m => m.eraseMacroScopes == n)

private partial def widenRet (wrap : Name) (fields : Array (Name × Bool)) (names : List Name) (r : Expr) :
    Except String Expr := do
  match r with
  | .letE n t v b nd => return .letE n t v (← widenRet wrap fields (n :: names) b) nd
  | .mdata m b => return .mdata m (← widenRet wrap fields names b)
  | _ =>
    let some d := bidx names `dom | throw "no binder `dom`"
    let mut args : Array Expr := #[.bvar d]
    for (f, isReg) in fields do
      let some i := bidx names f | throw s!"no binder `{f}` in scope at the return"
      args := args.push (if isReg then .proj ``Prod 0 (.bvar i) else .bvar i)
    return mkAppN (mkConst (wrap ++ `mk)) (args.push r)

private partial def widenBody (out wrap : Name) (fields : Array (Name × Bool)) (names : List Name) (e : Expr) :
    Except String Expr := do
  if e.isAppOf ``Sparkle.Core.Circuit.next then return e
  if e.isAppOfArity out 1 then return mkApp (mkConst wrap) e.appArg!
  if e.isAppOf ``Sparkle.Core.Circuit.pure' then
    let args := e.getAppArgs
    let n := args.size
    let α ← widenBody out wrap fields names args[n - 2]!
    let r ← widenRet wrap fields names args[n - 1]!
    return mkAppN e.getAppFn ((args.set! (n - 2) α).set! (n - 1) r)
  match e with
  | .app f a => return e.updateApp! (← widenBody out wrap fields names f) (← widenBody out wrap fields names a)
  | .lam n t b _ =>
    return e.updateLambdaE! (← widenBody out wrap fields names t) (← widenBody out wrap fields (n :: names) b)
  | .forallE n t b _ =>
    return e.updateForallE! (← widenBody out wrap fields names t) (← widenBody out wrap fields (n :: names) b)
  | .letE n t v b nd =>
    return .letE n (← widenBody out wrap fields names t) (← widenBody out wrap fields names v)
      (← widenBody out wrap fields (n :: names) b) nd
  | .mdata _ b => return e.updateMData! (← widenBody out wrap fields names b)
  | .proj _ _ b => return e.updateProj! (← widenBody out wrap fields names b)
  | _ => return e

private partial def underLams (f : List Name → Expr → Except String Expr) (names : List Name) (e : Expr) :
    Except String Expr := do
  match e with
  | .lam n t b bi => return .lam n t (← underLams f (n :: names) b) bi
  | _ => f names e

elab "#cdo_widen_rl " src:ident ppSpace dst:ident ppSpace wrap:ident rs:(ppSpace ident)* " | " ls:(ppSpace ident)* :
    command => liftTermElabM do
  let n ← realizeGlobalConstNoOverload src
  let w ← realizeGlobalConstNoOverload wrap
  let ci ← getConstInfoDefn n
  let out ← forallTelescope ci.type fun _ o => pure o.getAppFn.constName!
  let fields := rs.map (fun r => (r.getId, true)) ++ ls.map (fun l => (l.getId, false))
  let r := underLams (fun names e => do
      let e := e.consumeMData
      unless e.isAppOfArity ``Sparkle.Core.runCircuitH 8 do throw "the definition is not `runCircuitH inits body`"
      widenBody out w fields names e.getAppArgs[7]!) [] ci.value
  let v ← match r with
    | .ok v => pure v
    | .error s => throwError "#cdo_widen_rl: {s}"
  let ty ← inferType v
  addDecl (.defnDecl { name := (← getCurrNamespace) ++ dst.getId, levelParams := ci.levelParams, type := ty,
                       value := v, hints := .abbrev, safety := .safe })

#cdo_widen_rl Sparkle.IP.PQC.SignerTopHWSharedAllKept3Tm.signerTopHWSharedAllKept3Tm topBodyS TSeq
  stR segR cR aR lyR kdR bkR capR idxSh nTR keyValidR outValidR |
  idle isKG_S isKG_W isRD isL_S isLD_F isLD_I isF_S isCP_F forsByte treeF leafF rdyF ovF dnF stNew sweepEnd cmdClr cmdKgAny cmdKg cmdKgNo cmdSign cmdSignOk cmdSignNo stEnd cpEnd
  outLastV doneLast seedFull layLd layByte layMLd treeL leafL hL shByte rdyK ovK dnK rdyE ovE dnE rdyS ovS dnS rdyP ovP
  dnP rdyL ovL dnL kg dig fors lay

variable {dom : DomainConfig}

abbrev tBS (x : TIn dom) := topBodyS x.kgStart x.signStart x.clr x.loadEn x.loadData x.mLoadEn x.bIn x.bDig x.hIn x.nTIn x.attemptCap x.outReady
/-- The sequencer view of the top's body at a state signal `live`. -/
abbrev sV (x : TIn dom) (live : Signal dom (HList TS)) : TSeq dom := viewOf (tI x) (tBS x) live
/-- The sequencer view at the top's own state loop (the loop of `top_run`). -/
abbrev tSeq (x : TIn dom) : TSeq dom := sV x (Signal.loop (nextOf (tI x) (tB x)))

/-- State slots 0 (`stR`), 14 (`kdR`), 21 (`keyValidR`) of the top (`TS_eq`). -/
def slSt (s : HList TS) : BitVec 5 := s.1
def slKd (s : HList TS) : BitVec 8 := s.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
def slKv (s : HList TS) : Bool := s.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

set_option maxHeartbeats 256000000 in
set_option maxRecDepth 2000000 in
/-- The registers `stR`, `kdR`, `keyValidR` of the view are the state slots. -/
theorem sq_regs (x : TIn dom) (live : Signal dom (HList TS)) (t : Nat) :
    (sV x live).stR.val t = slSt (live.val t) ∧ (sV x live).kdR.val t = slKd (live.val t) ∧
    (sV x live).keyValidR.val t = slKv (live.val t) := by
  refine ⟨?_, ?_, ?_⟩ <;> kernel_rfl

set_option maxHeartbeats 256000000 in
set_option maxRecDepth 2000000 in
/-- The next state of those slots: `stR <~ stNew`, `kdR <~ kg.rdData`, the generated `keyValidR` line. -/
theorem sq_next (x : TIn dom) (live : Signal dom (HList TS)) (t : Nat) :
    let V := sV x live
    slSt ((tN x live).val (t + 1)) = V.stNew.val t ∧ slKd ((tN x live).val (t + 1)) = V.kg.rdData.val t ∧
    slKv ((tN x live).val (t + 1)) =
      (if V.cmdClr.val t then false else if (V.idle.val t && x.loadEn.val t) then false else
       if V.cmdKg.val t then false else if (V.isKG_W.val t && V.kg.done.val t) then true else V.keyValidR.val t) := by
  intro V
  refine ⟨?_, ?_, ?_⟩ <;> kernel_rfl

set_option maxHeartbeats 256000000 in
set_option maxRecDepth 2000000 in
/-- Reset values. -/
theorem sq_init (x : TIn dom) (live : Signal dom (HList TS)) :
    slSt ((tN x live).val 0) = 0#5 ∧ slKv ((tN x live).val 0) = false := by
  refine ⟨?_, ?_⟩ <;> kernel_rfl

/-- The generated `stNew` mux chain at one cycle, its conditions given as values (transcription; `sq_comb` checks it
    against the generated text by kernel `rfl`). States: 0 SWP, 1 IDLE, 2 KG_S, 3 KG_W, 4 RD, 5 LD_D, 6 LD_F, 7 D_S,
    8 D_W, 9 LD_I, 10 F_S, 11 F_W, 12 CP_R, 13 CP_F, 14 LD_L, 15 L_S, 16 L_W, 17 CP_L, 18 OUT, 19 ERR. -/
def stNext (st : BitVec 5) (swEnd cClr cKg cSOk cSNo cKNo kgDone sEnd dFound dFail fDone cpE lDone lFail ly2 dLast : Bool) :
    BitVec 5 :=
  if (st == 0#5 && swEnd) then 1#5 else if cClr then 0#5 else if cKg then 2#5 else if cSOk then 4#5 else
  if cSNo then 19#5 else if cKNo then 19#5 else if st == 2#5 then 3#5 else if (st == 3#5 && kgDone) then 1#5 else
  if (st == 4#5 && sEnd) then 5#5 else if (st == 5#5 && sEnd) then 6#5 else if (st == 6#5 && sEnd) then 7#5 else
  if st == 7#5 then 8#5 else if (st == 8#5 && dFound) then 9#5 else if (st == 8#5 && dFail) then 19#5 else
  if (st == 9#5 && sEnd) then 10#5 else if st == 10#5 then 11#5 else if (st == 11#5 && fDone) then 12#5 else
  if (st == 12#5 && sEnd) then 13#5 else if (st == 13#5 && cpE) then 14#5 else if (st == 14#5 && sEnd) then 15#5 else
  if st == 15#5 then 16#5 else if (st == 16#5 && lDone) then 17#5 else if (st == 16#5 && lFail) then 19#5 else
  if ((st == 17#5 && cpE) && ly2) then 18#5 else if (st == 17#5 && cpE) then 14#5 else if dLast then 0#5 else
  if st == 19#5 then 0#5 else st

set_option maxHeartbeats 256000000 in
set_option maxRecDepth 2000000 in
/-- The state decode, the command lets, `doneLast` and `stNew` of the view (kernel `rfl`). -/
theorem sq_comb (x : TIn dom) (live : Signal dom (HList TS)) (t : Nat) :
    let V := sV x live
    V.idle.val t = (V.stR.val t == 1#5) ∧ V.isKG_S.val t = (V.stR.val t == 2#5) ∧
    V.isKG_W.val t = (V.stR.val t == 3#5) ∧ V.isRD.val t = (V.stR.val t == 4#5) ∧
    V.isL_S.val t = (V.stR.val t == 15#5) ∧
    V.cmdClr.val t = (V.idle.val t && x.clr.val t) ∧
    V.cmdKgAny.val t = ((V.idle.val t && !V.cmdClr.val t) && x.kgStart.val t) ∧
    V.cmdKg.val t = ((V.cmdKgAny.val t && V.seedFull.val t) && !x.loadEn.val t) ∧
    V.cmdKgNo.val t = (V.cmdKgAny.val t && !V.cmdKg.val t) ∧
    V.cmdSign.val t = (((V.idle.val t && !V.cmdClr.val t) && !V.cmdKgAny.val t) && x.signStart.val t) ∧
    V.cmdSignOk.val t = ((V.cmdSign.val t && V.keyValidR.val t) && !x.loadEn.val t) ∧
    V.cmdSignNo.val t = (V.cmdSign.val t && !V.cmdSignOk.val t) ∧
    V.doneLast.val t = ((((V.stR.val t == 18#5) && V.outValidR.val t) && x.outReady.val t) && V.outLastV.val t) ∧
    V.stNew.val t = stNext (V.stR.val t) (V.sweepEnd.val t) (V.cmdClr.val t) (V.cmdKg.val t) (V.cmdSignOk.val t)
      (V.cmdSignNo.val t) (V.cmdKgNo.val t) (V.kg.done.val t) (V.stEnd.val t) (V.dig.found.val t)
      (V.dig.fail.val t) (V.fors.done.val t) (V.cpEnd.val t) (V.lay.done.val t) (V.lay.fail.val t)
      (V.lyR.val t == 2#2) (V.doneLast.val t) := by
  intro V
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> kernel_rfl

/-- Keygen's input record in the top, built from the view (the arguments of the generated `kg` line). -/
def kIn0 (V : TSeq dom) (x : TIn dom) : KIn dom :=
  ⟨V.isKG_S, V.bkR, (V.idle &&& x.loadEn : Signal dom Bool), x.loadData,
   (Signal.mux V.isRD (Signal.mux ((V.segR : Signal dom (BitVec 3)) === (0#3 : BitVec 3) : Signal dom Bool)
      (Signal.pure 12#5 : Signal dom (BitVec 5)) (Signal.mux ((V.segR : Signal dom (BitVec 3)) === (1#3 : BitVec 3) : Signal dom Bool)
      (Signal.pure 14#5 : Signal dom (BitVec 5)) (Signal.pure 13#5 : Signal dom (BitVec 5)) : Signal dom (BitVec 5)) : Signal dom (BitVec 5))
      V.lay.kRdLevel : Signal dom (BitVec 5)),
   (Signal.mux V.isRD (Signal.pure 0#10 : Signal dom (BitVec 10)) V.lay.kRdIdx : Signal dom (BitVec 10)),
   (Signal.mux V.isRD ((V.cR : Signal dom (BitVec 8)).map (fun v => BitVec.extractLsb' 0 5 v) : Signal dom (BitVec 5))
      V.lay.kRdByte : Signal dom (BitVec 5)),
   V.rdyK, V.ovK, V.shByte, V.dnK⟩

/-- The layer's input record in the top, built from the view (the arguments of the generated `lay` line). -/
def lIn0 (V : TSeq dom) : LIn dom :=
  ⟨V.isL_S, V.layLd, V.layByte, V.layMLd,
   (((Signal.pure 0#6 : Signal dom (BitVec 6)) ++ (V.lyR : Signal dom (BitVec 2))) : Signal dom (BitVec 8)),
   V.treeL, V.leafL, V.hL, V.capR, ((V.aR : Signal dom (BitVec 12)).map (fun v => BitVec.extractLsb' 0 11 v) : Signal dom (BitVec 11)),
   V.kdR, V.rdyE, V.ovE, V.shByte, V.dnE, V.rdyS, V.ovS, V.shByte, V.dnS, V.rdyP, V.ovP, V.shByte, V.dnP,
   V.rdyL, V.ovL, V.shByte, V.dnL⟩

set_option maxHeartbeats 256000000 in
set_option maxRecDepth 2000000 in
/-- THE UNITS WITH EXPLICIT INPUT RECORDS: the view's keygen and layer instances are the generated units applied to
    `kIn0` / `lIn0` (in particular the layer's `kRdData` argument IS the register `kdR`, and keygen's read inputs are
    `Signal.mux isRD .. lay.kRdLevel` etc.), and they are the instances of the first view `TInt`. -/
theorem sq_units (x : TIn dom) (live : Signal dom (HList TS)) :
    (sV x live).kg = kU (kIn0 (sV x live) x) ∧ (sV x live).lay = lU (lIn0 (sV x live)) ∧
    (sV x live).kg = (tV x live).kg ∧ (sV x live).lay = (tV x live).lay := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> kernel_rfl

set_option maxHeartbeats 256000000 in
set_option maxRecDepth 2000000 in
/-- The port arguments of `kIn0` / `lIn0` are the arbiter's views of clients 0, 3, 4, 5, 6 (`PortOK`). -/
theorem sq_ports (x : TIn dom) (live : Signal dom (HList TS)) :
    let V := sV x live
    PortOK (tV x live) 0#3 V.rdyK V.ovK V.dnK V.shByte ∧ PortOK (tV x live) 3#3 V.rdyE V.ovE V.dnE V.shByte ∧
    PortOK (tV x live) 4#3 V.rdyS V.ovS V.dnS V.shByte ∧ PortOK (tV x live) 5#3 V.rdyP V.ovP V.dnP V.shByte ∧
    PortOK (tV x live) 6#3 V.rdyL V.ovL V.dnL V.shByte := by
  intro V
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (intro t; refine ⟨?_, ?_, ?_, ?_⟩ <;> kernel_rfl)

open Sparkle.IP.PQC.Proof.ForsLink (FIn fU) in
/-- FORS's input record in the top, built from the view (the arguments of the generated `fors` line). -/
def fIn0 (V : TSeq dom) : FIn dom :=
  ⟨V.isF_S, V.isLD_F, V.forsByte, V.isLD_I,
   ((V.idxSh : Signal dom (BitVec 176)).map (fun v => BitVec.extractLsb' 166 10 v) : Signal dom (BitVec 10)),
   V.treeF, V.leafF, V.nTR, ((V.aR : Signal dom (BitVec 12)).map (fun v => BitVec.extractLsb' 0 12 v) : Signal dom (BitVec 12)),
   V.rdyF, V.ovF, V.shByte, V.dnF⟩

set_option maxHeartbeats 256000000 in
set_option maxRecDepth 2000000 in
open Sparkle.IP.PQC.Proof.ForsLink (FIn fU) in
/-- FORS in the view: its instance is `fU (fIn0 ..)` (the instance of the first view), its command lets decode the
    sequencer state (`LD_F` 6, `LD_I` 9, `F_S` 10, `CP_F` 13), its port arguments are client 2's (`PortOK`). -/
theorem sq_fors (x : TIn dom) (live : Signal dom (HList TS)) (t : Nat) :
    let V := sV x live
    V.fors = fU (fIn0 V) ∧ V.fors = (tV x live).fors ∧
    V.isLD_F.val t = (V.stR.val t == 6#5) ∧ V.isLD_I.val t = (V.stR.val t == 9#5) ∧
    V.isF_S.val t = (V.stR.val t == 10#5) ∧ V.isCP_F.val t = (V.stR.val t == 13#5) ∧
    PortOK (tV x live) 2#3 V.rdyF V.ovF V.dnF V.shByte := by
  intro V
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, fun u => ⟨?_, ?_, ?_, ?_⟩⟩ <;> kernel_rfl

/-! ## 2. At the top's own state loop -/

/-- Keygen's and the layer's input records in the top (at the top's own state loop). -/
abbrev kI0 (x : TIn dom) : KIn dom := kIn0 (tSeq x) x
abbrev lI0 (x : TIn dom) : LIn dom := lIn0 (tSeq x)

/-- The top's own state loop is a fixpoint (`SpArbiterCausal.top_loop_fix`, restated with the register list `TS`). -/
theorem loop_fixS (x : TIn dom) (t : Nat) :
    (Signal.loop (nextOf (tI x) (tB x))).val t = (tN x (Signal.loop (nextOf (tI x) (tB x)))).val t := by
  kernel_app SpArbiterCausal.top_loop_fix dom x t

/-- The sequencer registers along the top's run: reset value, `stR <~ stNew`, `kdR <~ kg.rdData`, `keyValidR`. -/
theorem seq_run (x : TIn dom) (t : Nat) :
    (tSeq x).stR.val 0 = 0#5 ∧ (tSeq x).keyValidR.val 0 = false ∧
    (tSeq x).stR.val (t + 1) = (tSeq x).stNew.val t ∧ (tSeq x).kdR.val (t + 1) = (tSeq x).kg.rdData.val t ∧
    (tSeq x).keyValidR.val (t + 1) =
      (if (tSeq x).cmdClr.val t then false else if ((tSeq x).idle.val t && x.loadEn.val t) then false else
       if (tSeq x).cmdKg.val t then false else if ((tSeq x).isKG_W.val t && (tSeq x).kg.done.val t) then true
       else (tSeq x).keyValidR.val t) := by
  have f0 := congrArg slSt (loop_fixS x 0)
  have g0 := congrArg slKv (loop_fixS x 0)
  have f1 := congrArg slSt (loop_fixS x (t + 1))
  have k1 := congrArg slKd (loop_fixS x (t + 1))
  have g1 := congrArg slKv (loop_fixS x (t + 1))
  have r0 := sq_regs x (Signal.loop (nextOf (tI x) (tB x))) 0
  have r1 := sq_regs x (Signal.loop (nextOf (tI x) (tB x))) (t + 1)
  have i0 := sq_init x (Signal.loop (nextOf (tI x) (tB x)))
  have n1 := sq_next x (Signal.loop (nextOf (tI x) (tB x))) t
  exact ⟨r0.1.trans (f0.trans i0.1), r0.2.2.trans (g0.trans i0.2), r1.1.trans (f1.trans n1.1),
    r1.2.1.trans (k1.trans n1.2.1), r1.2.2.trans (g1.trans n1.2.2)⟩

/-- The top's keygen and layer instances with their explicit input records, and the port facts, for `tInt`. -/
theorem seq_units (x : TIn dom) :
    (tInt x).kg = kU (kI0 x) ∧ (tInt x).lay = lU (lI0 x) ∧
    PortOK (tInt x) 0#3 (kI0 x).rdy (kI0 x).ov (kI0 x).dn (kI0 x).ob ∧
    PortOK (tInt x) 3#3 (lI0 x).eInReady (lI0 x).eOutValid (lI0 x).eDone (lI0 x).eOutByte ∧
    PortOK (tInt x) 4#3 (lI0 x).sInReady (lI0 x).sOutValid (lI0 x).sDone (lI0 x).sOutByte ∧
    PortOK (tInt x) 5#3 (lI0 x).pInReady (lI0 x).pOutValid (lI0 x).pDone (lI0 x).pOutByte ∧
    PortOK (tInt x) 6#3 (lI0 x).lInReady (lI0 x).lOutValid (lI0 x).lDone (lI0 x).lOutByte := by
  obtain ⟨u1, u2, u3, u4⟩ := sq_units x (Signal.loop (nextOf (tI x) (tB x)))
  exact ⟨u3.symm.trans u1, u4.symm.trans u2, sq_ports x (Signal.loop (nextOf (tI x) (tB x)))⟩

end

end Sparkle.IP.PQC.Proof.TopSeqView

#print axioms Sparkle.IP.PQC.Proof.TopSeqView.sq_regs
#print axioms Sparkle.IP.PQC.Proof.TopSeqView.sq_next
#print axioms Sparkle.IP.PQC.Proof.TopSeqView.sq_init
#print axioms Sparkle.IP.PQC.Proof.TopSeqView.sq_comb
#print axioms Sparkle.IP.PQC.Proof.TopSeqView.sq_units
#print axioms Sparkle.IP.PQC.Proof.TopSeqView.sq_ports
#print axioms Sparkle.IP.PQC.Proof.TopSeqView.sq_fors
#print axioms Sparkle.IP.PQC.Proof.TopSeqView.loop_fixS
#print axioms Sparkle.IP.PQC.Proof.TopSeqView.seq_run
#print axioms Sparkle.IP.PQC.Proof.TopSeqView.seq_units
