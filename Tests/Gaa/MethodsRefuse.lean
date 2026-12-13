/-
  GAA unit E: refusals of `flatten` and the semantic controls of `notes/gaa/methods-design.md`
  §2, §4, §5 that need no surface syntax.  A test design with
  * two caller registers `x`, `y` (8 bit) at 0 and 1,
  * an instance `aux` of a template without registers (value methods `k1 (a)` = 1, `idm (a)` = a),
  * two instances `f`, `g` of the FIFO template (registers 2-7 and 8-13).
  Controls are `#guard` (compiled evaluation) and `example … := by decide +kernel` (kernel).
-/
import Sparkle.Gaa.MethodsPipe

set_option linter.unusedVariables false

namespace Tests.Gaa.MethodsRefuse
open Sparkle.Gaa Sparkle.Gaa.Methods Sparkle.Gaa.Methods.FifoT

/-! ### The test design -/

abbrev Γ2 : List Nat := [8, 8] ++ G ++ G
abbrev Δ2 : List Nat := [1, 8]

/-- The template without registers: `k1 a = 1` ignores its argument, `idm a = a` uses it. -/
def k1M : VMeth [] where
  name := "k1"
  params := [8]
  w := 1
  guard := .const 1
  body := .const 1

def idM : VMeth [] where
  name := "idm"
  params := [8]
  w := 8
  guard := .const 1
  body := .inp ⟨0, by decide⟩

def auxT : Template where
  name := "Aux"
  regs := []
  vms := [k1M, idM]
  ams := []

def renAux : Ren [] Γ2 := ⟨fun k => k.elim0, fun k => k.elim0⟩

def renF : Ren G Γ2 where
  f := fun k => ⟨k.val + 2, by have := k.isLt; simp [G, FifoT.G, Fifo.Γ] at this ⊢; omega⟩
  hw := by decide

def renG : Ren G Γ2 where
  f := fun k => ⟨k.val + 8, by have := k.isLt; simp [G, FifoT.G, Fifo.Γ] at this ⊢; omega⟩
  hw := by decide

def aux : Inst Γ2 := ⟨"aux", auxT, renAux⟩
def fI : Inst Γ2 := ⟨"f", tpl, renF⟩
def gI : Inst Γ2 := ⟨"g", tpl, renG⟩

def D2 : Design Γ2 := Design.ofInsts [aux, fI, gI]

-- value methods of `D2.vcs`: aux.k1 0, aux.idm 1, f.first 2, f.full 3, g.first 4, g.full 5
-- action methods of `D2.acs`: f.enq 0, f.deq 1, g.enq 2, g.deq 3

/-! ### Building blocks -/

abbrev E2 := EC Γ2 Δ2

def xR (p : Port) : E2 8 := .regAt p ⟨0, by decide⟩
def yR (p : Port) : E2 8 := .regAt p ⟨1, by decide⟩
def inC : E2 1 := .inp ⟨0, by decide⟩
def inD : E2 8 := .inp ⟨1, by decide⟩

def k1 (a : E2 8) : E2 1 := .vcall (D2.vcs.get ⟨0, by decide⟩) (fun | ⟨0, _⟩ => a)
def idm (a : E2 8) : E2 8 := .vcall (D2.vcs.get ⟨1, by decide⟩) (fun | ⟨0, _⟩ => a)
def fFirst : E2 32 := .vcall (D2.vcs.get ⟨2, by decide⟩) (fun j => Fin.elim0 j)
def gFirst : E2 32 := .vcall (D2.vcs.get ⟨4, by decide⟩) (fun j => Fin.elim0 j)

def fEnq (a : E2 32) : ACall Γ2 Δ2 := ⟨D2.acs.get ⟨0, by decide⟩, fun | ⟨0, _⟩ => a⟩
def fDeq : ACall Γ2 Δ2 := ⟨D2.acs.get ⟨1, by decide⟩, fun j => Fin.elim0 j⟩
def gEnq (a : E2 32) : ACall Γ2 Δ2 := ⟨D2.acs.get ⟨2, by decide⟩, fun | ⟨0, _⟩ => a⟩
def gDeq : ACall Γ2 Δ2 := ⟨D2.acs.get ⟨3, by decide⟩, fun j => Fin.elim0 j⟩

def one : E2 1 := .const 1
def wX (e : E2 8) : Σ i : Fin Γ2.length, Port × E2 (Γ2.get i) := ⟨⟨0, by decide⟩, .p0, e⟩
def wY (e : E2 8) : Σ i : Fin Γ2.length, Port × E2 (Γ2.get i) := ⟨⟨1, by decide⟩, .p0, e⟩

def mk (g : E2 1) (ws : List (Σ i : Fin Γ2.length, Port × E2 (Γ2.get i))) (cs : List (ACall Γ2 Δ2)) :
    RuleC D2 Δ2 := RuleC.ofList D2 g ws cs

/-- The refusal of a rule, or `none`. -/
def err (rc : RuleC D2 Δ2) : Option FlattenError := rc.refusal

/-! ### §4: every refusal of `flatten`, each with a control that is accepted -/

-- same method called twice (action): refused; the control with two different instances is accepted
#guard err (mk one [] [fEnq (.const 1), fEnq (.const 2)]) = some (.sameMethodTwice 1 0 true)
#guard (mk one [] [fEnq (.const 1), fEnq (.const 2)]).flatten.isOk = false
#guard (mk one [] [fEnq (.const 1), gEnq (.const 2)]).flatten.isOk = true
-- the same method name on two instances: allowed
#guard err (mk one [] [fEnq (.const 1), gEnq (.const 2)]) = none
#guard err (mk one [] [fDeq, gDeq]) = none
-- same value method twice in one rule (two source call sites): refused
#guard err (mk (.eq fFirst fFirst) [] []) = some (.sameMethodTwice 1 0 false)
#guard err (mk (.eq fFirst gFirst) [] []) = none

-- two calls writing the same register (`enq` and `deq` of one instance both write `count`): refused
#guard err (mk one [] [fEnq (.const 1), fDeq]) = some (.callsWriteSameRegister 3)
-- control: `enq` of `f` and `deq` of `g`
#guard err (mk one [] [fEnq (.const 1), gDeq]) = none

-- the caller and a callee both write a register: the rule writes `f.count` (register 3) and calls `f.deq`
def wFCount (e : E2 3) : Σ i : Fin Γ2.length, Port × E2 (Γ2.get i) := ⟨⟨3, by decide⟩, .p0, e⟩
#guard err (mk one [wFCount (.const 0)] [fDeq]) = some (.callerCalleeWriteSameRegister 3)
-- direct write of an instance register, no call involved: refused
#guard err (mk one [wFCount (.const 0)] []) = some (.directWrite 3)
-- control: writing the caller's own register
#guard err (mk one [wX (.const 0)] [fDeq]) = none

-- direct read of an instance register: refused (guard reads `f.count`)
def fCount (p : Port) : E2 3 := .regAt p ⟨3, by decide⟩
#guard err (mk (.eq (fCount .p0) (.const 0)) [] []) = some (.directRead 3)
-- also through an argument
#guard err (mk one [] [fEnq (.cat (.const 0) (fCount .p0))]) = some (.directRead 3)
-- control: the caller's own register in the guard
#guard err (mk (.eq (xR .p0) (.const 0)) [] []) = none

-- a value method used in `return` that reads at port 1 (here: through an argument): refused;
-- the same at port 0: accepted
def retP1 : EC Γ2 Δ2 8 := idm (xR .p1)
def retP0 : EC Γ2 Δ2 8 := idm (xR .p0)
#guard (match flattenOut D2 retP1 with | .error e => some e | .ok _ => none) = some (.returnReadsPort1 0)
#guard (flattenOut D2 retP0).isOk = true

-- every refusal has its own message
#guard (FlattenError.sameMethodTwice 1 0 true).msg != (FlattenError.callsWriteSameRegister 3).msg
#guard (FlattenError.callsWriteSameRegister 3).msg != (FlattenError.callerCalleeWriteSameRegister 3).msg
#guard (FlattenError.directWrite 3).msg != (FlattenError.directRead 3).msg
#guard (FlattenError.returnReadsPort1 0).msg != (FlattenError.directRead 0).msg

/-! #### call sites written with names (what a surface elaborator checks) -/

def insts2 : List (Inst Γ2) := [aux, fI, gI]

def rc (inst meth : String) (ws : List Nat) (c : CallCtx) : RawCall := ⟨inst, meth, ws, c⟩
def resErr (c : RawCall) : Option FlattenError :=
  match resolveCall insts2 c with | .error e => some e | .ok _ => none

-- an action call inside `if`/`match` or inside an expression is refused; at top level accepted
#guard resErr (rc "f" "enq" [32] .branch) = some (.actionCallInBranch "f" "enq")
#guard resErr (rc "f" "enq" [32] .expr) = some (.actionCallInExpr "f" "enq")
#guard resErr (rc "f" "enq" [32] .stmt) = none
-- a value call in an expression, also under a branch
#guard resErr (rc "f" "first" [] .expr) = none
#guard resErr (rc "f" "first" [] .branch) = none
-- unknown instance, unknown method, wrong arity, wrong width
#guard resErr (rc "h" "enq" [32] .stmt) = some (.unknownInstance "h")
#guard resErr (rc "f" "push" [32] .stmt) = some (.unknownMethod "f" "push")
#guard resErr (rc "f" "enq" [] .stmt) = some (.wrongArity 1 0)
#guard resErr (rc "f" "enq" [32, 32] .stmt) = some (.wrongArity 1 2)
#guard resErr (rc "f" "enq" [8] .stmt) = some (.wrongWidth 0 32 8)

-- a method body that calls a method; templates that instantiate each other or themselves
def badBody : Template :=
  { tpl with name := "BadBody", vms := [{ firstM with name := "first", calls := ["g.deq"] }] }
#guard Template.check badBody = some (.methodCallsMethod "BadBody" "first")
#guard Template.check tpl = none

def tA : Template := { tpl with name := "A", nested := ["B"] }
def tB : Template := { tpl with name := "B", nested := ["A"] }
def tS : Template := { tpl with name := "S", nested := ["S"] }
def tN : Template := { tpl with name := "N", nested := ["Fifo"] }
#guard checkTemplates [tA, tB] = some (.recursiveTemplate "A")
#guard checkTemplates [tS] = some (.recursiveTemplate "S")
-- nesting that is not recursive is not in this version
#guard checkTemplates [tN, tpl] = some (.nestedTemplate "N" "Fifo")
#guard checkTemplates [tpl] = none

-- the same checks as `Except` values
#guard (Template.checkE badBody).err? = some (.methodCallsMethod "BadBody" "first")
#guard (checkTemplatesE [tS]).err? = some (.recursiveTemplate "S")
#guard (checkTemplatesE [tpl]).err? = none
#guard (resolveCall insts2 (rc "f" "enq" [32] .branch)).err? = some (.actionCallInBranch "f" "enq")
#guard (resolveCall insts2 (rc "f" "enq" [32] .stmt)).err? = none
#guard (mk one [] [fEnq (.const 1), fEnq (.const 2)]).flatten.err? = some (.sameMethodTwice 1 0 true)
#guard (mk one [] [fEnq (.const 1), gEnq (.const 2)]).flatten.err? = none
#guard (flattenOut D2 retP1).err? = some (.returnReadsPort1 0)

-- all the refusals have distinct messages
def allErrors : List FlattenError :=
  [.sameMethodTwice 1 0 true, .sameMethodTwice 1 0 false, .callsWriteSameRegister 3,
   .callerCalleeWriteSameRegister 3, .directWrite 3, .directRead 3, .returnReadsPort1 0,
   .actionCallInBranch "f" "enq", .actionCallInExpr "f" "enq", .methodCallsMethod "T" "m",
   .unknownInstance "h", .unknownMethod "f" "push", .wrongArity 1 0, .wrongWidth 0 32 8,
   .recursiveTemplate "S", .nestedTemplate "N" "Fifo", .instancesOverlap 2]
#guard (allErrors.map FlattenError.msg).Nodup

/-! ### Instances: renaming to disjoint registers (alpha-renaming) -/

-- `f` and `g` are instances of one template: their internal names (`head`, `count`, …) coincide,
-- the registers they are placed at do not
#guard checkDisjoint insts2 = none
#guard fI.tpl.regNames = gI.tpl.regNames
#guard (List.finRange G.length).all fun k => fI.ρ.f k != gI.ρ.f k
-- two instances placed on the same registers are refused
def gBad : Inst Γ2 := ⟨"g", tpl, renF⟩
#guard checkDisjoint [fI, gBad] = some (.instancesOverlap 2)
-- the owned registers are exactly those of the instances
#guard (List.finRange Γ2.length).map D2.owned = [false, false] ++ List.replicate 12 true

/-! ### §2, §5: semantic controls on `cycleP` of the flattened rules (and `cycleC`, the direct visit) -/

abbrev Tbl := List Nat

def toTbl (s : St Γ2) : Tbl := (List.finRange Γ2.length).map fun i => (s i).toNat
def ofTbl (t : Tbl) : St Γ2 := fun i => BitVec.ofNat _ (t.getD i.val 0)

def mkIn2 (c : Bool) (d : Nat) : In Δ2
  | ⟨0, _⟩ => if c then 1#1 else 0#1
  | ⟨1, _⟩ => BitVec.ofNat 8 d

/-- One cycle of the flattened schedule, and of the visit of the rules with calls. -/
def stepP (sched : List (RuleC D2 Δ2)) (t : Tbl) (x : In Δ2) : Tbl :=
  toTbl (cycleP (sched.map flattenOk) (ofTbl t) x)
def stepC (sched : List (RuleC D2 Δ2)) (t : Tbl) (x : In Δ2) : Tbl :=
  toTbl (cycleC sched (ofTbl t) x)
def firedN (sched : List (RuleC D2 Δ2)) (t : Tbl) (x : In Δ2) : Nat :=
  (firedP (sched.map flattenOk) (ofTbl t) x).length

/-- A table: `x y | f: head count d0 d1 d2 d3 | g: …`. -/
def tbl (x y : Nat) (f g : List Nat) : Tbl := [x, y] ++ f ++ g
def empty6 : List Nat := [0, 0, 0, 0, 0, 0]

def rA : RuleC D2 Δ2 := mk one [wX (.add (xR .p0) (.const 1))] []

/-! #### an unused argument contributes no footprint -/

-- `rUnused` passes `x@0` to `k1`, which ignores it: it reads nothing, so it fires after `rA` wrote `x@0`
def rUnused : RuleC D2 Δ2 := mk (.eq (k1 (xR .p0)) one) [wY (.const 5)] []
-- `rUsed` passes `x@0` to `idm`, which returns it: a port-0 read after `rA`'s port-0 write
def rUsed : RuleC D2 Δ2 := mk (.eq (idm (xR .p0)) (xR .p0)) [wY (.const 5)] []

-- footprint: `rUnused` does not read register 0 at port 0, `rUsed` does
#guard (rUnused.rd .p0 ⟨0, by decide⟩) = false
#guard (rUsed.rd .p0 ⟨0, by decide⟩) = true
#guard firedN [rA, rUnused] (tbl 0 0 empty6 empty6) (mkIn2 false 0) = 2
#guard stepP [rA, rUnused] (tbl 0 0 empty6 empty6) (mkIn2 false 0) = tbl 1 5 empty6 empty6
#guard firedN [rA, rUsed] (tbl 0 0 empty6 empty6) (mkIn2 false 0) = 1
#guard stepP [rA, rUsed] (tbl 0 0 empty6 empty6) (mkIn2 false 0) = tbl 1 0 empty6 empty6
example : firedN [rA, rUnused] (tbl 0 0 empty6 empty6) (mkIn2 false 0) = 2 := by decide +kernel
example : firedN [rA, rUsed] (tbl 0 0 empty6 empty6) (mkIn2 false 0) = 1 := by decide +kernel
-- the direct visit gives the same end state (FL1 on these runs)
#guard stepC [rA, rUnused] (tbl 0 0 empty6 empty6) (mkIn2 false 0) = tbl 1 5 empty6 empty6
#guard stepC [rA, rUsed] (tbl 0 0 empty6 empty6) (mkIn2 false 0) = tbl 1 0 empty6 empty6

/-! #### a value call in an unused argument vanishes; in an untaken `mux` branch it stays -/

def fLow : E2 8 := .slice fFirst 7 0
-- the empty `f`: `f.first`'s guard is `count ≠ 0`
def rNested : RuleC D2 Δ2 := mk (.eq (k1 fLow) one) [wY (.const 7)] []
def rBranch : RuleC D2 Δ2 := mk (.eq (.mux (.const 0) fLow (.const 0)) (.const 0)) [wY (.const 7)] []

-- the guards: `rNested` collects none of `f.first`, `rBranch` collects it
#guard rNested.gds.length = 2
#guard rBranch.gds.length = 2
#guard rNested.rd .p0 ⟨3, by decide⟩ = false
#guard rBranch.rd .p0 ⟨3, by decide⟩ = true
-- `f` empty: the nested one fires, the branch one does not
#guard firedN [rNested] (tbl 0 0 empty6 empty6) (mkIn2 false 0) = 1
#guard stepP [rNested] (tbl 0 0 empty6 empty6) (mkIn2 false 0) = tbl 0 7 empty6 empty6
#guard firedN [rBranch] (tbl 0 0 empty6 empty6) (mkIn2 false 0) = 0
#guard stepP [rBranch] (tbl 0 0 empty6 empty6) (mkIn2 false 0) = tbl 0 0 empty6 empty6
-- `f` holds one item: both fire
#guard firedN [rBranch] (tbl 0 0 [0, 1, 9, 0, 0, 0] empty6) (mkIn2 false 0) = 1
#guard stepP [rBranch] (tbl 0 0 [0, 1, 9, 0, 0, 0] empty6) (mkIn2 false 0) = tbl 0 7 [0, 1, 9, 0, 0, 0] empty6
example : firedN [rNested] (tbl 0 0 empty6 empty6) (mkIn2 false 0) = 1 := by decide +kernel
example : firedN [rBranch] (tbl 0 0 empty6 empty6) (mkIn2 false 0) = 0 := by decide +kernel
#guard stepC [rNested] (tbl 0 0 empty6 empty6) (mkIn2 false 0) = tbl 0 7 empty6 empty6
#guard stepC [rBranch] (tbl 0 0 empty6 empty6) (mkIn2 false 0) = tbl 0 0 empty6 empty6

/-! #### two instances are independent -/

def rBoth : RuleC D2 Δ2 := mk one [] [fEnq (.const 11), gEnq (.const 22)]
-- both `enq` fire in one cycle: counts 1 and 1, data 11 and 22
#guard firedN [rBoth] (tbl 0 0 empty6 empty6) (mkIn2 false 0) = 1
#guard stepP [rBoth] (tbl 0 0 empty6 empty6) (mkIn2 false 0) =
  tbl 0 0 [0, 1, 11, 0, 0, 0] [0, 1, 22, 0, 0, 0]
#guard stepC [rBoth] (tbl 0 0 empty6 empty6) (mkIn2 false 0) =
  tbl 0 0 [0, 1, 11, 0, 0, 0] [0, 1, 22, 0, 0, 0]
example : stepP [rBoth] (tbl 0 0 empty6 empty6) (mkIn2 false 0) =
  tbl 0 0 [0, 1, 11, 0, 0, 0] [0, 1, 22, 0, 0, 0] := by decide +kernel
-- `f` full does not stop `g`'s `enq`... but the call guard of `f` stops the whole rule (atomicity)
def fFull : List Nat := [0, 4, 1, 2, 3, 4]
#guard firedN [rBoth] (tbl 0 0 fFull empty6) (mkIn2 false 0) = 0

/-! #### a false callee guard holds every register of the caller and of the callee -/

def rGuarded : RuleC D2 Δ2 := mk inC [wX (.add (xR .p0) (.const 1))] [fEnq (.const 9)]
-- `f` full: nothing happens, in `x`, `y`, `f` and `g`
#guard stepP [rGuarded] (tbl 5 6 fFull [1, 2, 7, 8, 0, 0]) (mkIn2 true 0) = tbl 5 6 fFull [1, 2, 7, 8, 0, 0]
#guard firedN [rGuarded] (tbl 5 6 fFull empty6) (mkIn2 true 0) = 0
#guard stepC [rGuarded] (tbl 5 6 fFull [1, 2, 7, 8, 0, 0]) (mkIn2 true 0) = tbl 5 6 fFull [1, 2, 7, 8, 0, 0]
-- `f` not full: the caller's write and the callee's writes commit together
#guard stepP [rGuarded] (tbl 5 6 [0, 1, 3, 0, 0, 0] empty6) (mkIn2 true 0) =
  tbl 6 6 [0, 2, 3, 9, 0, 0] empty6
#guard stepC [rGuarded] (tbl 5 6 [0, 1, 3, 0, 0, 0] empty6) (mkIn2 true 0) =
  tbl 6 6 [0, 2, 3, 9, 0, 0] empty6
-- the rule's own guard false: nothing either
#guard stepP [rGuarded] (tbl 5 6 [0, 1, 3, 0, 0, 0] empty6) (mkIn2 false 0) = tbl 5 6 [0, 1, 3, 0, 0, 0] empty6
example : stepP [rGuarded] (tbl 5 6 fFull empty6) (mkIn2 true 0) = tbl 5 6 fFull empty6 := by
  decide +kernel

/-! #### a value method reads the start view of the rule that also writes the instance -/

-- `y := low byte of f.first` while `f.deq` advances the head: `y` gets the old head
def rPeek : RuleC D2 Δ2 := mk one [wY fLow] [fDeq]
#guard stepP [rPeek] (tbl 0 0 [0, 2, 10, 11, 0, 0] empty6) (mkIn2 false 0) = tbl 0 10 [1, 1, 10, 11, 0, 0] empty6
#guard stepC [rPeek] (tbl 0 0 [0, 2, 10, 11, 0, 0] empty6) (mkIn2 false 0) = tbl 0 10 [1, 1, 10, 11, 0, 0] empty6
example : stepP [rPeek] (tbl 0 0 [0, 2, 10, 11, 0, 0] empty6) (mkIn2 false 0) =
  tbl 0 10 [1, 1, 10, 11, 0, 0] empty6 := by decide +kernel

end Tests.Gaa.MethodsRefuse
