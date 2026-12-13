import Sparkle
import Sparkle.Compiler.Elab
import Sparkle.Verification.Cost
import Sparkle.IR.Optimize
import Sparkle.Gaa.FifoCircuit
import Sparkle.Gaa.FifoHand
import Sparkle.Library.Queue.SyncFIFO

/-!
  Area and combinational depth of the four FIFOs by the repo cost model
  (`Sparkle.Verification.Cost`), computed on the synthesised IR (`synthesizeCombinational`),
  raw and after `IR.Optimize.optimizeModule`.

  What the model counts (see `Sparkle/Verification/Cost.lean`): each IR operator node costs
  `coefficient * width` (add/sub/eq/compare/and/or/xor/not per input bit, mux per output bit;
  concat, slice and constants are free); every syntactic occurrence is counted (no sharing); a register
  costs `regCost` per stored bit (default 0); a memory costs `memCost` per cell bit.  Depth is the
  longest operator chain between registers / inputs and a register input or output, one unit per
  operator, with `assign` chains followed.  It is not a LUT or Fmax estimate.

  `#gaa_cost f` logs one line per design; the test driver reads the build log.
-/

namespace Tests.Gaa.FifoHwCost

open Sparkle.Verification.Cost
open Sparkle.IR.AST

/-- Operator node counts and per-operator cost of an expression (default model). -/
partial def opTally (env : String → Option Nat) (m : CostModel) :
    Expr → List (String × Nat × Nat) → List (String × Nat × Nat)
  | e@(.op op args), acc =>
    let name := (toString (repr op))
    let c := opCost m env e
    let acc := match acc.find? (·.1 == name) with
      | some _ => acc.map fun (n, k, a) => if n == name then (n, k + 1, a + c) else (n, k, a)
      | none => acc ++ [(name, 1, c)]
    args.foldl (fun a x => opTally env m x a) acc
  | .concat args, acc => args.foldl (fun a x => opTally env m x a) acc
  | .slice e _ _, acc => opTally env m e acc
  | .sliceDim e _ _, acc => opTally env m e acc
  | .index a i, acc => opTally env m i (opTally env m a acc)
  | _, acc => acc

def stmtExprs : Stmt → List Expr
  | .assign _ rhs => [rhs]
  | .register _ _ _ input _ => [input]
  | .memory _ _ _ _ wa wd we ra _ _ .. => [wa, wd, we, ra]
  | .inst _ _ conns => conns.map (·.2)

def regBits (mod : Module) : Nat :=
  let env := buildEnv mod
  mod.body.foldl (fun acc s => match s with
    | .register out _ _ _ _ => acc + (env out).getD 0
    | _ => acc) 0

def memBits (mod : Module) : Nat :=
  mod.body.foldl (fun acc s => match s with
    | .memory _ aw dw .. => acc + 2 ^ aw * dw
    | _ => acc) 0

def report (tag : String) (mod : Module) (d : Design) : String :=
  let cm0 : CostModel := {}
  let cm1 : CostModel := { regCost := 1 }
  let env := buildEnv mod
  let tally := mod.body.foldl (fun acc s => (stmtExprs s).foldl (fun a e => opTally env cm0 e a) acc) []
  let ts := ", ".intercalate (tally.map fun (n, k, a) => s!"{n}:{k}/{a}")
  s!"COST {tag}: area {analyze cm0 mod d {area := 0, depth := 0} |>.area} (regCost=1: {analyze cm1 mod d {area := 0, depth := 0} |>.area}), depth {analyze cm0 mod d {area := 0, depth := 0} |>.depth}, register bits {regBits mod}, memory cell bits {memBits mod}, statements {mod.body.length}; operator nodes/area {ts}"

open Lean Elab Command in
syntax (name := gaaCost) "#gaa_cost " ident : command

open Lean Elab Command in
@[command_elab gaaCost] def elabGaaCost : CommandElab := fun stx => do
  match stx with
  | `(#gaa_cost $id:ident) =>
    let declName ← liftCoreM <| Lean.resolveGlobalConstNoOverload id
    let (mod, design) ← liftTermElabM do
      Sparkle.Compiler.Elab.synthesizeCombinational declName
    logInfoAt id m!"{report s!"{id.getId} raw" mod design}"
    let omod := Sparkle.IR.Optimize.optimizeModule mod
    logInfoAt id m!"{report s!"{id.getId} optimized" omod design}"
  | _ => throwUnsupportedSyntax

open Sparkle.Core.Domain Sparkle.Core.Signal in
/-- Monomorphic top level: the library FIFO as is. -/
def syncTop (enqValid : Signal defaultDomain Bool) (enqData : Signal defaultDomain (BitVec 32))
    (deqReady : Signal defaultDomain Bool) :=
  Sparkle.Library.Queue.SyncFIFO.syncFIFO enqValid enqData deqReady

#gaa_cost Sparkle.Gaa.FifoCircuit.fifoSig
#gaa_cost Sparkle.Gaa.FifoHand.handFifo
#gaa_cost syncTop
#gaa_cost Sparkle.Gaa.FifoCircuit.fifoSig0

end Tests.Gaa.FifoHwCost
