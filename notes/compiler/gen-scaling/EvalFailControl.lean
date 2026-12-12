import Sparkle.Compiler.ListArgEval
namespace EvalFailControl
open Lean Meta Sparkle.Compiler.ListArgEval
def incAll : List Nat → List Nat
  | [] => []
  | x :: xs => (x + 1) :: incAll xs
def sumAll : List Nat → Nat
  | [] => 0
  | x :: xs => x + sumAll xs
run_meta do
  listParamCache.set {}
  let lit ← mkListLit (mkConst ``Nat) [mkNatLit 1, mkNatLit 2, mkNatLit 3]
  let e := mkApp (mkConst ``sumAll) (mkApp (mkConst ``incAll) (mkApp (mkConst ``incAll) lit))
  let _ ← listParams ``sumAll
  let r ← tryCatchRuntimeEx
    (some <$> withTheReader Core.Context (fun c => { c with maxRecDepth := 1 }) (evalListArgs e))
    (fun _ => pure none)
  IO.println s!"CONTROL evalListArgs under maxRecDepth 1: {if r.isNone then "exception escaped" else "returned"}"
end EvalFailControl
