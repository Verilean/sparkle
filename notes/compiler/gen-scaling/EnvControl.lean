import Sparkle.Compiler.ListArgEval
namespace EnvControl
open Lean Meta Sparkle.Compiler.ListArgEval
def incAll : List Nat → List Nat
  | [] => []
  | x :: xs => (x + 1) :: incAll xs
partial def isSp (e : Expr) : Bool := isSpine e
-- Old version (49da47fc): process-wide cache keyed by name, reset per top-level synthesis.
run_meta do
  resetParamCache
  let natTy := mkConst ``Nat
  let listTy ← mkAppM ``List #[natTy]
  let declare (argTy : Expr) : MetaM Environment := withoutModifyingEnv do
    let ty ← mkArrow argTy natTy
    addDecl (.axiomDecl { name := `ctlC, levelParams := [], type := ty, isUnsafe := false })
    getEnv
  let envA ← declare listTy
  let envB ← declare natTy
  let lit ← mkListLit natTy [mkNatLit 1, mkNatLit 2, mkNatLit 3]
  let callA := mkApp (mkConst `ctlC) (mkApp (mkConst ``incAll) lit)
  let callB := mkApp (mkConst `ctlC) (← mkAppM ``HAdd.hAdd #[mkNatLit 1, mkNatLit 2])
  let rA1 ← withEnv envA (evalListArgs callA)
  let rB ← withEnv envB (evalListArgs callB)
  IO.println s!"CONTROL A1 reduced={isSpine rA1.appArg!}  B unchanged={rB == callB} (B after A; expected true)"
  resetParamCache
  let rB2 ← withEnv envB (evalListArgs callB)
  let rA2 ← withEnv envA (evalListArgs callA)
  IO.println s!"CONTROL B2 unchanged={rB2 == callB}  A2 reduced={isSpine rA2.appArg!} (A after B; expected true)"
end EnvControl
