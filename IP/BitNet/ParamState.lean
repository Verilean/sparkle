/-
  `declare_param_state`: `declare_signal_state` for a state bundle whose field types depend on a
  Nat parameter (e.g. `BitVec ssW`, `BitVec (2 * L)`).  Same generated surface: `Name p` (abbrev of the
  nested tuple), `Name.field s` accessors and `Name.mk (field := sig) ...`, so a loop state is read and
  built by field NAME, never by tuple position.  Parameters are explicit on the type, implicit on
  accessors and `mk` (inferred from the signals).  No defaults/wire names: loop states are not module ports.
-/
import Lean
import Sparkle.Core.Signal
import Sparkle.Core.Domain

namespace Sparkle.IP.BitNet.ParamState

open Lean Elab Command

syntax paramStateBinder := "(" ident " : " term ")"
syntax paramStateField := "| " ident " : " term

elab "declare_param_state " name:ident binders:paramStateBinder* fields:paramStateField* : command => do
  let bs : Array (TSyntax `ident × TSyntax `term) := binders.map fun b =>
    (⟨b.raw.getArg 1⟩, ⟨b.raw.getArg 3⟩)
  let fd : Array (TSyntax `ident × TSyntax `term) := fields.map fun f =>
    (⟨f.raw.getArg 1⟩, ⟨f.raw.getArg 3⟩)
  let n := fd.size
  if n < 2 then throwError "declare_param_state: need at least two fields"
  let explicitB : Array (TSyntax `Lean.Parser.Term.bracketedBinder) ←
    bs.mapM fun (i, t) => `(Lean.Parser.Term.bracketedBinderF| ($i : $t))
  let implicitB : Array (TSyntax `Lean.Parser.Term.bracketedBinder) ←
    bs.mapM fun (i, t) => `(Lean.Parser.Term.bracketedBinderF| {$i : $t})
  let args : Array (TSyntax `term) := bs.map fun (i, _) => (⟨i.raw⟩ : TSyntax `term)
  let applied : TSyntax `term ← `($name $args*)
  let mut tup : TSyntax `term := fd[n-1]!.2
  for i in (List.range (n - 1)).reverse do
    let ty := fd[i]!.2
    tup ← `($ty × $tup)
  elabCommand (← `(abbrev $name $explicitB* := $tup))
  let nLit : TSyntax `num := ⟨Syntax.mkNumLit (toString n)⟩
  elabCommand (← `(namespace $name))
  for i in [:n] do
    let (fname, fty) := fd[i]!
    let iLit : TSyntax `num := ⟨Syntax.mkNumLit (toString i)⟩
    elabCommand (← `(
      def $fname {dom : Sparkle.Core.Domain.DomainConfig} $implicitB*
        (s : Sparkle.Core.Signal.Signal dom $applied)
        : Sparkle.Core.Signal.Signal dom $fty :=
        projN! s $nLit $iLit))
  let mut body : TSyntax `term := ⟨fd[n-1]!.1.raw⟩
  for i in (List.range (n - 1)).reverse do
    let a : TSyntax `term := ⟨fd[i]!.1.raw⟩
    body ← `(Sparkle.Core.Signal.bundle2 $a $body)
  let mut mkType : TSyntax `term ← `(Sparkle.Core.Signal.Signal dom $applied)
  for i in (List.range n).reverse do
    let (fname, fty) := fd[i]!
    mkType ← `(($fname : Sparkle.Core.Signal.Signal dom $fty) → $mkType)
  let mut mkBody : TSyntax `term := body
  for i in (List.range n).reverse do
    let fname := fd[i]!.1
    mkBody ← `(fun $fname => $mkBody)
  let mkId := mkIdent `mk
  elabCommand (← `(
    def $mkId {dom : Sparkle.Core.Domain.DomainConfig} $implicitB* : $mkType := $mkBody))
  elabCommand (← `(end $name))

end Sparkle.IP.BitNet.ParamState
