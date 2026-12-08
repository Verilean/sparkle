import Sparkle.Compiler.ListArgEval
namespace FailCacheControl
open Lean Meta Sparkle.Compiler.ListArgEval
def sumAll : List Nat → Nat
  | [] => 0
  | x :: xs => x + sumAll xs
def lowDepth (x : MetaM α) : MetaM (Option α) :=
  tryCatchRuntimeEx
    (some <$> withTheReader Core.Context (fun c => { c with maxRecDepth := 1 }) x)
    (fun _ => pure none)
run_meta do
  listParamCache.set {}
  let low ← lowDepth (listParams ``sumAll)
  IO.println s!"CONTROL low={low}"
  let ps ← listParams ``sumAll
  IO.println s!"CONTROL normal={ps} (expected #[true]; #[] means the failure was cached)"
end FailCacheControl
