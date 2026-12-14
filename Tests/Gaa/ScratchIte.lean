import Tools.VedU1Deep
import Sparkle.Gaa.MethodsPipeGen

namespace Tests.Gaa.ScratchSlots
open Lean Elab Command Term Meta
open Tools.VedU1Deep Sparkle.IR.Semantics Sparkle.IR.AST

#eval show TermElabM Unit from do
  let (m, _) ← Sparkle.Compiler.Elab.synthesizeCombinational ``Sparkle.Gaa.Methods.Pipe.pipeSig
  let b0 := Tools.VedU1Entry.orderBody m.body
  let we := Tools.VedU1Contract.declWidth m
  let regs : List String := b0.filterMap fun st => match st with | .register o .. => some o | _ => none
  let leaves := regs ++ m.inputs.map (·.name)
  let sample (k : Nat) (n : String) : Nat := Id.run do
    let mut acc := 0
    for c in [0:we n / 32 + 1] do
      let h : UInt64 := hash (n, k, c)
      let z := (h ^^^ (h >>> 30)) * 0xbf58476d1ce4e5b9
      let z := (z ^^^ (z >>> 27)) * 0x94d049bb133111eb
      let z := z ^^^ (z >>> 31)
      acc := acc * 4294967296 + (z >>> 16).toNat % 4294967296
    return acc % 2 ^ we n
  for k in [0:4] do
    let env0 : Env := fun n => if leaves.contains n then sample k n else 0
    match evalAssigns we (fun _ _ => 0) b0 env0 with
    | some e =>
      IO.println s!"k={k}: a34={e "_tmp_a_34"} a82={e "_tmp_a_82"} a85={e "_tmp_a_85"} op80={e "_tmp_op_a_80"} a16={e "_tmp_a_16"} w82={we "_tmp_a_82"} w op80={we "_tmp_op_a_80"} a44={e "_tmp_a_44"}"
    | none => IO.println "none"
  for (j, l, r, ch) in findSlotReads m b0 do
    IO.println s!"{j} {l} = {r} chain {ch.size}"
  for st in b0 do
    match st with
    | .assign l r => if l == "_tmp_op_a_80" || l == "_tmp_a_16" || l == "_tmp_s_14" || l == "_tmp_s_15" then IO.println s!"{l} := {repr r}"
    | _ => pure ()
end Tests.Gaa.ScratchSlots
