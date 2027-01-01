import Sparkle.Backend.CSim
import Sparkle.Core.JIT
import Sparkle.IR.Semantics

open Sparkle.IR.AST Sparkle.IR.Type Sparkle.IR.Semantics Sparkle.Core.JIT

def main : IO UInt32 := do
  let args : List Expr := [.ref "a", .ref "b"]
  let mut failures := 0
  for w in [4, 8, 16, 31, 32, 33, 64] do
    let ty := HWType.bitVector w
    let m : Module :=
      { name := "AsrProbe"
        inputs := [⟨"a", ty⟩, ⟨"b", ty⟩]
        outputs := [⟨"y", ty⟩]
        wires := []
        body := [.assign "y" (.op .asr args)] }
    let d : Design := { topModule := m.name, modules := [m] }
    for fused in [false, true] do
      let path := s!"{← IO.currentDir}/.lake/build/asr_{w}_{fused}.c"
      IO.FS.writeFile path (Sparkle.Backend.CSim.toCJIT d (fusedLocalWires := fused))
      let h ← JIT.compileAndLoad path
      for x in [0, 1, 2^(w-1)-1, 2^(w-1), 2^w-1] do
        for b in [1, 0, w-1, w, w+1, 2*w] do
          let lean := ((BitVec.ofNat w x).sshiftRight b).toNat
          let some ir := evalOp (fun _ => w) .asr args [x,b] w | throw (IO.userError "invalid IR")
          unless ir == lean do throw (IO.userError "IR oracle mismatch")
          JIT.setInput h 0 x.toUInt64
          JIT.setInput h 1 b.toUInt64
          if fused then JIT.evalTick h else JIT.eval h
          let got := (← JIT.getOutput h 0).toNat
          if got != ir then
            IO.println s!"DIFF w={w} fused={fused} x={x} shift={b} Lean={lean} IR={ir} JIT={got}"
            failures := failures + 1
      JIT.destroy h
  IO.println s!"mismatches={failures}"
  return if failures == 0 then 0 else 1
