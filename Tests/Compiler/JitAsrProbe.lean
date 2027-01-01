import Sparkle.Backend.CSim
import Sparkle.Core.JIT
import Sparkle.IR.Semantics

open Sparkle.IR.AST Sparkle.IR.Type Sparkle.IR.Semantics Sparkle.Core.JIT

def main : IO UInt32 := do
  -- direct operands, and nested ones whose C intermediates carry bits above `w`
  -- (`a + a`, `b + b`): the value and the amount must both be taken exactly
  let variants : List (String × List Expr × (Nat → Nat → Nat → Nat × Nat)) :=
    [("direct", [.ref "a", .ref "b"], fun _ x b => (x, b)),
     ("nested", [.op .add [.ref "a", .ref "a"], .op .add [.ref "b", .ref "b"]],
        fun w x b => ((2 * x) % 2 ^ w, (2 * b) % 2 ^ w))]
  let mut failures := 0
  for (vname, args, pre) in variants do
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
        let path := s!"{← IO.currentDir}/.lake/build/asr_{vname}_{w}_{fused}.c"
        IO.FS.writeFile path (Sparkle.Backend.CSim.toCJIT d (fusedLocalWires := fused))
        let h ← JIT.compileAndLoad path
        for x in [0, 1, 2^(w-1)-1, 2^(w-1), 2^w-1] do
          for b in [1, 0, w-1, w, w+1, 2*w] do
            let (xv, bv) := pre w x b
            let lean := ((BitVec.ofNat w xv).sshiftRight bv).toNat
            let some ir := evalOp (fun _ => w) .asr [.ref "a", .ref "b"] [xv, bv] w
              | throw (IO.userError "invalid IR")
            unless ir == lean do throw (IO.userError "IR oracle mismatch")
            JIT.setInput h 0 x.toUInt64
            JIT.setInput h 1 b.toUInt64
            if fused then JIT.evalTick h else JIT.eval h
            let got := (← JIT.getOutput h 0).toNat
            if got != ir then
              IO.println s!"DIFF {vname} w={w} fused={fused} x={x} shift={b} Lean={lean} IR={ir} JIT={got}"
              failures := failures + 1
        JIT.destroy h
  -- constant amounts (the IR's `.const` second argument, emitted apart from a wire amount): one
  -- output per amount 1, w-1, w, w+1 in a single module, positive and negative inputs
  for w in [4, 8, 16, 31, 32, 33, 64] do
    let ty := HWType.bitVector w
    let amts := [1, w - 1, w, w + 1]
    let m : Module :=
      { name := "AsrConstProbe"
        inputs := [⟨"a", ty⟩]
        outputs := (List.range amts.length).map fun k => ⟨s!"y{k}", ty⟩
        wires := []
        body := (amts.zipIdx).map fun (amt, k) => .assign s!"y{k}" (.op .asr [.ref "a", .const amt w]) }
    let d : Design := { topModule := m.name, modules := [m] }
    for fused in [false, true] do
      let path := s!"{← IO.currentDir}/.lake/build/asr_const_{w}_{fused}.c"
      IO.FS.writeFile path (Sparkle.Backend.CSim.toCJIT d (fusedLocalWires := fused))
      let h ← JIT.compileAndLoad path
      for x in [0, 1, 2^(w-1)-1, 2^(w-1), 2^w-1] do
        JIT.setInput h 0 x.toUInt64
        if fused then JIT.evalTick h else JIT.eval h
        for (amt, k) in amts.zipIdx do
          let lean := ((BitVec.ofNat w x).sshiftRight amt).toNat
          let some ir := evalOp (fun _ => w) .asr [.ref "a", .const amt w] [x, amt] w
            | throw (IO.userError "invalid IR")
          unless ir == lean do throw (IO.userError "IR oracle mismatch (const)")
          let got := (← JIT.getOutput h k.toUInt32).toNat
          if got != ir then
            IO.println s!"DIFF const w={w} fused={fused} x={x} shift={amt} Lean={lean} IR={ir} JIT={got}"
            failures := failures + 1
      JIT.destroy h
  IO.println s!"mismatches={failures}"
  return if failures == 0 then 0 else 1
