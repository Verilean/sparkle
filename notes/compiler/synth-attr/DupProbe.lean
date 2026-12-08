import Sparkle
import Sparkle.Compiler.Elab
import Sparkle.Compiler.SynthAttrCommands

namespace DupProbe
open Sparkle.Core.Domain Sparkle.Core.Signal Sparkle.IR.SynthAttr

-- A: same memory expression twice, one wrapped
@[hardware_module] def childA {dom : DomainConfig} (we : Signal dom Bool) (wa ra : Signal dom (BitVec 2))
    (wd : Signal dom (BitVec 8)) : Signal dom (BitVec 8) :=
  let m1 := Signal.memory wa wd we ra
  let m2 := Signal.synthAttr (.ramStyle .block) (Signal.memory wa wd we ra)
  m1 ^^^ m2

-- B: same, registers
@[hardware_module] def childB {dom : DomainConfig} (x : Signal dom (BitVec 1)) : Signal dom (BitVec 1) :=
  let a := Signal.register 0#1 x
  let b := Signal.synthAttrs [.asyncReg, .dontTouch] (Signal.register 0#1 x)
  a ^^^ b

-- C: equal write data built by separate terms
@[hardware_module] def childC {dom : DomainConfig} (we : Signal dom Bool) (wa ra : Signal dom (BitVec 2))
    (wd : Signal dom (BitVec 8)) : Signal dom (BitVec 8) :=
  let d1 : Signal dom (BitVec 8) := (· + 1#8) <$> wd
  let d2 : Signal dom (BitVec 8) := wd + (Signal.pure (1#8) : Signal dom (BitVec 8))
  let m1 : Signal dom (BitVec 8) := Signal.memory wa d1 we ra
  let m2 : Signal dom (BitVec 8) := Signal.synthAttr (.ramStyle .block) (Signal.memory wa d2 we ra)
  m1 ^^^ m2

-- D: equal read address via separate terms
@[hardware_module] def childD {dom : DomainConfig} (we : Signal dom Bool) (wa ra : Signal dom (BitVec 2))
    (wd : Signal dom (BitVec 8)) : Signal dom (BitVec 8) :=
  let r1 : Signal dom (BitVec 2) := ra ^^^ wa
  let r2 : Signal dom (BitVec 2) := (· ^^^ ·) <$> ra <*> wa
  let m1 : Signal dom (BitVec 8) := Signal.memory wa wd we r1
  let m2 : Signal dom (BitVec 8) := Signal.synthAttr (.ramStyle .block) (Signal.memory wa wd we r2)
  m1 ^^^ m2

def topA {dom : DomainConfig} (we : Signal dom Bool) (wa ra : Signal dom (BitVec 2)) (wd : Signal dom (BitVec 8)) (x : Signal dom (BitVec 1)) : Signal dom (BitVec 8) :=
  let r := childA we wa ra wd
  let s := childB x
  let t := childC we wa ra wd
  let u := childD we wa ra wd
  Signal.mux (s === 1#1) r (t ^^^ u)

open Lean Elab Command in
elab "#probe" id:ident : command => do
  let declName ← liftCoreM (Lean.resolveGlobalConstNoOverload id)
  liftTermElabM do
    for n in [`DupProbe.childA, `DupProbe.childB, `DupProbe.childC, `DupProbe.childD] do
      let (m, _) ← Sparkle.Compiler.Elab.synthesizeCombinationalCore n [] false
      let mems := m.body.countP fun | .memory .. => true | _ => false
      let regs := m.body.countP fun | .register .. => true | _ => false
      IO.println s!"RAW {n}: mems={mems} regs={regs} attrs={repr m.signalAttributes}"
    let d ← Sparkle.Compiler.Elab.synthesizeHierarchicalFor .vivado declName
    IO.println (Sparkle.Backend.Verilog.toVerilogDesignFor .vivado d)

#probe topA
end DupProbe
