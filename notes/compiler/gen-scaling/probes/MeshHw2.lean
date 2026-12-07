import Sparkle
import Sparkle.Compiler.Elab

open Sparkle.Core.Domain Sparkle.Core.Signal

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace GenScalingHw2

structure PeOut (dom : DomainConfig) where
  aOut : Signal dom (BitVec 32)
  pOut : Signal dom (BitVec 32)

instance {dom : DomainConfig} : Sparkle.Core.HasDomain (PeOut dom) dom := ⟨⟩

@[hardware_module] def pe {dom : DomainConfig}
    (aIn pIn w : Signal dom (BitVec 32)) : PeOut dom :=
  circuit do
    let aReg ← Signal.reg (0#32)
    let pReg ← Signal.reg (0#32)
    let aS := (aReg : Signal dom (BitVec 32))
    let pS := (pReg : Signal dom (BitVec 32))
    aReg <~ aIn
    pReg <~ pIn + aIn * w
    return ({ aOut := aS, pOut := pS } : PeOut dom)

def mesh {dom : DomainConfig}
    (a0 a1 : Signal dom (BitVec 32)) :
    Signal dom (BitVec 32) :=
  let zero : Signal dom (BitVec 32) := Signal.pure (0#32)
  let e_0_0 := pe a0 zero (Signal.pure (1#32))
  let a_0_0 := e_0_0.aOut
  let p_0_0 := e_0_0.pOut
  let e_0_1 := pe a_0_0 zero (Signal.pure (2#32))
  let a_0_1 := e_0_1.aOut
  let p_0_1 := e_0_1.pOut
  let e_1_0 := pe a1 p_0_0 (Signal.pure (3#32))
  let a_1_0 := e_1_0.aOut
  let p_1_0 := e_1_0.pOut
  let e_1_1 := pe a_1_0 p_0_1 (Signal.pure (4#32))
  let a_1_1 := e_1_1.aOut
  let p_1_1 := e_1_1.pOut
  let r0 := p_1_0 ^^^ p_1_1
  let r1 := r0 ^^^ a_0_1
  let r2 := r1 ^^^ a_1_1
  r2

open Lean Elab Command in
elab "#scale_probe" id:ident : command => do
  let declName ← liftCoreM (Lean.resolveGlobalConstNoOverload id)
  liftTermElabM do
    let t0 ← IO.monoMsNow
    let design ← Sparkle.Compiler.Elab.synthesizeHierarchical declName
    let stmts := design.modules.foldl (fun acc m => acc + m.body.length) 0
    IO.eprintln s!"stmts {stmts}"
    let t1 ← IO.monoMsNow
    let opt := design.modules.map Sparkle.IR.Optimize.optimizeModule
    let ostmts := opt.foldl (fun acc m => acc + m.body.length) 0
    IO.eprintln s!"opt_stmts {ostmts}"
    let t2 ← IO.monoMsNow
    let text := String.intercalate "\n" (opt.map Sparkle.Backend.Verilog.emitModule)
    let bytes := text.utf8ByteSize
    IO.eprintln s!"bytes {bytes}"
    let t3 ← IO.monoMsNow
    IO.println s!"SCALE variant=hw n=2 pes=4 elab_ms={t1 - t0} opt_ms={t2 - t1} emit_ms={t3 - t2} modules={design.modules.length} stmts={stmts} opt_stmts={ostmts} bytes={bytes}"

#scale_probe mesh

end GenScalingHw2
