import Sparkle
import Sparkle.Compiler.Elab

open Sparkle.Core.Domain Sparkle.Core.Signal

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace GenScalingHw4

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
    (a0 a1 a2 a3 : Signal dom (BitVec 32)) :
    Signal dom (BitVec 32) :=
  let zero : Signal dom (BitVec 32) := Signal.pure (0#32)
  let e_0_0 := pe a0 zero (Signal.pure (1#32))
  let a_0_0 := e_0_0.aOut
  let p_0_0 := e_0_0.pOut
  let e_0_1 := pe a_0_0 zero (Signal.pure (2#32))
  let a_0_1 := e_0_1.aOut
  let p_0_1 := e_0_1.pOut
  let e_0_2 := pe a_0_1 zero (Signal.pure (3#32))
  let a_0_2 := e_0_2.aOut
  let p_0_2 := e_0_2.pOut
  let e_0_3 := pe a_0_2 zero (Signal.pure (4#32))
  let a_0_3 := e_0_3.aOut
  let p_0_3 := e_0_3.pOut
  let e_1_0 := pe a1 p_0_0 (Signal.pure (5#32))
  let a_1_0 := e_1_0.aOut
  let p_1_0 := e_1_0.pOut
  let e_1_1 := pe a_1_0 p_0_1 (Signal.pure (6#32))
  let a_1_1 := e_1_1.aOut
  let p_1_1 := e_1_1.pOut
  let e_1_2 := pe a_1_1 p_0_2 (Signal.pure (7#32))
  let a_1_2 := e_1_2.aOut
  let p_1_2 := e_1_2.pOut
  let e_1_3 := pe a_1_2 p_0_3 (Signal.pure (8#32))
  let a_1_3 := e_1_3.aOut
  let p_1_3 := e_1_3.pOut
  let e_2_0 := pe a2 p_1_0 (Signal.pure (9#32))
  let a_2_0 := e_2_0.aOut
  let p_2_0 := e_2_0.pOut
  let e_2_1 := pe a_2_0 p_1_1 (Signal.pure (10#32))
  let a_2_1 := e_2_1.aOut
  let p_2_1 := e_2_1.pOut
  let e_2_2 := pe a_2_1 p_1_2 (Signal.pure (11#32))
  let a_2_2 := e_2_2.aOut
  let p_2_2 := e_2_2.pOut
  let e_2_3 := pe a_2_2 p_1_3 (Signal.pure (12#32))
  let a_2_3 := e_2_3.aOut
  let p_2_3 := e_2_3.pOut
  let e_3_0 := pe a3 p_2_0 (Signal.pure (13#32))
  let a_3_0 := e_3_0.aOut
  let p_3_0 := e_3_0.pOut
  let e_3_1 := pe a_3_0 p_2_1 (Signal.pure (14#32))
  let a_3_1 := e_3_1.aOut
  let p_3_1 := e_3_1.pOut
  let e_3_2 := pe a_3_1 p_2_2 (Signal.pure (15#32))
  let a_3_2 := e_3_2.aOut
  let p_3_2 := e_3_2.pOut
  let e_3_3 := pe a_3_2 p_2_3 (Signal.pure (16#32))
  let a_3_3 := e_3_3.aOut
  let p_3_3 := e_3_3.pOut
  let r0 := p_3_0 ^^^ p_3_1
  let r1 := r0 ^^^ p_3_2
  let r2 := r1 ^^^ p_3_3
  let r3 := r2 ^^^ a_0_3
  let r4 := r3 ^^^ a_1_3
  let r5 := r4 ^^^ a_2_3
  let r6 := r5 ^^^ a_3_3
  r6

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
    IO.println s!"SCALE variant=hw n=4 pes=16 elab_ms={t1 - t0} opt_ms={t2 - t1} emit_ms={t3 - t2} modules={design.modules.length} stmts={stmts} opt_stmts={ostmts} bytes={bytes}"

#scale_probe mesh

end GenScalingHw4
