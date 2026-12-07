import Sparkle
import Sparkle.Compiler.Elab

open Sparkle.Core.Domain Sparkle.Core.Signal

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace GenScalingHw8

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
    (a0 a1 a2 a3 a4 a5 a6 a7 : Signal dom (BitVec 32)) :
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
  let e_0_4 := pe a_0_3 zero (Signal.pure (5#32))
  let a_0_4 := e_0_4.aOut
  let p_0_4 := e_0_4.pOut
  let e_0_5 := pe a_0_4 zero (Signal.pure (6#32))
  let a_0_5 := e_0_5.aOut
  let p_0_5 := e_0_5.pOut
  let e_0_6 := pe a_0_5 zero (Signal.pure (7#32))
  let a_0_6 := e_0_6.aOut
  let p_0_6 := e_0_6.pOut
  let e_0_7 := pe a_0_6 zero (Signal.pure (8#32))
  let a_0_7 := e_0_7.aOut
  let p_0_7 := e_0_7.pOut
  let e_1_0 := pe a1 p_0_0 (Signal.pure (9#32))
  let a_1_0 := e_1_0.aOut
  let p_1_0 := e_1_0.pOut
  let e_1_1 := pe a_1_0 p_0_1 (Signal.pure (10#32))
  let a_1_1 := e_1_1.aOut
  let p_1_1 := e_1_1.pOut
  let e_1_2 := pe a_1_1 p_0_2 (Signal.pure (11#32))
  let a_1_2 := e_1_2.aOut
  let p_1_2 := e_1_2.pOut
  let e_1_3 := pe a_1_2 p_0_3 (Signal.pure (12#32))
  let a_1_3 := e_1_3.aOut
  let p_1_3 := e_1_3.pOut
  let e_1_4 := pe a_1_3 p_0_4 (Signal.pure (13#32))
  let a_1_4 := e_1_4.aOut
  let p_1_4 := e_1_4.pOut
  let e_1_5 := pe a_1_4 p_0_5 (Signal.pure (14#32))
  let a_1_5 := e_1_5.aOut
  let p_1_5 := e_1_5.pOut
  let e_1_6 := pe a_1_5 p_0_6 (Signal.pure (15#32))
  let a_1_6 := e_1_6.aOut
  let p_1_6 := e_1_6.pOut
  let e_1_7 := pe a_1_6 p_0_7 (Signal.pure (16#32))
  let a_1_7 := e_1_7.aOut
  let p_1_7 := e_1_7.pOut
  let e_2_0 := pe a2 p_1_0 (Signal.pure (17#32))
  let a_2_0 := e_2_0.aOut
  let p_2_0 := e_2_0.pOut
  let e_2_1 := pe a_2_0 p_1_1 (Signal.pure (18#32))
  let a_2_1 := e_2_1.aOut
  let p_2_1 := e_2_1.pOut
  let e_2_2 := pe a_2_1 p_1_2 (Signal.pure (19#32))
  let a_2_2 := e_2_2.aOut
  let p_2_2 := e_2_2.pOut
  let e_2_3 := pe a_2_2 p_1_3 (Signal.pure (20#32))
  let a_2_3 := e_2_3.aOut
  let p_2_3 := e_2_3.pOut
  let e_2_4 := pe a_2_3 p_1_4 (Signal.pure (21#32))
  let a_2_4 := e_2_4.aOut
  let p_2_4 := e_2_4.pOut
  let e_2_5 := pe a_2_4 p_1_5 (Signal.pure (22#32))
  let a_2_5 := e_2_5.aOut
  let p_2_5 := e_2_5.pOut
  let e_2_6 := pe a_2_5 p_1_6 (Signal.pure (23#32))
  let a_2_6 := e_2_6.aOut
  let p_2_6 := e_2_6.pOut
  let e_2_7 := pe a_2_6 p_1_7 (Signal.pure (24#32))
  let a_2_7 := e_2_7.aOut
  let p_2_7 := e_2_7.pOut
  let e_3_0 := pe a3 p_2_0 (Signal.pure (25#32))
  let a_3_0 := e_3_0.aOut
  let p_3_0 := e_3_0.pOut
  let e_3_1 := pe a_3_0 p_2_1 (Signal.pure (26#32))
  let a_3_1 := e_3_1.aOut
  let p_3_1 := e_3_1.pOut
  let e_3_2 := pe a_3_1 p_2_2 (Signal.pure (27#32))
  let a_3_2 := e_3_2.aOut
  let p_3_2 := e_3_2.pOut
  let e_3_3 := pe a_3_2 p_2_3 (Signal.pure (28#32))
  let a_3_3 := e_3_3.aOut
  let p_3_3 := e_3_3.pOut
  let e_3_4 := pe a_3_3 p_2_4 (Signal.pure (29#32))
  let a_3_4 := e_3_4.aOut
  let p_3_4 := e_3_4.pOut
  let e_3_5 := pe a_3_4 p_2_5 (Signal.pure (30#32))
  let a_3_5 := e_3_5.aOut
  let p_3_5 := e_3_5.pOut
  let e_3_6 := pe a_3_5 p_2_6 (Signal.pure (31#32))
  let a_3_6 := e_3_6.aOut
  let p_3_6 := e_3_6.pOut
  let e_3_7 := pe a_3_6 p_2_7 (Signal.pure (32#32))
  let a_3_7 := e_3_7.aOut
  let p_3_7 := e_3_7.pOut
  let e_4_0 := pe a4 p_3_0 (Signal.pure (33#32))
  let a_4_0 := e_4_0.aOut
  let p_4_0 := e_4_0.pOut
  let e_4_1 := pe a_4_0 p_3_1 (Signal.pure (34#32))
  let a_4_1 := e_4_1.aOut
  let p_4_1 := e_4_1.pOut
  let e_4_2 := pe a_4_1 p_3_2 (Signal.pure (35#32))
  let a_4_2 := e_4_2.aOut
  let p_4_2 := e_4_2.pOut
  let e_4_3 := pe a_4_2 p_3_3 (Signal.pure (36#32))
  let a_4_3 := e_4_3.aOut
  let p_4_3 := e_4_3.pOut
  let e_4_4 := pe a_4_3 p_3_4 (Signal.pure (37#32))
  let a_4_4 := e_4_4.aOut
  let p_4_4 := e_4_4.pOut
  let e_4_5 := pe a_4_4 p_3_5 (Signal.pure (38#32))
  let a_4_5 := e_4_5.aOut
  let p_4_5 := e_4_5.pOut
  let e_4_6 := pe a_4_5 p_3_6 (Signal.pure (39#32))
  let a_4_6 := e_4_6.aOut
  let p_4_6 := e_4_6.pOut
  let e_4_7 := pe a_4_6 p_3_7 (Signal.pure (40#32))
  let a_4_7 := e_4_7.aOut
  let p_4_7 := e_4_7.pOut
  let e_5_0 := pe a5 p_4_0 (Signal.pure (41#32))
  let a_5_0 := e_5_0.aOut
  let p_5_0 := e_5_0.pOut
  let e_5_1 := pe a_5_0 p_4_1 (Signal.pure (42#32))
  let a_5_1 := e_5_1.aOut
  let p_5_1 := e_5_1.pOut
  let e_5_2 := pe a_5_1 p_4_2 (Signal.pure (43#32))
  let a_5_2 := e_5_2.aOut
  let p_5_2 := e_5_2.pOut
  let e_5_3 := pe a_5_2 p_4_3 (Signal.pure (44#32))
  let a_5_3 := e_5_3.aOut
  let p_5_3 := e_5_3.pOut
  let e_5_4 := pe a_5_3 p_4_4 (Signal.pure (45#32))
  let a_5_4 := e_5_4.aOut
  let p_5_4 := e_5_4.pOut
  let e_5_5 := pe a_5_4 p_4_5 (Signal.pure (46#32))
  let a_5_5 := e_5_5.aOut
  let p_5_5 := e_5_5.pOut
  let e_5_6 := pe a_5_5 p_4_6 (Signal.pure (47#32))
  let a_5_6 := e_5_6.aOut
  let p_5_6 := e_5_6.pOut
  let e_5_7 := pe a_5_6 p_4_7 (Signal.pure (48#32))
  let a_5_7 := e_5_7.aOut
  let p_5_7 := e_5_7.pOut
  let e_6_0 := pe a6 p_5_0 (Signal.pure (49#32))
  let a_6_0 := e_6_0.aOut
  let p_6_0 := e_6_0.pOut
  let e_6_1 := pe a_6_0 p_5_1 (Signal.pure (50#32))
  let a_6_1 := e_6_1.aOut
  let p_6_1 := e_6_1.pOut
  let e_6_2 := pe a_6_1 p_5_2 (Signal.pure (51#32))
  let a_6_2 := e_6_2.aOut
  let p_6_2 := e_6_2.pOut
  let e_6_3 := pe a_6_2 p_5_3 (Signal.pure (52#32))
  let a_6_3 := e_6_3.aOut
  let p_6_3 := e_6_3.pOut
  let e_6_4 := pe a_6_3 p_5_4 (Signal.pure (53#32))
  let a_6_4 := e_6_4.aOut
  let p_6_4 := e_6_4.pOut
  let e_6_5 := pe a_6_4 p_5_5 (Signal.pure (54#32))
  let a_6_5 := e_6_5.aOut
  let p_6_5 := e_6_5.pOut
  let e_6_6 := pe a_6_5 p_5_6 (Signal.pure (55#32))
  let a_6_6 := e_6_6.aOut
  let p_6_6 := e_6_6.pOut
  let e_6_7 := pe a_6_6 p_5_7 (Signal.pure (56#32))
  let a_6_7 := e_6_7.aOut
  let p_6_7 := e_6_7.pOut
  let e_7_0 := pe a7 p_6_0 (Signal.pure (57#32))
  let a_7_0 := e_7_0.aOut
  let p_7_0 := e_7_0.pOut
  let e_7_1 := pe a_7_0 p_6_1 (Signal.pure (58#32))
  let a_7_1 := e_7_1.aOut
  let p_7_1 := e_7_1.pOut
  let e_7_2 := pe a_7_1 p_6_2 (Signal.pure (59#32))
  let a_7_2 := e_7_2.aOut
  let p_7_2 := e_7_2.pOut
  let e_7_3 := pe a_7_2 p_6_3 (Signal.pure (60#32))
  let a_7_3 := e_7_3.aOut
  let p_7_3 := e_7_3.pOut
  let e_7_4 := pe a_7_3 p_6_4 (Signal.pure (61#32))
  let a_7_4 := e_7_4.aOut
  let p_7_4 := e_7_4.pOut
  let e_7_5 := pe a_7_4 p_6_5 (Signal.pure (62#32))
  let a_7_5 := e_7_5.aOut
  let p_7_5 := e_7_5.pOut
  let e_7_6 := pe a_7_5 p_6_6 (Signal.pure (63#32))
  let a_7_6 := e_7_6.aOut
  let p_7_6 := e_7_6.pOut
  let e_7_7 := pe a_7_6 p_6_7 (Signal.pure (64#32))
  let a_7_7 := e_7_7.aOut
  let p_7_7 := e_7_7.pOut
  let r0 := p_7_0 ^^^ p_7_1
  let r1 := r0 ^^^ p_7_2
  let r2 := r1 ^^^ p_7_3
  let r3 := r2 ^^^ p_7_4
  let r4 := r3 ^^^ p_7_5
  let r5 := r4 ^^^ p_7_6
  let r6 := r5 ^^^ p_7_7
  let r7 := r6 ^^^ a_0_7
  let r8 := r7 ^^^ a_1_7
  let r9 := r8 ^^^ a_2_7
  let r10 := r9 ^^^ a_3_7
  let r11 := r10 ^^^ a_4_7
  let r12 := r11 ^^^ a_5_7
  let r13 := r12 ^^^ a_6_7
  let r14 := r13 ^^^ a_7_7
  r14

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
    IO.println s!"SCALE variant=hw n=8 pes=64 elab_ms={t1 - t0} opt_ms={t2 - t1} emit_ms={t3 - t2} modules={design.modules.length} stmts={stmts} opt_stmts={ostmts} bytes={bytes}"

#scale_probe mesh

end GenScalingHw8
