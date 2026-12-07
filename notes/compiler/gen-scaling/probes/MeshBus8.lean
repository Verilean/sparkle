import Sparkle
import Sparkle.Compiler.Elab

open Sparkle.Core.Domain Sparkle.Core.Signal

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace GenScalingBus8

def peP {dom : DomainConfig} (aIn pIn w : Signal dom (BitVec 32)) : Signal dom (BitVec 32) :=
  Signal.register 0#32 (pIn + aIn * w)

def peA {dom : DomainConfig} (aIn : Signal dom (BitVec 32)) : Signal dom (BitVec 32) :=
  Signal.register 0#32 aIn

def mesh {dom : DomainConfig}
    (a0 a1 a2 a3 a4 a5 a6 a7 : Signal dom (BitVec 32)) :
    Signal dom (BitVec 2048) :=
  let zero : Signal dom (BitVec 32) := Signal.pure (0#32)
  let a_0_0 := peA a0
  let p_0_0 := peP a0 zero (Signal.pure (1#32))
  let a_0_1 := peA a_0_0
  let p_0_1 := peP a_0_0 zero (Signal.pure (2#32))
  let a_0_2 := peA a_0_1
  let p_0_2 := peP a_0_1 zero (Signal.pure (3#32))
  let a_0_3 := peA a_0_2
  let p_0_3 := peP a_0_2 zero (Signal.pure (4#32))
  let a_0_4 := peA a_0_3
  let p_0_4 := peP a_0_3 zero (Signal.pure (5#32))
  let a_0_5 := peA a_0_4
  let p_0_5 := peP a_0_4 zero (Signal.pure (6#32))
  let a_0_6 := peA a_0_5
  let p_0_6 := peP a_0_5 zero (Signal.pure (7#32))
  let a_0_7 := peA a_0_6
  let p_0_7 := peP a_0_6 zero (Signal.pure (8#32))
  let a_1_0 := peA a1
  let p_1_0 := peP a1 p_0_0 (Signal.pure (9#32))
  let a_1_1 := peA a_1_0
  let p_1_1 := peP a_1_0 p_0_1 (Signal.pure (10#32))
  let a_1_2 := peA a_1_1
  let p_1_2 := peP a_1_1 p_0_2 (Signal.pure (11#32))
  let a_1_3 := peA a_1_2
  let p_1_3 := peP a_1_2 p_0_3 (Signal.pure (12#32))
  let a_1_4 := peA a_1_3
  let p_1_4 := peP a_1_3 p_0_4 (Signal.pure (13#32))
  let a_1_5 := peA a_1_4
  let p_1_5 := peP a_1_4 p_0_5 (Signal.pure (14#32))
  let a_1_6 := peA a_1_5
  let p_1_6 := peP a_1_5 p_0_6 (Signal.pure (15#32))
  let a_1_7 := peA a_1_6
  let p_1_7 := peP a_1_6 p_0_7 (Signal.pure (16#32))
  let a_2_0 := peA a2
  let p_2_0 := peP a2 p_1_0 (Signal.pure (17#32))
  let a_2_1 := peA a_2_0
  let p_2_1 := peP a_2_0 p_1_1 (Signal.pure (18#32))
  let a_2_2 := peA a_2_1
  let p_2_2 := peP a_2_1 p_1_2 (Signal.pure (19#32))
  let a_2_3 := peA a_2_2
  let p_2_3 := peP a_2_2 p_1_3 (Signal.pure (20#32))
  let a_2_4 := peA a_2_3
  let p_2_4 := peP a_2_3 p_1_4 (Signal.pure (21#32))
  let a_2_5 := peA a_2_4
  let p_2_5 := peP a_2_4 p_1_5 (Signal.pure (22#32))
  let a_2_6 := peA a_2_5
  let p_2_6 := peP a_2_5 p_1_6 (Signal.pure (23#32))
  let a_2_7 := peA a_2_6
  let p_2_7 := peP a_2_6 p_1_7 (Signal.pure (24#32))
  let a_3_0 := peA a3
  let p_3_0 := peP a3 p_2_0 (Signal.pure (25#32))
  let a_3_1 := peA a_3_0
  let p_3_1 := peP a_3_0 p_2_1 (Signal.pure (26#32))
  let a_3_2 := peA a_3_1
  let p_3_2 := peP a_3_1 p_2_2 (Signal.pure (27#32))
  let a_3_3 := peA a_3_2
  let p_3_3 := peP a_3_2 p_2_3 (Signal.pure (28#32))
  let a_3_4 := peA a_3_3
  let p_3_4 := peP a_3_3 p_2_4 (Signal.pure (29#32))
  let a_3_5 := peA a_3_4
  let p_3_5 := peP a_3_4 p_2_5 (Signal.pure (30#32))
  let a_3_6 := peA a_3_5
  let p_3_6 := peP a_3_5 p_2_6 (Signal.pure (31#32))
  let a_3_7 := peA a_3_6
  let p_3_7 := peP a_3_6 p_2_7 (Signal.pure (32#32))
  let a_4_0 := peA a4
  let p_4_0 := peP a4 p_3_0 (Signal.pure (33#32))
  let a_4_1 := peA a_4_0
  let p_4_1 := peP a_4_0 p_3_1 (Signal.pure (34#32))
  let a_4_2 := peA a_4_1
  let p_4_2 := peP a_4_1 p_3_2 (Signal.pure (35#32))
  let a_4_3 := peA a_4_2
  let p_4_3 := peP a_4_2 p_3_3 (Signal.pure (36#32))
  let a_4_4 := peA a_4_3
  let p_4_4 := peP a_4_3 p_3_4 (Signal.pure (37#32))
  let a_4_5 := peA a_4_4
  let p_4_5 := peP a_4_4 p_3_5 (Signal.pure (38#32))
  let a_4_6 := peA a_4_5
  let p_4_6 := peP a_4_5 p_3_6 (Signal.pure (39#32))
  let a_4_7 := peA a_4_6
  let p_4_7 := peP a_4_6 p_3_7 (Signal.pure (40#32))
  let a_5_0 := peA a5
  let p_5_0 := peP a5 p_4_0 (Signal.pure (41#32))
  let a_5_1 := peA a_5_0
  let p_5_1 := peP a_5_0 p_4_1 (Signal.pure (42#32))
  let a_5_2 := peA a_5_1
  let p_5_2 := peP a_5_1 p_4_2 (Signal.pure (43#32))
  let a_5_3 := peA a_5_2
  let p_5_3 := peP a_5_2 p_4_3 (Signal.pure (44#32))
  let a_5_4 := peA a_5_3
  let p_5_4 := peP a_5_3 p_4_4 (Signal.pure (45#32))
  let a_5_5 := peA a_5_4
  let p_5_5 := peP a_5_4 p_4_5 (Signal.pure (46#32))
  let a_5_6 := peA a_5_5
  let p_5_6 := peP a_5_5 p_4_6 (Signal.pure (47#32))
  let a_5_7 := peA a_5_6
  let p_5_7 := peP a_5_6 p_4_7 (Signal.pure (48#32))
  let a_6_0 := peA a6
  let p_6_0 := peP a6 p_5_0 (Signal.pure (49#32))
  let a_6_1 := peA a_6_0
  let p_6_1 := peP a_6_0 p_5_1 (Signal.pure (50#32))
  let a_6_2 := peA a_6_1
  let p_6_2 := peP a_6_1 p_5_2 (Signal.pure (51#32))
  let a_6_3 := peA a_6_2
  let p_6_3 := peP a_6_2 p_5_3 (Signal.pure (52#32))
  let a_6_4 := peA a_6_3
  let p_6_4 := peP a_6_3 p_5_4 (Signal.pure (53#32))
  let a_6_5 := peA a_6_4
  let p_6_5 := peP a_6_4 p_5_5 (Signal.pure (54#32))
  let a_6_6 := peA a_6_5
  let p_6_6 := peP a_6_5 p_5_6 (Signal.pure (55#32))
  let a_6_7 := peA a_6_6
  let p_6_7 := peP a_6_6 p_5_7 (Signal.pure (56#32))
  let a_7_0 := peA a7
  let p_7_0 := peP a7 p_6_0 (Signal.pure (57#32))
  let a_7_1 := peA a_7_0
  let p_7_1 := peP a_7_0 p_6_1 (Signal.pure (58#32))
  let a_7_2 := peA a_7_1
  let p_7_2 := peP a_7_1 p_6_2 (Signal.pure (59#32))
  let a_7_3 := peA a_7_2
  let p_7_3 := peP a_7_2 p_6_3 (Signal.pure (60#32))
  let a_7_4 := peA a_7_3
  let p_7_4 := peP a_7_3 p_6_4 (Signal.pure (61#32))
  let a_7_5 := peA a_7_4
  let p_7_5 := peP a_7_4 p_6_5 (Signal.pure (62#32))
  let a_7_6 := peA a_7_5
  let p_7_6 := peP a_7_5 p_6_6 (Signal.pure (63#32))
  let a_7_7 := peA a_7_6
  let p_7_7 := peP a_7_6 p_6_7 (Signal.pure (64#32))
  p_0_0 ++ p_0_1 ++ p_0_2 ++ p_0_3 ++ p_0_4 ++ p_0_5 ++ p_0_6 ++ p_0_7 ++ p_1_0 ++ p_1_1 ++ p_1_2 ++ p_1_3 ++ p_1_4 ++ p_1_5 ++ p_1_6 ++ p_1_7 ++ p_2_0 ++ p_2_1 ++ p_2_2 ++ p_2_3 ++ p_2_4 ++ p_2_5 ++ p_2_6 ++ p_2_7 ++ p_3_0 ++ p_3_1 ++ p_3_2 ++ p_3_3 ++ p_3_4 ++ p_3_5 ++ p_3_6 ++ p_3_7 ++ p_4_0 ++ p_4_1 ++ p_4_2 ++ p_4_3 ++ p_4_4 ++ p_4_5 ++ p_4_6 ++ p_4_7 ++ p_5_0 ++ p_5_1 ++ p_5_2 ++ p_5_3 ++ p_5_4 ++ p_5_5 ++ p_5_6 ++ p_5_7 ++ p_6_0 ++ p_6_1 ++ p_6_2 ++ p_6_3 ++ p_6_4 ++ p_6_5 ++ p_6_6 ++ p_6_7 ++ p_7_0 ++ p_7_1 ++ p_7_2 ++ p_7_3 ++ p_7_4 ++ p_7_5 ++ p_7_6 ++ p_7_7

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
    IO.println s!"SCALE variant=bus n=8 pes=64 elab_ms={t1 - t0} opt_ms={t2 - t1} emit_ms={t3 - t2} modules={design.modules.length} stmts={stmts} opt_stmts={ostmts} bytes={bytes}"

#scale_probe mesh

end GenScalingBus8
