import Sparkle
import Sparkle.Compiler.Elab

open Sparkle.Core.Domain Sparkle.Core.Signal

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace GenScalingRec32

def peP {dom : DomainConfig} (aIn pIn w : Signal dom (BitVec 32)) : Signal dom (BitVec 32) :=
  Signal.register 0#32 (pIn + aIn * w)

def peA {dom : DomainConfig} (aIn : Signal dom (BitVec 32)) : Signal dom (BitVec 32) :=
  Signal.register 0#32 aIn

def peRow {dom : DomainConfig} (i : Nat) (a : Signal dom (BitVec 32)) :
    List (Signal dom (BitVec 32)) → Nat → List (Signal dom (BitVec 32))
  | [], _ => []
  | p :: ps, j => peP a p (Signal.pure (BitVec.ofNat 32 (i * 1000 + j + 1))) :: peRow i (peA a) ps (j + 1)

def meshRows {dom : DomainConfig} :
    Nat → List (Signal dom (BitVec 32)) → List (Signal dom (BitVec 32)) → List (Signal dom (BitVec 32))
  | _, [], ps => ps
  | i, a :: as, ps => meshRows (i + 1) as (peRow i a ps 0)

def xorAll {dom : DomainConfig} : List (Signal dom (BitVec 32)) → Signal dom (BitVec 32)
  | [] => Signal.pure 0#32
  | x :: xs => x ^^^ xorAll xs

def mesh {dom : DomainConfig}
    (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 a26 a27 a28 a29 a30 a31 : Signal dom (BitVec 32)) :
    Signal dom (BitVec 32) :=
  xorAll (meshRows 0 [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, a30, a31] (List.replicate 32 (Signal.pure 0#32)))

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
    IO.println s!"SCALE variant=rec n=32 pes=1024 elab_ms={t1 - t0} opt_ms={t2 - t1} emit_ms={t3 - t2} modules={design.modules.length} stmts={stmts} opt_stmts={ostmts} bytes={bytes}"

#scale_probe mesh

end GenScalingRec32
