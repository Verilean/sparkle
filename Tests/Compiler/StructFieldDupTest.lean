/-
  Regression: reading several fields of ONE call of a stateful plain `def`
  (a `circuit do` body returning a structure) inside another `circuit do`
  must yield ONE copy of that function's state (Issue sparkle-hwmodule-dup).
  Counts registers / memories / instances in the synthesized IR (before and
  after `optimizeModule`) over all modules of the design.
-/
import Sparkle
import Sparkle.Compiler.Elab
import Sparkle.IR.Optimize

namespace Sparkle.Tests.Compiler.StructFieldDup

open Sparkle.Core.Domain
open Sparkle.Core.Signal
open Lean Meta

structure Frame (dom : DomainConfig) where
  outData  : Signal dom (BitVec 8)
  outValid : Signal dom Bool
  busy     : Signal dom Bool
  phase    : Signal dom (BitVec 3)

instance {dom : DomainConfig} : Sparkle.Core.HasDomain (Frame dom) dom := ⟨⟩

/-- stateful plain def: registers + one memory. -/
def frameFn {dom : DomainConfig} (inV : Signal dom Bool) (inB : Signal dom (BitVec 8))
    (outReady : Signal dom Bool) : Frame dom :=
  circuit do
    let ph ← Signal.reg (0#3)
    let cnt ← Signal.reg (0#4)
    let phS := (ph : Signal dom (BitVec 3))
    let cntS := (cnt : Signal dom (BitVec 4))
    let mem := Signal.memory (dom := dom) (addrWidth := 4) (dataWidth := 8)
      (cntS) inB inV cntS
    ph <~ Signal.mux inV (phS + 1#3) phS
    cnt <~ Signal.mux outReady (cntS + 1#4) cntS
    return ({ outData := mem, outValid := inV &&& outReady,
              busy := Signal.mux (Signal.beq phS (Signal.pure 0#3)) (Signal.pure false) (Signal.pure true), phase := phS } : Frame dom)

/-- caller: several fields of one call, directly and through a `let`. -/
def caller {dom : DomainConfig} (inV : Signal dom Bool) (inB : Signal dom (BitVec 8))
    (outReady : Signal dom Bool) : Signal dom (BitVec 8) :=
  circuit do
    let r ← Signal.reg (0#8)
    let rS := (r : Signal dom (BitVec 8))
    let fr := frameFn inV inB outReady
    let d := fr.outData
    r <~ Signal.mux (fr.outValid &&& fr.busy) (d + rS) rS
    return Signal.mux (Signal.beq fr.phase (Signal.pure 0#3)) rS d

open Sparkle.IR.AST in
def counts (d : Design) (opt : Bool) : Nat × Nat × Nat :=
  d.modules.foldl (fun (r, m, i) mod =>
    let mod := if opt then Sparkle.IR.Optimize.optimizeModule mod else mod
    mod.body.foldl (fun (r, m, i) s => match s with
      | .register .. => (r + 1, m, i)
      | .memory .. => (r, m + 1, i)
      | .inst .. => (r, m, i + 1)
      | _ => (r, m, i)) (r, m, i)) (0, 0, 0)

open Lean Elab Command in
/-- Elaborate `id` and require the optimized design to hold exactly
    `regs` registers, `mems` memories and `insts` sub-module instances in
    total (all modules).  `frameFn` alone has 2 registers + 1 memory; a
    caller owns 1 register more, and reading a field prunes the state that
    field does not need.  Before the fix a field read through the call's
    sub-module instance came on top of the inlined copy of the same state. -/
elab "#checkDup" id:ident regs:num mems:num insts:num : command => do
  let declName ← liftCoreM (Lean.resolveGlobalConstNoOverload id)
  liftTermElabM do
    let d ← Sparkle.Compiler.Elab.synthesizeHierarchical declName
    let (r, m, i) := counts d false
    let (r', m', i') := counts d true
    logInfo m!"{id.getId}: raw (reg,mem,inst)={(r, m, i)} optimized={(r', m', i')}"
    unless r' == regs.getNat && m' == mems.getNat && i' == insts.getNat do
      throwError "{id.getId}: duplicated state — optimized (reg,mem,inst)={(r', m', i')}, expected {(regs.getNat, mems.getNat, insts.getNat)}"

#checkDup caller 3 1 0

def cV1 {dom : DomainConfig} (inV : Signal dom Bool) (inB : Signal dom (BitVec 8))
    (outReady : Signal dom Bool) : Signal dom (BitVec 8) :=
  circuit do
    let r ← Signal.reg (0#8)
    let rS := (r : Signal dom (BitVec 8))
    let fr := frameFn inV inB outReady
    r <~ Signal.mux fr.busy fr.outData rS
    return rS
#checkDup cV1 3 1 0

def cV2 {dom : DomainConfig} (inV : Signal dom Bool) (inB : Signal dom (BitVec 8))
    (outReady : Signal dom Bool) : Signal dom (BitVec 8) :=
  circuit do
    let r ← Signal.reg (0#8)
    let rS := (r : Signal dom (BitVec 8))
    let fr := frameFn inV inB outReady
    r <~ Signal.mux fr.outValid fr.outData rS
    return rS
#checkDup cV2 2 1 0

def cV3 {dom : DomainConfig} (inV : Signal dom Bool) (inB : Signal dom (BitVec 8))
    (outReady : Signal dom Bool) : Signal dom (BitVec 8) :=
  circuit do
    let r ← Signal.reg (0#8)
    let rS := (r : Signal dom (BitVec 8))
    let fr := frameFn inV inB outReady
    r <~ Signal.mux fr.outValid (Signal.pure 1#8) rS
    return rS
#checkDup cV3 1 0 0


def cV4 {dom : DomainConfig} (inV : Signal dom Bool) (inB : Signal dom (BitVec 8))
    (outReady : Signal dom Bool) : Signal dom (BitVec 8) :=
  circuit do
    let r ← Signal.reg (0#8)
    let rS := (r : Signal dom (BitVec 8))
    let fr := frameFn inV inB outReady
    let d := fr.outData
    r <~ Signal.mux fr.busy d rS
    return rS
#checkDup cV4 3 1 0

def cV5 {dom : DomainConfig} (inV : Signal dom Bool) (inB : Signal dom (BitVec 8))
    (outReady : Signal dom Bool) : Signal dom (BitVec 8) :=
  circuit do
    let r ← Signal.reg (0#8)
    let rS := (r : Signal dom (BitVec 8))
    let fr := frameFn inV inB outReady
    r <~ Signal.mux (Signal.beq fr.phase (Signal.pure 0#3)) fr.outData rS
    return rS
#checkDup cV5 3 1 0

def cB {dom : DomainConfig} (inV : Signal dom Bool) (inB : Signal dom (BitVec 8))
    (outReady : Signal dom Bool) : Signal dom (BitVec 8) :=
  circuit do
    let r ← Signal.reg (0#8)
    let rS := (r : Signal dom (BitVec 8))
    let fr := frameFn inV inB outReady
    r <~ Signal.mux fr.busy (Signal.pure 1#8) rS
    return rS
#checkDup cB 2 0 0

def cD {dom : DomainConfig} (inV : Signal dom Bool) (inB : Signal dom (BitVec 8))
    (outReady : Signal dom Bool) : Signal dom (BitVec 8) :=
  circuit do
    let r ← Signal.reg (0#8)
    let rS := (r : Signal dom (BitVec 8))
    let fr := frameFn inV inB outReady
    r <~ Signal.mux (Signal.pure true) fr.outData rS
    return rS
#checkDup cD 2 1 0

def cP {dom : DomainConfig} (inV : Signal dom Bool) (inB : Signal dom (BitVec 8))
    (outReady : Signal dom Bool) : Signal dom (BitVec 8) :=
  circuit do
    let r ← Signal.reg (0#8)
    let rS := (r : Signal dom (BitVec 8))
    let fr := frameFn inV inB outReady
    r <~ Signal.mux (Signal.beq fr.phase (Signal.pure 0#3)) (Signal.pure 1#8) rS
    return rS
#checkDup cP 2 0 0

def cVD {dom : DomainConfig} (inV : Signal dom Bool) (inB : Signal dom (BitVec 8))
    (outReady : Signal dom Bool) : Signal dom (BitVec 8) :=
  circuit do
    let r ← Signal.reg (0#8)
    let rS := (r : Signal dom (BitVec 8))
    let fr := frameFn inV inB outReady
    r <~ Signal.mux fr.outValid fr.outData rS
    return rS
#checkDup cVD 2 1 0

def main : IO UInt32 := do
  IO.println "StructFieldDupTest: checks run at build time (#checkDup)"
  return 0

end Sparkle.Tests.Compiler.StructFieldDup
