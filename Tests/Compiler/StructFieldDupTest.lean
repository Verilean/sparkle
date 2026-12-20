/-
  Regression: reading several fields of ONE call of a stateful plain `def`
  (a `circuit do` body returning a structure) inside another `circuit do`
  must yield ONE copy of that function's state (Issue sparkle-hwmodule-dup).
  Counts registers / memories / instances in the synthesized IR (before and
  after `optimizeModule`) over all modules of the design.

  Behaviour (`main`): `accFn` is a plain stateful record function (two registers
  and a memory written at the count and read at an input address). `sfdOneTop`
  reads all three fields of ONE call, directly and through a `let`; `sfdTwoTop`
  makes TWO calls with different enables and data. Both are run in the JIT for
  48 cycles on fixed input tables and compared cycle by cycle with the Lean
  semantics of the same definitions (`Signal.atTime`). Controls: the two calls
  of `sfdTwoTop` must each equal `sfdOneTop` run on their own inputs, and must
  differ from each other; a value written to the memory is read back later.
-/
import Sparkle
import Sparkle.Compiler.Elab
import Sparkle.IR.Optimize
import Sparkle.Core.JIT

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

open Sparkle.Core.JIT

-- ---------------------------------------------------------------------------
-- Behaviour of field reads of a plain stateful record call (JIT vs Lean semantics)

structure Acc (dom : DomainConfig) where
  sum : Signal dom (BitVec 8)
  cnt : Signal dom (BitVec 4)
  rd  : Signal dom (BitVec 8)

instance {dom : DomainConfig} : Sparkle.Core.HasDomain (Acc dom) dom := ⟨⟩

/-- sum += x and cnt += 1 when `en`; the memory stores x at address cnt when `en`
    and is read at `ra`. -/
def accFn {dom : DomainConfig} (en : Signal dom Bool) (x : Signal dom (BitVec 8))
    (ra : Signal dom (BitVec 4)) : Acc dom :=
  circuit do
    let s ← Signal.reg (0#8)
    let c ← Signal.reg (0#4)
    let sS := (s : Signal dom (BitVec 8))
    let cS := (c : Signal dom (BitVec 4))
    let rd := Signal.memory (dom := dom) (addrWidth := 4) (dataWidth := 8) cS x en ra
    s <~ Signal.mux en (sS + x) sS
    c <~ Signal.mux en (cS + 1#4) cS
    return ({ sum := sS, cnt := cS, rd := rd } : Acc dom)

abbrev D := defaultDomain

/-- One call, all three fields: `sum` directly, `cnt` and `rd` through a `let`; registered
    output (a `circuit do` body needs a register). -/
def sfdOneTop (en : Signal D Bool) (x : Signal D (BitVec 8)) (ra : Signal D (BitVec 4)) :
    Signal D (BitVec 20) :=
  circuit do
    let o ← Signal.reg (0#20)
    let a := accFn en x ra
    let c := a.cnt
    let r := a.rd
    o <~ a.sum ++ c ++ r
    return (o : Signal D (BitVec 20))

/-- Two calls with different enables and data, same read address. -/
def sfdTwoTop (en1 : Signal D Bool) (x1 : Signal D (BitVec 8)) (en2 : Signal D Bool)
    (x2 : Signal D (BitVec 8)) (ra : Signal D (BitVec 4)) : Signal D (BitVec 40) :=
  circuit do
    let o ← Signal.reg (0#40)
    let a := accFn en1 x1 ra
    let b := accFn en2 x2 ra
    o <~ (a.sum ++ a.cnt ++ a.rd) ++ (b.sum ++ b.cnt ++ b.rd)
    return (o : Signal D (BitVec 40))

#checkDup sfdOneTop 3 1 0
#checkDup sfdTwoTop 5 2 0

#sim sfdOneTop
#sim sfdTwoTop

def cycles : Nat := 48
def en1T (t : Nat) : Bool := t % 3 != 2
def x1T (t : Nat) : BitVec 8 := BitVec.ofNat 8 (17 * t + 5)
def en2T (t : Nat) : Bool := t % 4 == 1
def x2T (t : Nat) : BitVec 8 := BitVec.ofNat 8 (29 * t + 200)
/-- The write address of each call at cycle t (its count: enabled cycles before t, mod 16). -/
def cntOf (en : Nat → Bool) (t : Nat) : Nat := ((List.range t).filter en).length % 16
/-- Read address: a spread pattern that never equals either call's write address in the same
    cycle. A read and a write of the same address in one cycle is excluded on purpose: the JIT
    returns the new value there while the Lean semantics (and the IR semantics, and the emitted
    Verilog) return the old one, a separate simulator issue (Issue sparkle-jit-mem-rdw). -/
def raT (t : Nat) : BitVec 4 :=
  let base := (t * 7) / 3
  let pick := ((List.range 3).map (fun k => (base + k) % 16)).find? (fun a =>
    a != cntOf en1T t && a != cntOf en2T t)
  BitVec.ofNat 4 (pick.getD 0)

def sigOf {α : Type} (f : Nat → α) : Signal D α := ⟨f⟩

def oneRef (en : Nat → Bool) (x : Nat → BitVec 8) (t : Nat) : Nat :=
  ((sfdOneTop (sigOf en) (sigOf x) (sigOf raT)).atTime t).toNat

def twoRef (t : Nat) : Nat :=
  ((sfdTwoTop (sigOf en1T) (sigOf x1T) (sigOf en2T) (sigOf x2T) (sigOf raT)).atTime t).toNat

def b (v : Bool) : UInt64 := if v then 1 else 0

def main : IO UInt32 := do
  IO.println "StructFieldDupTest: state counts checked at build time (#checkDup); behaviour:"
  let mut ok := true
  -- one call, run twice (the two input sets of sfdTwoTop)
  let mut oneTr : Array (Array Nat) := #[]
  for (en, x) in [(en1T, x1T), (en2T, x2T)] do
    -- a fresh engine per run: JIT.reset does not clear memories (see Issue sparkle-jit-mem-rdw)
    let one ← sfdOneTop.Sim.load
    let mut tr := #[]
    let mut bad := 0
    for t in [0:cycles] do
      JIT.setInput one.handle 0 (b (en t)); JIT.setInput one.handle 1 (x t).toNat.toUInt64
      JIT.setInput one.handle 2 (raT t).toNat.toUInt64
      JIT.eval one.handle
      let got := (← JIT.getOutput one.handle 0).toNat
      tr := tr.push got
      if got != oneRef en x t then
        bad := bad + 1
        IO.println s!"    t={t}: JIT sum {got / 4096} cnt {(got / 256) % 16} rd {got % 256}, Lean sum {oneRef en x t / 4096} cnt {(oneRef en x t / 256) % 16} rd {oneRef en x t % 256} (ra(t-2) {(raT (t-2)).toNat}, en(t-2) {en (t-2)})"
      JIT.tick one.handle
    oneTr := oneTr.push tr
    IO.println s!"  {if bad == 0 then "✓" else "✗"} sfdOneTop (one call, 3 fields): {cycles} cycles, {bad} differ from the Lean semantics"
    ok := ok && bad == 0
  -- two calls
  let two ← sfdTwoTop.Sim.load
  JIT.reset two.handle
  let mut bad := 0
  let mut aBad := 0
  let mut bBad := 0
  let mut differ := 0
  for t in [0:cycles] do
    JIT.setInput two.handle 0 (b (en1T t)); JIT.setInput two.handle 1 (x1T t).toNat.toUInt64
    JIT.setInput two.handle 2 (b (en2T t)); JIT.setInput two.handle 3 (x2T t).toNat.toUInt64
    JIT.setInput two.handle 4 (raT t).toNat.toUInt64
    JIT.eval two.handle
    let got := (← JIT.getOutput two.handle 0).toNat
    if got != twoRef t then bad := bad + 1
    let hiPart := got / 2 ^ 20
    let loPart := got % 2 ^ 20
    if hiPart != oneTr[0]![t]! then aBad := aBad + 1
    if loPart != oneTr[1]![t]! then bBad := bBad + 1
    if hiPart != loPart then differ := differ + 1
    JIT.tick two.handle
  IO.println s!"  {if bad == 0 then "✓" else "✗"} sfdTwoTop (two calls): {cycles} cycles, {bad} differ from the Lean semantics"
  IO.println s!"  {if aBad == 0 && bBad == 0 then "✓" else "✗"} each call equals one call on its own inputs: first {cycles - aBad}/{cycles}, second {cycles - bBad}/{cycles}"
  IO.println s!"  {if differ > cycles / 2 then "✓" else "✗"} the two calls keep separate state: outputs differ in {differ}/{cycles} cycles"
  ok := ok && bad == 0 && aBad == 0 && bBad == 0 && differ > cycles / 2
  -- memory: a byte written at count c is read back when ra = c later
  let tr := oneTr[0]!
  let mut wr : Array (Nat × Nat × Nat) := #[]     -- (time, address, data) of each write
  let mut cnt := 0
  for t in [0:cycles] do
    if en1T t then
      wr := wr.push (t, cnt % 16, (x1T t).toNat); cnt := cnt + 1
  -- the output is registered: `rd` in the output at t is the memory read of cycle t - 1, which
  -- (synchronous read) returns the value at address raT (t - 2) after the writes before t - 2
  let mut seen := 0
  let mut memBad := 0
  for t in [3:cycles] do
    let a := (raT (t - 2)).toNat
    match (wr.filter (fun (w, ad, _) => ad == a && w < t - 2)).back? with
    | some (_, _, d) =>
      seen := seen + 1
      if tr[t]! % 256 != d then memBad := memBad + 1
    | none => pure ()
  IO.println s!"  {if memBad == 0 && seen > 10 then "✓" else "✗"} memory write then read: {seen - memBad}/{seen} reads return the last value written"
  ok := ok && memBad == 0 && seen > 10
  IO.println (if ok then "ALL PASS" else "FAIL")
  return (if ok then 0 else 1)

end Sparkle.Tests.Compiler.StructFieldDup
