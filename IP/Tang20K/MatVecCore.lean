/-
  Tang Nano 20K ternary matrix–vector unit: the 64×64 core.
  Contract: notes/tang20k/bitlinear-plan.md §2–§3.

  * weights: 1024 × 8 bit, synchronous read (`Signal.memory`), byte `16 i + q`
    holds the codes of row `i`, columns `4 q .. 4 q + 3` (column `4 q + r` in
    bits `2 r + 1 .. 2 r`);
  * x: 64 × 8 bit signed, combinational read; y: 64 × 16 bit, combinational
    read port for the protocol layer;
  * one MAC per cycle.  `c` counts the cycles of a run from 0.  At cycle `c`
    the weight byte `⌊c / 4⌋` is addressed; its data arrive at `c + 1`, where
    MAC `m = c` (row `m / 64`, column `m % 64`) updates the accumulator.  A row
    starts with `acc := t(m)` instead of a clear, so rows follow each other
    without a gap.  The row result is written to y at the same edge as its
    last MAC.
  * `start` is looked at only when idle.  `done` stays high from the end of a
    run until the next `start`; `cycles` holds the length of the last run.
  The weight and x write ports must not be used while `busy` (the protocol
  layer guarantees it).
  Proof boundary: only the integer bound (`MatVecSpec.psum_bound`) is proved;
  agreement with `matvecSpec` is checked by JIT simulation
  (Tests/Tang20K/MatVecCoreTest.lean), not by a `Signal`-level theorem.
-/
import Sparkle
import Sparkle.Compiler.Elab

namespace Sparkle.IP.Tang20K.MatVec

open Sparkle.Core.Domain
open Sparkle.Core.Signal

structure CoreOut (dom : DomainConfig) where
  busy : Signal dom Bool
  done : Signal dom Bool
  yData : Signal dom (BitVec 16)
  cycles : Signal dom (BitVec 32)

instance {dom : DomainConfig} : Sparkle.Core.HasDomain (CoreOut dom) dom := ⟨⟩

@[hardware_module] def matVecCore {dom : DomainConfig}
    (wAddr : Signal dom (BitVec 10)) (wData : Signal dom (BitVec 8)) (wEn : Signal dom Bool)
    (xAddr : Signal dom (BitVec 6)) (xData : Signal dom (BitVec 8)) (xEn : Signal dom Bool)
    (start : Signal dom Bool) (yAddr : Signal dom (BitVec 6)) : CoreOut dom :=
  circuit do
    let runR ← Signal.reg false          -- a run is in progress
    let cR ← Signal.reg (0#13)           -- cycle of the run, 0 .. 4096
    let accR ← Signal.reg (0#16)
    let cycR ← Signal.reg (0#32)
    let doneR ← Signal.reg false
    let run := (runR : Signal dom Bool)
    let c := (cR : Signal dom (BitVec 13))
    let acc := (accR : Signal dom (BitVec 16))
    -- MAC index of the data arriving this cycle: m = c - 1 (valid when run ∧ c ≥ 1)
    let m := c - 1#13
    let macNow := run &&& (~~~ (c === 0#13))
    let lastMac := run &&& (c === 4096#13)
    -- weight byte for MAC c, addressed this cycle (data next cycle)
    let wRd := Signal.map (fun v => BitVec.extractLsb' 2 10 v) c
    let wByte := Signal.memory wAddr wData wEn wRd
    let r := Signal.map (fun v => BitVec.extractLsb' 0 2 v) m
    let j := Signal.map (fun v => BitVec.extractLsb' 0 6 v) m
    let i := Signal.map (fun v => BitVec.extractLsb' 6 6 v) m
    -- the code of column 4q + r: a 4-way select of fixed bit slices (a variable shift of the
    -- memory output followed by a slice is refused by synthesis)
    let c0 := Signal.map (fun v => BitVec.extractLsb' 0 2 v) wByte
    let c1 := Signal.map (fun v => BitVec.extractLsb' 2 2 v) wByte
    let c2 := Signal.map (fun v => BitVec.extractLsb' 4 2 v) wByte
    let c3 := Signal.map (fun v => BitVec.extractLsb' 6 2 v) wByte
    let code := Signal.mux (r === 0#2) c0 (Signal.mux (r === 1#2) c1 (Signal.mux (r === 2#2) c2 c3))
    let xByte := Signal.memoryComboRead xAddr xData xEn j
    let sx := Signal.map (fun v => BitVec.signExtend 16 v) xByte
    let base := Signal.mux (j === 0#6) (Signal.pure 0#16) acc
    let next := Signal.mux (code === 2#2) (base + sx)
      (Signal.mux (code === 0#2) (base - sx) base)
    let rowEnd := macNow &&& (j === 63#6)
    let yData := Signal.memoryComboRead i next rowEnd yAddr
    let idleStart := (~~~ run) &&& start
    runR <~ Signal.mux idleStart (Signal.pure true) (Signal.mux lastMac (Signal.pure false) run)
    cR <~ Signal.mux idleStart (Signal.pure 0#13) (Signal.mux run (c + 1#13) c)
    accR <~ Signal.mux macNow next acc
    cycR <~ Signal.mux idleStart (Signal.pure 0#32) (Signal.mux run ((cycR : Signal dom (BitVec 32)) + 1#32) (cycR : Signal dom (BitVec 32)))
    doneR <~ Signal.mux idleStart (Signal.pure false) (Signal.mux lastMac (Signal.pure true) (doneR : Signal dom Bool))
    return ({ busy := run, done := (doneR : Signal dom Bool), yData := yData,
              cycles := (cycR : Signal dom (BitVec 32)) } : CoreOut dom)

end Sparkle.IP.Tang20K.MatVec
