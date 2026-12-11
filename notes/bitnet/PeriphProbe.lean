import Sparkle
import IP.RV32.BitNetPeripheral
-- Synthesize the BitNet peripheral alone; write the C JIT wrapper twice for notes/bitnet/pp_main.c:
-- a_*: every wire kept (no observable list); b_*: observable list without the 80-bit wires (they become locals),
-- the way SoCVerilog.lean writes the SoC with SoCOutput.wireNames.
open Sparkle.Core.Domain Sparkle.Core.Signal Sparkle.IP.RV32.BitNetPeripheral

def periphProbe (x : Signal defaultDomain (BitVec 32)) : Signal defaultDomain (BitVec 32) :=
  bitNetPeripheral x

def periphObservable : Array String := #["_gen_gateAcc", "_gen_sum"]

#writeDesign periphProbe "/tmp/bitnet-pp/a.sv" "/tmp/bitnet-pp/a_cppsim.h"
#writeDesign periphProbe "/tmp/bitnet-pp/b.sv" "/tmp/bitnet-pp/b_cppsim.h" periphObservable
