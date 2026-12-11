import Sparkle
import IP.RV32.BitNetPeripheral
-- Synthesize the BitNet peripheral alone; write Verilog + C JIT wrapper for notes/bitnet/pp_main.c.
open Sparkle.Core.Domain Sparkle.Core.Signal Sparkle.IP.RV32.BitNetPeripheral

def periphProbe (x : Signal defaultDomain (BitVec 32)) : Signal defaultDomain (BitVec 32) :=
  bitNetPeripheral x

#writeDesign periphProbe "/tmp/bitnet-pp/pp.sv" "/tmp/bitnet-pp/pp_cppsim.h" #["_gen_gateAcc", "_gen_accExt", "_gen_scaleExt", "_gen_prod", "_gen_xExt", "_gen_gateActivated", "_gen_prod_2", "_gen_accExt_2", "_gen_prod_3", "_gen_sum"]

#eval (bitNetPeripheral (Signal.pure (dom := defaultDomain) 0x00010000#32)).atTime 0
