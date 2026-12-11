import Sparkle
import IP.RV32.BitNetPeripheral
-- Synthesize the BitNet peripheral alone and print its Verilog, to see whether the FFN survives compilation.
open Sparkle.Core.Domain Sparkle.Core.Signal Sparkle.IP.RV32.BitNetPeripheral

def periphProbe (x : Signal defaultDomain (BitVec 32)) : Signal defaultDomain (BitVec 32) :=
  bitNetPeripheral x

#synthesizeVerilog periphProbe

#eval (bitNetPeripheral (Signal.pure (dom := defaultDomain) 0x00010000#32)).atTime 0
