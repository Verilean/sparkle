-- Tang Nano 20K ternary matvec unit → hierarchical Verilog for the 20k.
--   lake env lean fpga/tangNano20k/GenMatVecSynth.lean   (from the repository root)
import Sparkle
import IP.Tang20K.MatVecTop
open Sparkle.Core.Domain Sparkle.Core.Signal
open Sparkle.IP.Tang20K.MatVec
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000
def matVecBoardTop (rxLine : Signal defaultDomain Bool) (bitDiv : Signal defaultDomain (BitVec 16))
    (idleLimit : Signal defaultDomain (BitVec 16)) : TopOut defaultDomain :=
  matVecSerial rxLine bitDiv idleLimit
#writeVerilogDesign matVecBoardTop "fpga/tangNano20k/build/matvec.v"
