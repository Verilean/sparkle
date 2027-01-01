/-
  Verilog of the Sparkle parts of the Tang Nano 20K PQC board top, for fpga/tangNano20k/pqc_build.sh.
  Three separate tops, wired together in fpga/tangNano20k/pqc_top.v: composing them in one
  `circuit do` (reading several fields of the frame layer's result) made the generated module
  contain the verifier datapath twice (Issue sparkle-hwmodule-dup).
  Run: lake env lean Tests/PQC/PqcBoardVerilog.lean   (writes fpga/tangNano20k/build/pqc_*.v)
-/
import IP.PQC.BoardTop
import Sparkle.Compiler.Elab

open Sparkle.Core.Domain
open Sparkle.Core.Signal

set_option maxRecDepth 200000

def pqcFrameTop (inValid : Signal defaultDomain Bool) (inData : Signal defaultDomain (BitVec 8))
    (outReady : Signal defaultDomain Bool) : Sparkle.IP.PQC.VerifierFrame.FrameOut defaultDomain :=
  Sparkle.IP.PQC.VerifierFrame.verifierFrame inValid inData outReady

def pqcUartRxTop (rxLine : Signal defaultDomain Bool) (bitDiv : Signal defaultDomain (BitVec 16)) :
    Sparkle.IP.Net.UART.RxOut defaultDomain :=
  Sparkle.IP.Net.UART.uartRxHWChk rxLine bitDiv

def pqcUartTxTop (txByte : Signal defaultDomain (BitVec 8)) (txValid : Signal defaultDomain Bool)
    (bitDiv : Signal defaultDomain (BitVec 16)) : Sparkle.IP.Net.UART.TxOut defaultDomain :=
  Sparkle.IP.Net.UART.uartTxHW txByte txValid bitDiv

#writeVerilogDesign pqcFrameTop "fpga/tangNano20k/build/pqc_frame.v"
#writeVerilogDesign pqcUartRxTop "fpga/tangNano20k/build/pqc_uart_rx.v"
#writeVerilogDesign pqcUartTxTop "fpga/tangNano20k/build/pqc_uart_tx.v"
