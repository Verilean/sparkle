/-
  Verilog of the Sparkle parts of the BitNet board top (notes/bitnet-tang20k/board-top.md).

  `genTop` (layer sequencer + weight binding + SDRAM controller) for the small synthetic configuration and for the real
  configuration, and the bit-level UART receiver (with the start-bit mid-point re-check) and transmitter.  The wrapper
  `fpga/tangNano20k/bitnet_top.v` wires them together with the host link `bitnet_link.v`, reset and PLL.
  Run:  lake env lean Tests/BitNet/BoardVerilog.lean   (writes fpga/tangNano20k/build/bitnet_*.v, which is not tracked)
-/
import IP.BitNet.Seq.GenTop
import IP.Net.UART
import Sparkle.Compiler.Elab

open Sparkle.Core.Domain
open Sparkle.Core.Signal
open Sparkle.IP.BitNet.Seq
open Sparkle.IP.BitNet.SDRAM

set_option maxRecDepth 200000

def bitnetGenSmall (startTok : Signal defaultDomain Bool) (tokIn : Signal defaultDomain (BitVec 16)) (selfFeed : Signal defaultDomain Bool)
    (seqReset : Signal defaultDomain Bool) (dbgFault : Signal defaultDomain (BitVec 3)) (dqIn : Signal defaultDomain (BitVec 32))
    (ldSel ldReqV ldWrite : Signal defaultDomain Bool) (ldAddr : Signal defaultDomain (BitVec 21)) (ldLen : Signal defaultDomain (BitVec 22))
    (ldWValid : Signal defaultDomain Bool) (ldWData : Signal defaultDomain (BitVec 32)) (ldSReady : Signal defaultDomain Bool) :=
  genTopL smallPlacedCfg defaultParams startTok tokIn selfFeed seqReset dbgFault dqIn ldSel ldReqV ldWrite ldAddr ldLen ldWValid ldWData ldSReady

/-- The real configuration with 16 internal KV positions (the build the simulation evidence of `generate.md` used). -/
def bitnetGenReal (startTok : Signal defaultDomain Bool) (tokIn : Signal defaultDomain (BitVec 16)) (selfFeed : Signal defaultDomain Bool)
    (seqReset : Signal defaultDomain Bool) (dbgFault : Signal defaultDomain (BitVec 3)) (dqIn : Signal defaultDomain (BitVec 32))
    (ldSel ldReqV ldWrite : Signal defaultDomain Bool) (ldAddr : Signal defaultDomain (BitVec 21)) (ldLen : Signal defaultDomain (BitVec 22))
    (ldWValid : Signal defaultDomain Bool) (ldWData : Signal defaultDomain (BitVec 32)) (ldSReady : Signal defaultDomain Bool) :=
  genTopL (realCfg 16) defaultParams startTok tokIn selfFeed seqReset dbgFault dqIn ldSel ldReqV ldWrite ldAddr ldLen ldWValid ldWData ldSReady


/-- The real configuration with the KV cache in the SDRAM (`realKvCfg`, 256 positions, write FIFO in the controller): the design the board runs. -/
def bitnetGenRealKv (startTok : Signal defaultDomain Bool) (tokIn : Signal defaultDomain (BitVec 16)) (selfFeed : Signal defaultDomain Bool)
    (seqReset : Signal defaultDomain Bool) (dbgFault : Signal defaultDomain (BitVec 3)) (dqIn : Signal defaultDomain (BitVec 32))
    (ldSel ldReqV ldWrite : Signal defaultDomain Bool) (ldAddr : Signal defaultDomain (BitVec 21)) (ldLen : Signal defaultDomain (BitVec 22))
    (ldWValid : Signal defaultDomain Bool) (ldWData : Signal defaultDomain (BitVec 32)) (ldSReady : Signal defaultDomain Bool) :=
  genTopL realKvCfg boardParams startTok tokIn selfFeed seqReset dbgFault dqIn ldSel ldReqV ldWrite ldAddr ldLen ldWValid ldWData ldSReady

/-- The memory path as module ports: the binding's and the controller's bundles by name (`bind_*`, `sdram_*`). -/
structure MemPathPins (dom : DomainConfig) where
  bind : WeightBindPins dom
  sdram : SdramPins dom

instance {dom : DomainConfig} : Sparkle.Core.HasDomain (MemPathPins dom) dom := ⟨⟩

-- loop state of `bitnetMemPath`: the two unit bundles, by unit name
declare_param_state MemPathUnits
  | sdram : SdramOut
  | bind : WeightBindOut

/-- Weight binding + SDRAM controller + stream reader of `genTop` WITHOUT the sequencer: the sequencer's request/stream port is an input
    (for a place-and-route estimate of the memory path alone, `fpga/tangNano20k/bitnet_mem_top.v`).  Output: `MemPathPins`. -/
def bitnetMemPath (sqValid : Signal defaultDomain Bool) (sqBase sqLen sqHdr : Signal defaultDomain (BitVec 24)) (sqHasHdr sqWReady : Signal defaultDomain Bool)
    (dqIn : Signal defaultDomain (BitVec 32)) : MemPathPins defaultDomain :=
  let lp := Signal.loop (dom := defaultDomain) (α := MemPathUnits) fun self =>
    let sdO := MemPathUnits.sdram self
    let bnO := MemPathUnits.bind self
    let bnN := weightBind
      (WeightReq.mk (valid := sqValid) (base := sqBase) (len := sqLen) (hdr := sqHdr) (hasHdr := sqHasHdr) (wReady := sqWReady))
      (BindSdramIn.mk (reqReady := SdramOut.reqReady sdO) (sValid := SdramOut.sValid sdO) (sData := SdramOut.sData sdO))
    let sdN := sdramTop defaultParams (kk 3 cACT)
      (SdramReq.mk (valid := WeightBindOut.reqValid bnO) (write := Signal.pure false) (addr := WeightBindOut.addr bnO) (len := WeightBindOut.len bnO))
      (SdramWriteData.mk (valid := Signal.pure false) (data := Signal.pure 0#32)) (WeightBindOut.sReady bnO) dqIn (kk 1 0)
    MemPathUnits.mk (sdram := sdN) (bind := bnN)
  { bind := weightBindPins (MemPathUnits.bind lp), sdram := sdramPins (MemPathUnits.sdram lp) }

def bitnetUartRx (rxLine : Signal defaultDomain Bool) (bitDiv : Signal defaultDomain (BitVec 16)) :
    Sparkle.IP.Net.UART.RxOut defaultDomain :=
  Sparkle.IP.Net.UART.uartRxHWChk rxLine bitDiv

def bitnetUartTx (txByte : Signal defaultDomain (BitVec 8)) (txValid : Signal defaultDomain Bool)
    (bitDiv : Signal defaultDomain (BitVec 16)) : Sparkle.IP.Net.UART.TxOut defaultDomain :=
  Sparkle.IP.Net.UART.uartTxHW txByte txValid bitDiv

/-- The small synthetic configuration with the KV cache in the SDRAM (`smallKvCfg`, 48 positions, write FIFO): the board's structure at a size the whole-top RTL test can run. -/
def bitnetGenSmallKv (startTok : Signal defaultDomain Bool) (tokIn : Signal defaultDomain (BitVec 16)) (selfFeed : Signal defaultDomain Bool)
    (seqReset : Signal defaultDomain Bool) (dbgFault : Signal defaultDomain (BitVec 3)) (dqIn : Signal defaultDomain (BitVec 32))
    (ldSel ldReqV ldWrite : Signal defaultDomain Bool) (ldAddr : Signal defaultDomain (BitVec 21)) (ldLen : Signal defaultDomain (BitVec 22))
    (ldWValid : Signal defaultDomain Bool) (ldWData : Signal defaultDomain (BitVec 32)) (ldSReady : Signal defaultDomain Bool) :=
  genTopL smallKvCfg boardParams startTok tokIn selfFeed seqReset dbgFault dqIn ldSel ldReqV ldWrite ldAddr ldLen ldWValid ldWData ldSReady

#writeVerilogDesign bitnetGenSmall "fpga/tangNano20k/build/bitnet_gen_small.v"
#writeVerilogDesign bitnetGenSmallKv "fpga/tangNano20k/build/bitnet_gen_smallkv.v"
#writeVerilogDesign bitnetGenReal "fpga/tangNano20k/build/bitnet_gen_real.v"
#writeVerilogDesign bitnetGenRealKv "fpga/tangNano20k/build/bitnet_gen_realkv.v"
#writeVerilogDesign bitnetUartRx "fpga/tangNano20k/build/bitnet_uart_rx.v"
#writeVerilogDesign bitnetUartTx "fpga/tangNano20k/build/bitnet_uart_tx.v"
#writeVerilogDesign bitnetMemPath "fpga/tangNano20k/build/bitnet_mem_path.v"
