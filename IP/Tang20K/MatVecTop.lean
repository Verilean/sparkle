/-
  Tang Nano 20K ternary matrix–vector unit: the serial top
  `uartRxMod → matVecProto (with the core) → uartTxMod`.

  `bitDiv` is cycles per bit − 1 (116 for 115200 baud at 13.5 MHz) and
  `idleLimit` the 2 ms idle time in cycles (27,000 at 13.5 MHz); the board
  wrapper (fpga/tangNano20k/matvec_top.v) ties them to constants, the tests
  use small values.  `txReady` is registered here; `matVecProto` waits one
  cycle after each byte it hands over, so the lag is harmless.
-/
import IP.Tang20K.MatVecProto

namespace Sparkle.IP.Tang20K.MatVec

open Sparkle.Core.Domain
open Sparkle.Core.Signal

structure TopOut (dom : DomainConfig) where
  txLine : Signal dom Bool
  state : Signal dom (BitVec 4)
  weightsValid : Signal dom Bool
  resultValid : Signal dom Bool

instance {dom : DomainConfig} : Sparkle.Core.HasDomain (TopOut dom) dom := ⟨⟩

def matVecSerial {dom : DomainConfig} (rxLine : Signal dom Bool) (bitDiv : Signal dom (BitVec 16))
    (idleLimit : Signal dom (BitVec 16)) : TopOut dom :=
  circuit do
    let txReadyR ← Signal.reg true
    let rx := uartRxMod rxLine bitDiv
    let pr := matVecProto rx.rxByte rx.rxValid (txReadyR : Signal dom Bool) idleLimit
    let tx := uartTxMod pr.txByte pr.txValid bitDiv
    txReadyR <~ tx.txReady
    return ({ txLine := tx.txLine, state := pr.state, weightsValid := pr.weightsValid,
              resultValid := pr.resultValid } : TopOut dom)

end Sparkle.IP.Tang20K.MatVec
