/-
  leanSPHINCS verifier on a serial line: UART RX → framed verifier (contract §5.1) → UART TX, the
  Sparkle part of the Tang Nano 20K board top (the board wrapper fpga/tangNano20k/pqc_top.v adds the
  clock, reset and pins). Same TX hand-over as the matvec unit: `txReady` is registered here, so after
  a byte is handed to the TX the next cycle must not hand over another (`justSent`).
  Bytes that arrive while the frame layer is not ready (Compute/Respond/Clear) are dropped; the host
  sends one request and waits for its response, as the contract says.
-/
import IP.PQC.VerifierFrame
import IP.Net.UART

namespace Sparkle.IP.PQC.BoardTop

open Sparkle.Core.Domain
open Sparkle.Core.Signal

@[hardware_module] def pqcUartRx {dom : DomainConfig}
    (rxLine : Signal dom Bool) (bitDiv : Signal dom (BitVec 16)) : Sparkle.IP.Net.UART.RxOut dom :=
  Sparkle.IP.Net.UART.uartRxHWChk rxLine bitDiv

@[hardware_module] def pqcUartTx {dom : DomainConfig}
    (txByte : Signal dom (BitVec 8)) (txValid : Signal dom Bool)
    (bitDiv : Signal dom (BitVec 16)) : Sparkle.IP.Net.UART.TxOut dom :=
  Sparkle.IP.Net.UART.uartTxHW txByte txValid bitDiv

-- The frame layer is called directly, not through a `@[hardware_module]` wrapper: wrapping it
-- made the generated module contain the verifier datapath twice (two 8 KiB memories, two
-- permutations; Issue sparkle-hwmodule-dup). Called directly it is elaborated once.

structure SerialOut (dom : DomainConfig) where
  txLine : Signal dom Bool
  busy   : Signal dom Bool
  phase  : Signal dom (BitVec 3)

instance {dom : DomainConfig} : Sparkle.Core.HasDomain (SerialOut dom) dom := ⟨⟩

def pqcSerial {dom : DomainConfig} (rxLine : Signal dom Bool) (bitDiv : Signal dom (BitVec 16)) :
    SerialOut dom :=
  circuit do
    let txReadyR ← Signal.reg true
    let justSentR ← Signal.reg false
    let rx := pqcUartRx rxLine bitDiv
    let outReady := ((txReadyR : Signal dom Bool) &&& (~~~ (justSentR : Signal dom Bool)) : Signal dom Bool)
    let fr := Sparkle.IP.PQC.VerifierFrame.verifierFrame rx.rxValid rx.rxByte outReady
    let txValid := (fr.outValid &&& outReady : Signal dom Bool)
    let tx := pqcUartTx fr.outData txValid bitDiv
    txReadyR <~ tx.txReady
    justSentR <~ txValid
    return ({ txLine := tx.txLine, busy := fr.busy, phase := fr.phase } : SerialOut dom)

end Sparkle.IP.PQC.BoardTop
