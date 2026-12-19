import Tools.VedU1Deep
import Sparkle.Gaa.FifoCircuit
import Sparkle.Gaa.AxiomCheck

/-!
  The generated pipeline FIFO `fifoSig` (`gaa_circuitP`; 6 registers, two Bool input ports) through `#verify_elab_deep`: the
  trace theorem `fifoSig_deep_trace` is PROVEN with the Bool-input fan-out closers (`sparkle.deepFanOut`, opt in).
  Before them the theorem failed at the 1 600 000-heartbeat budget (`notes/gaa/fifo-hw-report.md` §1), and so did
  every larger budget tried (64 M: 55 min).

  `#ved_u1_deep fifoSig` is NOT run here: its proof elaborates (about 40 s) but the final kernel check of the
  output-side step reports `deep recursion detected`; see `notes/gaa/u1-fanout-report.md`.  The general T4P of the
  circuit is asserted below.
-/

namespace Tests.Gaa.GenVedFifoTrace

open Lean Elab Command Term Meta
open Sparkle.Core.Domain Sparkle.Core.Signal Sparkle.Core
open Sparkle.Gaa.Gen Sparkle.Gaa.FifoCircuit

set_option sparkle.deepFanOut true in
set_option sparkle.deepNoNative true in
#verify_elab_deep fifoSig

#gaa_assert_axioms fifoSig.eq_toSignal fifoSig.T4

end Tests.Gaa.GenVedFifoTrace
