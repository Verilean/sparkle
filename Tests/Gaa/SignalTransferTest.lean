import Sparkle.Gaa.FifoSignal
import Sparkle.Gaa.GcdSignal
import Sparkle.Gaa.AxiomCheck

/-!
  Axiom allowlist for the theorems transferred to the generated Signals (FIFO, GCD).
-/

#gaa_assert_axioms Sparkle.Gaa.FifoSignal.isTrace Sparkle.Gaa.FifoSignal.out_val
  Sparkle.Gaa.FifoSignal.events_fired Sparkle.Gaa.FifoSignal.queue_step
  Sparkle.Gaa.FifoSignal.first_head Sparkle.Gaa.FifoSignal.conservation
  Sparkle.Gaa.FifoSignal.length_le Sparkle.Gaa.FifoSignal.events_fired0
  Sparkle.Gaa.FifoSignal.firedP0_eq

#gaa_assert_axioms Sparkle.Gaa.GcdSignal.isTrace Sparkle.Gaa.GcdSignal.gcd_kept
  Sparkle.Gaa.GcdSignal.gcd_correct Sparkle.Gaa.GcdSignal.gcd_latency
