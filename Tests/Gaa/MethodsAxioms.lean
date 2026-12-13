/-
  GAA unit E: `#gaa_assert_axioms` on every main theorem and every generated theorem of the
  flattened-methods work.  The command fails the build if any theorem depends on an axiom outside
  `propext`, `Classical.choice`, `Quot.sound` (so also on `sorryAx`).
-/
import Sparkle.Gaa.MethodsFifoLemmas
import Sparkle.Gaa.MethodsPipeGen
import Sparkle.Gaa.AxiomCheck

namespace Tests.Gaa.MethodsAxioms
open Sparkle.Gaa Sparkle.Gaa.Methods

-- substitution, the expansion of a term, the direct semantics of a call
#gaa_assert_axioms EP.inst_denote EC.val_denote EC.gds_cg ACall.gds_ok ACall.wv_wl RuleC.wv_wl
  RuleC.gds_iff RuleC.wl_length_le RuleC.flatten_eq_ok RuleC.flatten_ok_iff

-- FL1 (i)-(iv), per step, and their parts
#gaa_assert_axioms RuleC.toP_rd RuleC.toP_wr RuleC.toP_check RuleC.toP_guardV RuleC.toP_fires
  RuleC.toP_upd FL1

-- the visit-level corollary, FL2, the returned value
#gaa_assert_axioms flattenAll_ok runLog_flatten firedFrom_flatten flatten_visit flatten_runLog
  FL2_abort FL2_abort_call FL2_abort_guard FL2_commit flattenOut_denote

-- method calls in any calling context
#gaa_assert_axioms call_guard call_view_agree commit_upd_none commit_upd_single call_write_value
  call_guard_iview call_write_iview call_unwritten_iview

-- the FIFO template: the single-instance flattening is `fifoSched`; local method lemmas
#gaa_assert_axioms FifoT.deq_flatten FifoT.enq_flatten FifoT.sched_flatten FifoT.queueG_step
  FifoT.queue_nextG FifoT.inv_nextG FifoT.enq_local FifoT.deq_local FifoT.first_local
  FifoT.enq_guard_iff FifoT.deq_guard_iff FifoT.first_guard_iff FifoT.first_body FifoT.full_body
  FifoT.enq_in_context FifoT.deq_in_context FifoT.first_in_context

-- the pipeline: flattening, cycle, events, readiness, conservation, bounds
#gaa_assert_axioms Pipe.flatten_sched Pipe.flatten_out Pipe.cycleP_sched Pipe.firedP_sched
  Pipe.events_fired Pipe.stage1_ready Pipe.input_ready Pipe.inv_cycle Pipe.conservation Pipe.bounds
  Pipe.rS_check_L1 Pipe.rI_check_L2 Pipe.q1_cycle Pipe.q2_cycle Pipe.out_spec

-- the generated circuits and the theorems on them
#gaa_assert_axioms Pipe.pipeSig.eq_toSignal Pipe.pipeSig.T4 Pipe.pipeSig0.eq_toSignal
  Pipe.pipeSig0.T4 Pipe.circuit_events Pipe.circuit_stage1 Pipe.circuit_conservation
  Pipe.circuit_bounds Pipe.pipeSig_events Pipe.pipeSig_stage1 Pipe.pipeSig_conservation
  Pipe.pipeSig_bounds

end Tests.Gaa.MethodsAxioms
