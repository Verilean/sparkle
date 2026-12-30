/-
  Verilog generation of the framed verifier (`IP.PQC.VerifierFrame.verifierFrame`, VERIFY only),
  for the RTL simulation in scripts/pqc/rtl_sim/run_frame.sh.
  Run: lake env lean Tests/PQC/VerifierFrameVerilog.lean   (writes /tmp/pqc_verifier_frame.sv)
-/
import IP.PQC.VerifierFrame
import Sparkle.Compiler.Elab

open Sparkle.Core.Domain
open Sparkle.Core.Signal

set_option maxRecDepth 200000

def verifierFrameRtl (inValid : Signal defaultDomain Bool) (inData : Signal defaultDomain (BitVec 8))
    (outReady : Signal defaultDomain Bool) : Sparkle.IP.PQC.VerifierFrame.FrameOut defaultDomain :=
  Sparkle.IP.PQC.VerifierFrame.verifierFrame inValid inData outReady

#writeVerilogDesign verifierFrameRtl "/tmp/pqc_verifier_frame.sv"
