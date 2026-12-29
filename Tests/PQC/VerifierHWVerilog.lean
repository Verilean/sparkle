/-
  Verilog generation of `IP.PQC.VerifierHW.verifierHW` (timing / peak memory / size are recorded
  in notes/pqc/verifier-report.md). Run: lake env lean Tests/PQC/VerifierHWVerilog.lean
-/
import IP.PQC.VerifierHW
import Sparkle.Compiler.Elab

open Sparkle.Core.Domain
open Sparkle.Core.Signal

set_option maxRecDepth 200000

def verifierTop (start : Signal defaultDomain Bool) (loadEn : Signal defaultDomain Bool)
    (loadAddr : Signal defaultDomain (BitVec 13)) (loadData : Signal defaultDomain (BitVec 8)) :
    Sparkle.IP.PQC.VerifierHW.VerifierOut defaultDomain :=
  Sparkle.IP.PQC.VerifierHW.verifierHW start loadEn loadAddr loadData

#writeVerilogDesign verifierTop "/tmp/pqc_verifier_hw.sv"
