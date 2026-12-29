/-
  Verilog generation of `IP.PQC.KeygenHW.keygenHW` (size recorded in notes/pqc/keygen-report.md).
  Run: lake env lean Tests/PQC/KeygenHWVerilog.lean
-/
import IP.PQC.KeygenHW
import Sparkle.Compiler.Elab

open Sparkle.Core.Domain
open Sparkle.Core.Signal

set_option maxRecDepth 800000

def keygenTop (start : Signal defaultDomain Bool) (bIn : Signal defaultDomain (BitVec 4))
    (loadEn : Signal defaultDomain Bool) (loadData : Signal defaultDomain (BitVec 8))
    (rdLevel : Signal defaultDomain (BitVec 5)) (rdIdx : Signal defaultDomain (BitVec 10))
    (rdByte : Signal defaultDomain (BitVec 5)) :
    Sparkle.IP.PQC.KeygenHW.KeygenOut defaultDomain :=
  Sparkle.IP.PQC.KeygenHW.keygenHW start bIn loadEn loadData rdLevel rdIdx rdByte

#writeVerilogDesign keygenTop "/tmp/pqc_keygen_hw.sv"
