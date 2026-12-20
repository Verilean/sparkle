/-
  Verilog generation of `IP.PQC.KeygenHWNarrow.keygenHWNarrow` (size recorded in notes/pqc/keygen-report.md).
  Run: lake env lean Tests/PQC/KeygenHWNarrowVerilog.lean
-/
import IP.PQC.KeygenHWNarrow
import Sparkle.Compiler.Elab

open Sparkle.Core.Domain
open Sparkle.Core.Signal

set_option maxRecDepth 800000

def keygenNarrowTop (start : Signal defaultDomain Bool) (bIn : Signal defaultDomain (BitVec 4))
    (loadEn : Signal defaultDomain Bool) (loadData : Signal defaultDomain (BitVec 8))
    (rdLevel : Signal defaultDomain (BitVec 5)) (rdIdx : Signal defaultDomain (BitVec 10))
    (rdByte : Signal defaultDomain (BitVec 5)) :
    Sparkle.IP.PQC.KeygenHWNarrow.KeygenOut defaultDomain :=
  Sparkle.IP.PQC.KeygenHWNarrow.keygenHWNarrow start bIn loadEn loadData rdLevel rdIdx rdByte

#writeVerilogDesign keygenNarrowTop "/tmp/pqc_keygen_hw_narrow.sv"
