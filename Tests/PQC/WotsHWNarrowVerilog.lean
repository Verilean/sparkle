/-
  Verilog generation of `IP.PQC.WotsHWNarrow.wotsHWNarrow` (size recorded in notes/pqc/keygen-report.md).
  Run: lake env lean Tests/PQC/WotsHWNarrowVerilog.lean
-/
import IP.PQC.WotsHWNarrow
import Sparkle.Compiler.Elab

open Sparkle.Core.Domain
open Sparkle.Core.Signal

set_option maxRecDepth 200000

def wotsNarrowTop (start : Signal defaultDomain Bool) (loadEn : Signal defaultDomain Bool)
    (loadData : Signal defaultDomain (BitVec 8)) (layer : Signal defaultDomain (BitVec 8))
    (tree : Signal defaultDomain (BitVec 64)) (leaf : Signal defaultDomain (BitVec 32)) :
    Sparkle.IP.PQC.WotsHWNarrow.WotsOut defaultDomain :=
  Sparkle.IP.PQC.WotsHWNarrow.wotsHWNarrow start loadEn loadData layer tree leaf

#writeVerilogDesign wotsNarrowTop "/tmp/pqc_wots_hw_narrow.sv"
