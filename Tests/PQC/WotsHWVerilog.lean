/-
  Verilog generation of `IP.PQC.WotsHW.wotsHW` (size recorded in notes/pqc/keygen-report.md).
  Run: lake env lean Tests/PQC/WotsHWVerilog.lean
-/
import IP.PQC.WotsHW
import Sparkle.Compiler.Elab

open Sparkle.Core.Domain
open Sparkle.Core.Signal

set_option maxRecDepth 200000

def wotsTop (start : Signal defaultDomain Bool) (loadEn : Signal defaultDomain Bool)
    (loadData : Signal defaultDomain (BitVec 8)) (layer : Signal defaultDomain (BitVec 8))
    (tree : Signal defaultDomain (BitVec 64)) (leaf : Signal defaultDomain (BitVec 32)) :
    Sparkle.IP.PQC.WotsHW.WotsOut defaultDomain :=
  Sparkle.IP.PQC.WotsHW.wotsHW start loadEn loadData layer tree leaf

#writeVerilogDesign wotsTop "/tmp/pqc_wots_hw.sv"
