/-
  Verilog generation of `IP.PQC.SpongeHW.spongeHW` on its own, for its synthesis cost (Issue
  sparkle-pqc-fit). Run: lake env lean Tests/PQC/SpongeHWVerilog.lean (writes /tmp/pqc_sponge_hw.sv)
-/
import IP.PQC.SpongeHW
import Sparkle.Compiler.Elab

open Sparkle.Core.Domain
open Sparkle.Core.Signal

set_option maxRecDepth 200000

def spongeRtl (start : Signal defaultDomain Bool) (ds : Signal defaultDomain (BitVec 8))
    (outLen : Signal defaultDomain (BitVec 16)) (inValid : Signal defaultDomain Bool)
    (inByte : Signal defaultDomain (BitVec 8)) (inLast : Signal defaultDomain Bool)
    (outReady : Signal defaultDomain Bool) : Sparkle.IP.PQC.SpongeHW.SpongeOut defaultDomain :=
  Sparkle.IP.PQC.SpongeHW.spongeHW start ds outLen inValid inByte inLast outReady

#writeVerilogDesign spongeRtl "/tmp/pqc_sponge_hw.sv"
