/-
  Verilog generation of `IP.PQC.SpongeHWNarrow.spongeHWNarrow` on its own, for its synthesis cost (Issue
  sparkle-pqc-fit). Run: lake env lean Tests/PQC/SpongeHWVerilog.lean (writes /tmp/pqc_sponge_hw_narrow.sv)
-/
import IP.PQC.SpongeHWNarrow
import Sparkle.Compiler.Elab

open Sparkle.Core.Domain
open Sparkle.Core.Signal

set_option maxRecDepth 200000

def spongeNarrowRtl (start : Signal defaultDomain Bool) (ds : Signal defaultDomain (BitVec 8))
    (outLen : Signal defaultDomain (BitVec 16)) (inValid : Signal defaultDomain Bool)
    (inByte : Signal defaultDomain (BitVec 8)) (inLast : Signal defaultDomain Bool)
    (outReady : Signal defaultDomain Bool) : Sparkle.IP.PQC.SpongeHWNarrow.SpongeOut defaultDomain :=
  Sparkle.IP.PQC.SpongeHWNarrow.spongeHWNarrow start ds outLen inValid inByte inLast outReady

#writeVerilogDesign spongeNarrowRtl "/tmp/pqc_sponge_hw_narrow.sv"
