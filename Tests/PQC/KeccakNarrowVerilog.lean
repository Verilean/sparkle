/-
  Verilog generation of the narrow Keccak-f candidate `Keccak256Narrow.keccakF1600Narrow16`
  (notes/pqc/keccak-narrow.md): the RTL simulation (scripts/pqc/rtl_sim/keccak_narrow.sh) and the synthesis
  cost measurement (notes/pqc/fit-report.md). Run: lake env lean Tests/PQC/KeccakNarrowVerilog.lean
  (writes /tmp/pqc_keccak_narrow.sv)
-/
import IP.Crypto.Keccak256Narrow
import Sparkle.Compiler.Elab

open Sparkle.Core.Domain
open Sparkle.Core.Signal

set_option maxRecDepth 200000

def keccakNarrowTop (start : Signal defaultDomain Bool)
    (i0 i1 i2 i3 i4 i5 i6 i7 i8 i9 i10 i11 i12 i13 i14 i15 i16 i17 i18 i19 i20 i21 i22 i23 i24 :
      Signal defaultDomain (BitVec 64)) : Sparkle.IP.Crypto.Keccak256HW.KeccakFOut defaultDomain :=
  Sparkle.IP.Crypto.Keccak256Narrow.keccakF1600Narrow16 start i0 i1 i2 i3 i4 i5 i6 i7 i8 i9 i10 i11 i12
    i13 i14 i15 i16 i17 i18 i19 i20 i21 i22 i23 i24

#writeVerilogDesign keccakNarrowTop "/tmp/pqc_keccak_narrow.sv"
