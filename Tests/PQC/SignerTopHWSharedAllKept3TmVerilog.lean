/-
  Verilog generation of `IP.PQC.SignerTopHWSharedAllKept3Tm.signerTopHW`. Two designs:
    signerTop      the unit with the test-reduction ports (bIn, bDig, hIn, nTIn, attemptCap)  -> /tmp/pqc_signer_sharedallk3tm_hw.sv
    signerProfile  the profile top: bIn = bDig = 10, hIn = 5, nTIn = 17, attemptCap = 2^32 tied  -> /tmp/pqc_signer_sharedallk3tm_profile.sv
  Run: lake env lean Tests/PQC/SignerTopHWSharedAllKept3TmVerilog.lean
-/
import IP.PQC.SignerTopHWSharedAllKept3Tm
import Sparkle.Compiler.Elab

open Sparkle.Core.Domain
open Sparkle.Core.Signal

set_option maxRecDepth 2000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1000

def signerTop (kgStart : Signal defaultDomain Bool) (signStart : Signal defaultDomain Bool)
    (clr : Signal defaultDomain Bool) (loadEn : Signal defaultDomain Bool)
    (loadData : Signal defaultDomain (BitVec 8)) (mLoadEn : Signal defaultDomain Bool)
    (bIn : Signal defaultDomain (BitVec 4)) (bDig : Signal defaultDomain (BitVec 5))
    (hIn : Signal defaultDomain (BitVec 5)) (nTIn : Signal defaultDomain (BitVec 5))
    (cap : Signal defaultDomain (BitVec 33)) (outReady : Signal defaultDomain Bool) :
    Sparkle.IP.PQC.SignerTopHWSharedAllKept3Tm.SignerOut defaultDomain :=
  Sparkle.IP.PQC.SignerTopHWSharedAllKept3Tm.signerTopHWSharedAllKept3Tm kgStart signStart clr loadEn loadData mLoadEn bIn bDig hIn nTIn cap outReady

def signerProfile (kgStart : Signal defaultDomain Bool) (signStart : Signal defaultDomain Bool)
    (clr : Signal defaultDomain Bool) (loadEn : Signal defaultDomain Bool)
    (loadData : Signal defaultDomain (BitVec 8)) (mLoadEn : Signal defaultDomain Bool)
    (outReady : Signal defaultDomain Bool) :
    Sparkle.IP.PQC.SignerTopHWSharedAllKept3Tm.SignerOut defaultDomain :=
  Sparkle.IP.PQC.SignerTopHWSharedAllKept3Tm.signerTopHWSharedAllKept3Tm kgStart signStart clr loadEn loadData mLoadEn
    (Signal.pure 10#4) (Signal.pure 10#5) (Signal.pure 5#5) (Signal.pure 17#5) (Signal.pure 4294967296#33) outReady

#writeVerilogDesign signerTop "/tmp/pqc_signer_sharedallk3tm_hw.sv"
#writeVerilogDesign signerProfile "/tmp/pqc_signer_sharedallk3tm_profile.sv"
