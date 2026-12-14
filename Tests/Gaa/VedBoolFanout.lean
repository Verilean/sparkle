import Tools.VedU1Deep
import Sparkle.Core.CircuitMonad
import Sparkle.Core.CircuitDo

/-!
# VED U1 for a Bool input port used as the shared enable of three or more registers (issue sparkle-gaa-u1)

The four hand-written probes of `notes/gaa/fifo-u1-probes/` (`notes/gaa/fifo-hw-report.md` §1, stage 2).  Each has a
`Bool` input `en` and a 4-bit `d`, and 3 or 4 registers written under `en` (a `Signal.mux`, an `if`, or a mask select).
Before the fix in `Tools/VedU1Deep.lean` (`fanTac`) none closed (recursion depth / 8 M heartbeats); now
`#ved_u1_deep` gives `U1Stmt` for each.  4-bit widths keep them fast.
-/
open Lean Elab Command Term Meta
open Sparkle.Core.Domain Sparkle.Core.Signal Sparkle.Core
open Tools.VedU1Contract Tools.VedU1Entry Tools.VedU1Deep
attribute [local simp] Tools.VedU1Lemmas.ult_decide Tools.VedU1Lemmas.ule_decide

namespace Tests.Gaa.VedBoolFanout.HMux3
def sigHMux3 (en : Signal defaultDomain Bool) (d : Signal defaultDomain (BitVec 4)) : Signal defaultDomain (BitVec 4) :=
  circuit do
    let h0 ← Signal.reg (BitVec.ofNat 4 0)
    let h1 ← Signal.reg (BitVec.ofNat 4 0)
    let h2 ← Signal.reg (BitVec.ofNat 4 0)
    let r0 := (h0 : Signal defaultDomain (BitVec 4))
    let r1 := (h1 : Signal defaultDomain (BitVec 4))
    let r2 := (h2 : Signal defaultDomain (BitVec 4))
    h0 <~ (Signal.mux en (r0 + d) r0 : Signal defaultDomain (BitVec 4))
    h1 <~ (Signal.mux en (r1 + d) r1 : Signal defaultDomain (BitVec 4))
    h2 <~ (Signal.mux en (r2 + d) r2 : Signal defaultDomain (BitVec 4))
    return r0
set_option sparkle.deepNoNative true in
#verify_elab_deep sigHMux3
#ved_u1_deep sigHMux3
end Tests.Gaa.VedBoolFanout.HMux3

namespace Tests.Gaa.VedBoolFanout.HIf3
def sigHIf3 (en : Signal defaultDomain Bool) (d : Signal defaultDomain (BitVec 4)) : Signal defaultDomain (BitVec 4) :=
  circuit do
    let h0 ← Signal.reg (BitVec.ofNat 4 0)
    let h1 ← Signal.reg (BitVec.ofNat 4 0)
    let h2 ← Signal.reg (BitVec.ofNat 4 0)
    let r0 := (h0 : Signal defaultDomain (BitVec 4))
    let r1 := (h1 : Signal defaultDomain (BitVec 4))
    let r2 := (h2 : Signal defaultDomain (BitVec 4))
    if en then
      h0 <~ (r0 + d : Signal defaultDomain (BitVec 4))
      h1 <~ (r1 + d : Signal defaultDomain (BitVec 4))
      h2 <~ (r2 + d : Signal defaultDomain (BitVec 4))
    else
      h0 <~ r0
      h1 <~ r1
      h2 <~ r2
    return r0
set_option sparkle.deepNoNative true in
#verify_elab_deep sigHIf3
#ved_u1_deep sigHIf3
end Tests.Gaa.VedBoolFanout.HIf3

namespace Tests.Gaa.VedBoolFanout.HMux4
def sigHMux4 (en : Signal defaultDomain Bool) (d : Signal defaultDomain (BitVec 4)) : Signal defaultDomain (BitVec 4) :=
  circuit do
    let h0 ← Signal.reg (BitVec.ofNat 4 0)
    let h1 ← Signal.reg (BitVec.ofNat 4 0)
    let h2 ← Signal.reg (BitVec.ofNat 4 0)
    let h3 ← Signal.reg (BitVec.ofNat 4 0)
    let r0 := (h0 : Signal defaultDomain (BitVec 4))
    let r1 := (h1 : Signal defaultDomain (BitVec 4))
    let r2 := (h2 : Signal defaultDomain (BitVec 4))
    let r3 := (h3 : Signal defaultDomain (BitVec 4))
    h0 <~ (Signal.mux en (r0 + d) r0 : Signal defaultDomain (BitVec 4))
    h1 <~ (Signal.mux en (r1 + d) r1 : Signal defaultDomain (BitVec 4))
    h2 <~ (Signal.mux en (r2 + d) r2 : Signal defaultDomain (BitVec 4))
    h3 <~ (Signal.mux en (r3 + d) r3 : Signal defaultDomain (BitVec 4))
    return r0
set_option sparkle.deepNoNative true in
#verify_elab_deep sigHMux4
#ved_u1_deep sigHMux4
end Tests.Gaa.VedBoolFanout.HMux4

namespace Tests.Gaa.VedBoolFanout.HMask4
def sigHMask4 (en : Signal defaultDomain Bool) (d : Signal defaultDomain (BitVec 4)) : Signal defaultDomain (BitVec 4) :=
  circuit do
    let h0 ← Signal.reg (BitVec.ofNat 4 0)
    let h1 ← Signal.reg (BitVec.ofNat 4 0)
    let h2 ← Signal.reg (BitVec.ofNat 4 0)
    let h3 ← Signal.reg (BitVec.ofNat 4 0)
    let r0 := (h0 : Signal defaultDomain (BitVec 4))
    let r1 := (h1 : Signal defaultDomain (BitVec 4))
    let r2 := (h2 : Signal defaultDomain (BitVec 4))
    let r3 := (h3 : Signal defaultDomain (BitVec 4))
    let m := (Signal.mux en (Signal.pure (BitVec.ofNat 4 15)) (Signal.pure (BitVec.ofNat 4 0)) : Signal defaultDomain (BitVec 4))
    h0 <~ (((m &&& (r0 + d)) ||| ((~~~m) &&& r0)) : Signal defaultDomain (BitVec 4))
    h1 <~ (((m &&& (r1 + d)) ||| ((~~~m) &&& r1)) : Signal defaultDomain (BitVec 4))
    h2 <~ (((m &&& (r2 + d)) ||| ((~~~m) &&& r2)) : Signal defaultDomain (BitVec 4))
    h3 <~ (((m &&& (r3 + d)) ||| ((~~~m) &&& r3)) : Signal defaultDomain (BitVec 4))
    return r0
set_option sparkle.deepNoNative true in
#verify_elab_deep sigHMask4
#ved_u1_deep sigHMask4
end Tests.Gaa.VedBoolFanout.HMask4
