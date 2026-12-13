import Sparkle.Gaa.RulesDoExamples
import Sparkle.Gaa.AxiomCheck

/-!
  GAA unit B, round 2: the statements of the generated theorems did not change when `eq_toSignal`
  became a kernel-checked `Eq.refl` (`emitCircuitDecls`).  Each `example : T := thm` states the
  type `gaa_circuit`/`gaa_circuitP` gave the theorem before the change, written out by hand:

  * `f.eq_toSignal : ∀ (x : Signal _ _) …, f x … = Sys.toSignal sys (InsT.get _ (x, …, ()))`
  * `f.T4 : ∀ (x : Signal _ _) …, Sys.T4 sys (InsT.get _ (x, …, ())) (f x …)`

  (`SysP.toSignal`, `SysP.T4` for the ported systems), a `Bool` input of the system being a
  `Signal defaultDomain Bool`, the others `Signal defaultDomain (BitVec n)`.  The names are checked by
  the same `example`s (an absent name is an error) and printed by `#check`.
-/

namespace Tests.Gaa.GenStatements

open Sparkle.Core.Domain Sparkle.Core.Signal Sparkle.Gaa Sparkle.Gaa.Gen
open Sparkle.Gaa.GenExamples Sparkle.Gaa.GenPExamples

abbrev B := Signal defaultDomain Bool
abbrev V (n : Nat) := Signal defaultDomain (BitVec n)

/-! ### `gaa_circuit` (Sys) -/

example : ∀ (inc dec : B), counterSig inc dec = Sys.toSignal counterSys (InsT.get _ (inc, (dec, ()))) :=
  @counterSig.eq_toSignal
example : ∀ (inc dec : B), Sys.T4 counterSys (InsT.get _ (inc, (dec, ()))) (counterSig inc dec) :=
  @counterSig.T4

example : ∀ (load : B) (ia ib : V 8),
    gcdSig load ia ib = Sys.toSignal gcdSys (InsT.get _ (load, (ia, (ib, ())))) :=
  @gcdSig.eq_toSignal
example : ∀ (load : B) (ia ib : V 8),
    Sys.T4 gcdSys (InsT.get _ (load, (ia, (ib, ())))) (gcdSig load ia ib) :=
  @gcdSig.T4

example : ∀ (ea eb ec : B) (d : V 8),
    pairSig ea eb ec d = Sys.toSignal pairSys (InsT.get _ (ea, (eb, (ec, (d, ()))))) :=
  @pairSig.eq_toSignal
example : ∀ (ea eb ec : B) (d : V 8),
    Sys.T4 pairSys (InsT.get _ (ea, (eb, (ec, (d, ())))))  (pairSig ea eb ec d) :=
  @pairSig.T4

example : ∀ (ea eb : B), mfSig ea eb = Sys.toSignal mfSys (InsT.get _ (ea, (eb, ()))) :=
  @mfSig.eq_toSignal
example : ∀ (ea eb : B), Sys.T4 mfSys (InsT.get _ (ea, (eb, ()))) (mfSig ea eb) :=
  @mfSig.T4

/-! ### `gaa_circuitP` (SysP) -/

example : ∀ (k : V 4), fwdSig k = SysP.toSignal fwdSys (InsT.get _ (k, ())) :=
  @fwdSig.eq_toSignal
example : ∀ (k : V 4), SysP.T4 fwdSys (InsT.get _ (k, ())) (fwdSig k) :=
  @fwdSig.T4

example : ∀ (ea eb : B), owSig ea eb = SysP.toSignal owSys (InsT.get _ (ea, (eb, ()))) :=
  @owSig.eq_toSignal
example : ∀ (ea eb : B), SysP.T4 owSys (InsT.get _ (ea, (eb, ()))) (owSig ea eb) :=
  @owSig.T4

/-! ### `rules do` (through the same shared code) -/

open Sparkle.Gaa.RulesDoExamples in
example : ∀ (inc dec : B), counter inc dec = Sys.toSignal counter.sys (InsT.get _ (inc, (dec, ()))) :=
  @counter.eq_toSignal
open Sparkle.Gaa.RulesDoExamples in
example : ∀ (inc dec : B), Sys.T4 counter.sys (InsT.get _ (inc, (dec, ()))) (counter inc dec) :=
  @counter.T4
open Sparkle.Gaa.RulesDoExamples in
example : ∀ (load : B) (ia ib : V 8),
    gcdR load ia ib = Sys.toSignal gcdR.sys (InsT.get _ (load, (ia, (ib, ())))) :=
  @gcdR.eq_toSignal
open Sparkle.Gaa.RulesDoExamples in
example : ∀ (load : B) (ia ib : V 8),
    Sys.T4 gcdR.sys (InsT.get _ (load, (ia, (ib, ())))) (gcdR load ia ib) :=
  @gcdR.T4
open Sparkle.Gaa.RulesDoExamples in
example : ∀ (ea eb : B), mf ea eb = Sys.toSignal mf.sys (InsT.get _ (ea, (eb, ()))) :=
  @mf.eq_toSignal
open Sparkle.Gaa.RulesDoExamples in
example : ∀ (ea eb : B), Sys.T4 mf.sys (InsT.get _ (ea, (eb, ()))) (mf ea eb) :=
  @mf.T4
open Sparkle.Gaa.RulesDoExamples in
example : ∀ (k : V 4), fwd k = SysP.toSignal fwd.sys (InsT.get _ (k, ())) :=
  @fwd.eq_toSignal
open Sparkle.Gaa.RulesDoExamples in
example : ∀ (k : V 4), SysP.T4 fwd.sys (InsT.get _ (k, ())) (fwd k) :=
  @fwd.T4
open Sparkle.Gaa.RulesDoExamples in
example : ∀ (ea eb : B), ow ea eb = SysP.toSignal ow.sys (InsT.get _ (ea, (eb, ()))) :=
  @ow.eq_toSignal
open Sparkle.Gaa.RulesDoExamples in
example : ∀ (ea eb : B), SysP.T4 ow.sys (InsT.get _ (ea, (eb, ()))) (ow ea eb) :=
  @ow.T4

#check @counterSig.eq_toSignal
#check @counterSig.T4
#check @gcdSig.eq_toSignal
#check @pairSig.T4
#check @mfSig.eq_toSignal
#check @fwdSig.eq_toSignal
#check @owSig.T4

end Tests.Gaa.GenStatements
