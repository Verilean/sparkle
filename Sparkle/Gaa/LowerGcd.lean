import Sparkle.Gaa.Lower

namespace Sparkle.Gaa.Lower

open Sparkle.Core.Domain Sparkle.Core.Signal Sparkle.Core
open Sparkle.Gaa.Examples

def gcdSig (load : Signal defaultDomain Bool) (ia ib : Signal defaultDomain (BitVec 8)) :
    Signal defaultDomain (BitVec 16) :=
  circuit do
    let a ← Signal.reg 0#8
    let b ← Signal.reg 0#8
    let aS := (a : Signal defaultDomain (BitVec 8))
    let bS := (b : Signal defaultDomain (BitVec 8))
    let wfLoad := load
    let gSubA := Signal.ult bS aS &&& ~~~(bS === (0#8 : Signal defaultDomain (BitVec 8)))
    let wfSubA := gSubA &&& ~~~wfLoad
    let gSubB := Signal.ule aS bS &&& ~~~(aS === (0#8 : Signal defaultDomain (BitVec 8)))
    let wfSubB := gSubB &&& ~~~wfLoad &&& ~~~wfSubA
    a <~ Signal.mux wfLoad ia (Signal.mux wfSubA (aS - bS) aS)
    b <~ Signal.mux wfLoad ib (Signal.mux wfSubB (bS - aS) bS)
    return aS ++ bS

/-- The loop body `circuit do` produces for `gcdSig` (after `runCircuitH` unfolds). -/
def gcdBody (load : Signal defaultDomain Bool) (ia ib : Signal defaultDomain (BitVec 8))
    (live : Signal defaultDomain (BitVec 8 × BitVec 8 × Unit)) :
    Signal defaultDomain (BitVec 8 × BitVec 8 × Unit) :=
  let aS : Signal defaultDomain (BitVec 8) := Signal.map Prod.fst live
  let bS : Signal defaultDomain (BitVec 8) := Signal.map Prod.fst (Signal.map Prod.snd live)
  let wfLoad := load
  let gSubA := Signal.ult bS aS &&& ~~~(bS === (Signal.pure 0#8 : Signal defaultDomain (BitVec 8)))
  let wfSubA := gSubA &&& ~~~wfLoad
  let gSubB := Signal.ule aS bS &&& ~~~(aS === (Signal.pure 0#8 : Signal defaultDomain (BitVec 8)))
  let wfSubB := gSubB &&& ~~~wfLoad &&& ~~~wfSubA
  bundle2
    (Signal.register 0#8 (Signal.mux wfLoad ia (Signal.mux wfSubA (aS - bS) aS)))
    (bundle2
      (Signal.register 0#8 (Signal.mux wfLoad ib (Signal.mux wfSubB (bS - aS) bS)))
      (Signal.pure ()))

/-- One cycle of the GCD circuit on values, with the circuit's own comparisons. -/
def gcdNext (ld : Bool) (xa xb a b : BitVec 8) : BitVec 8 × BitVec 8 :=
  let wfSubA := (BitVec.ult b a && !(b == 0#8)) && !ld
  let wfSubB := (BitVec.ule a b && !(a == 0#8)) && !ld && !wfSubA
  (if ld then xa else if wfSubA then a - b else a,
   if ld then xb else if wfSubB then b - a else b)

/-- Explicit recurrence of the GCD circuit's register pair. -/
def gcdRec (load : Signal defaultDomain Bool) (ia ib : Signal defaultDomain (BitVec 8)) :
    Nat → BitVec 8 × BitVec 8
  | 0 => (0#8, 0#8)
  | t + 1 => gcdNext (load.val t) (ia.val t) (ib.val t) (gcdRec load ia ib t).1 (gcdRec load ia ib t).2

theorem gcdSig_val (load : Signal defaultDomain Bool) (ia ib : Signal defaultDomain (BitVec 8))
    (t : Nat) :
    (gcdSig load ia ib).val t = (gcdRec load ia ib t).1 ++ (gcdRec load ia ib t).2 := by
  unfold gcdSig
  simp only [runCircuitH, packRegister]
  have key : ∀ t, (Signal.loop (gcdBody load ia ib)).val t =
      ((gcdRec load ia ib t).1, (gcdRec load ia ib t).2, ()) :=
    Sparkle.Verification.LoopProps.loop_iterate (gcdBody load ia ib) (0#8, 0#8, ())
      (fun t s =>
        let r := gcdNext (load.val t) (ia.val t) (ib.val t) s.1 s.2.1
        (r.1, r.2, ()))
      (fun t => ((gcdRec load ia ib t).1, (gcdRec load ia ib t).2, ()))
      (fun _ => rfl) (fun _ _ => rfl) rfl (fun t => rfl)
  show ((Signal.loop (gcdBody load ia ib)).val t).1 ++
    ((Signal.loop (gcdBody load ia ib)).val t).2.1 =
    (gcdRec load ia ib t).1 ++ (gcdRec load ia ib t).2
  rw [key]

end Sparkle.Gaa.Lower
