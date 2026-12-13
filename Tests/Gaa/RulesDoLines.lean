import Sparkle.Gaa.RulesDoExamples
import Sparkle.Core.CircuitDo
import Lean

/-!
  Line counts: the counter and GCD in `rules do` against the shortest hand-written `circuit do`
  with the same behaviour (same priority: the earlier rule wins), and a trace check that the hand
  circuits agree with the generated ones (`counter`, `gcdR` of `RulesDoExamples`).
-/

namespace Tests.Gaa.RulesDoLines
open Sparkle.Core.Domain Sparkle.Core.Signal Sparkle.Core Sparkle.Gaa.RulesDoExamples

/-! ### counter -/

def counterHand (inc dec : Signal defaultDomain Bool) : Signal defaultDomain (BitVec 8) :=
  circuit do
    let cnt ← Signal.reg 0#8
    cnt <~ Signal.mux inc (cnt + 1#8) (Signal.mux dec (cnt - 1#8) cnt)
    return cnt

/-! ### GCD -/

def gcdHand (load : Signal defaultDomain Bool) (ia ib : Signal defaultDomain (BitVec 8)) :
    Signal defaultDomain (BitVec 16) :=
  circuit do
    let ra ← Signal.reg 0#8
    let rb ← Signal.reg 0#8
    let a := (ra : Signal defaultDomain (BitVec 8))
    let b := (rb : Signal defaultDomain (BitVec 8))
    return a ++ b
    if load then ra <~ ia; rb <~ ib
    else if ((BitVec.ult · ·) <$> b <*> a) &&& ~~~(b === Signal.pure 0#8) then ra <~ a - b
    else if ((BitVec.ule · ·) <$> a <*> b) &&& ~~~(a === Signal.pure 0#8) then rb <~ b - a
    else

/-! ### The hand circuits agree with the generated ones on a trace -/

/-! ### The line counts, measured on the source text -/

open Lean Elab Command in
/-- `#gaa_lines "file" "start"`: the definition that starts at the first line beginning with `start` and
runs to the next blank line: non-blank lines, longest line, non-whitespace characters. -/
elab "#gaa_lines " file:str start:str : command => do
  let txt ← IO.FS.readFile file.getString
  let ls := (txt.splitOn "\n").dropWhile (fun l => !l.startsWith start.getString)
  let blk := ls.takeWhile (fun l => !(l.all Char.isWhitespace))
  if blk.isEmpty then throwError "#gaa_lines: `{start.getString}` not found in {file.getString}"
  let chars := blk.foldl (fun n l => n + (l.toList.filter (fun c => !c.isWhitespace)).length) 0
  logInfo m!"{start.getString}: {blk.length} lines, longest {(blk.map String.length).foldl max 0}, {chars} chars"

/-- info: rules counter: 5 lines, longest 38, 107 chars -/
#guard_msgs in
#gaa_lines "Sparkle/Gaa/RulesDoExamples.lean" "rules counter"

/-- info: def counterHand: 5 lines, longest 90, 169 chars -/
#guard_msgs in
#gaa_lines "Tests/Gaa/RulesDoLines.lean" "def counterHand"

/-- info: rules gcdR: 7 lines, longest 51, 177 chars -/
#guard_msgs in
#gaa_lines "Sparkle/Gaa/RulesDoExamples.lean" "rules gcdR"

/-- info: def gcdHand: 12 lines, longest 90, 403 chars -/
#guard_msgs in
#gaa_lines "Tests/Gaa/RulesDoLines.lean" "def gcdHand"

/-- A pseudo-random stream (a fixed linear congruence), 1 bit / `w` bits. -/
def rnd (seed m : Nat) (t : Nat) : Nat := ((seed + t) * 1103515245 + 12345) / 65536 % m

def bsig (seed : Nat) (m : Nat) : Signal defaultDomain Bool := ⟨fun t => rnd seed m t == 0⟩
def vsig (seed : Nat) : Signal defaultDomain (BitVec 8) := ⟨fun t => BitVec.ofNat 8 (rnd seed 256 t)⟩

#guard (List.range 300).all fun t =>
  (counterHand (bsig 1 3) (bsig 2 3)).val t == (counter (bsig 1 3) (bsig 2 3)).val t

#guard (List.range 300).all fun t =>
  (gcdHand (bsig 3 9) (vsig 4) (vsig 5)).val t == (gcdR (bsig 3 9) (vsig 4) (vsig 5)).val t

-- the check has power: the traces are not constant, and a hand circuit with the priority swapped
-- (`dec` before `inc`) differs from the generated one
#guard (List.range 300).any fun t => (counter (bsig 1 3) (bsig 2 3)).val t != 0#8
#guard (List.range 300).any fun t => (gcdR (bsig 3 9) (vsig 4) (vsig 5)).val t != 0#16

def counterSwapped (inc dec : Signal defaultDomain Bool) : Signal defaultDomain (BitVec 8) :=
  circuit do
    let cnt ← Signal.reg 0#8
    cnt <~ Signal.mux dec (cnt - 1#8) (Signal.mux inc (cnt + 1#8) cnt)
    return cnt

#guard !(List.range 300).all fun t =>
  (counterSwapped (bsig 1 3) (bsig 2 3)).val t == (counter (bsig 1 3) (bsig 2 3)).val t

end Tests.Gaa.RulesDoLines
