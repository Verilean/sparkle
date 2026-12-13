import Sparkle.Gaa.RulesDoExamples

namespace Tests.Gaa.RulesDoRefusals
open Sparkle.Gaa.RulesDo Sparkle.Gaa Sparkle.Gaa.Gen

-- double write
/-- error: rules do: register `r` is written twice in rule `a` -/
#guard_msgs in
rules dw1 (go : Bool) do
  reg r : BitVec 8 := 0#8
  rule a when go => r <~ 1; r <~ 2
  schedule [a]
  return r

-- double write on one path through a branch
/-- error: rules do: register `r` is written twice in rule `a` -/
#guard_msgs in
rules dw2 (go : Bool) do
  reg r : BitVec 8 := 0#8
  rule a when go =>
    if go then r <~ 1
    r <~ 2
  schedule [a]
  return r

-- unknown register in a write, in a read; unknown input
/-- error: rules do: unknown register `q` (registers: r) -/
#guard_msgs in
rules uk1 (go : Bool) do
  reg r : BitVec 8 := 0#8
  rule a when go => q <~ 1
  schedule [a]
  return r

/-- error: rules do: unknown register, input or let `q` (in scope: r, go) -/
#guard_msgs in
rules uk2 (go : Bool) do
  reg r : BitVec 8 := 0#8
  rule a when go => r <~ q + 1
  schedule [a]
  return r

-- write to an input
/-- error: rules do: write to input `d`: only registers can be written -/
#guard_msgs in
rules wi (go : Bool) (d : BitVec 8) do
  reg r : BitVec 8 := 0#8
  rule a when go => d <~ 1
  schedule [a]
  return r

-- schedule
/-- error: rules do: the schedule is missing the rule(s) b -/
#guard_msgs in
rules sc1 (go : Bool) do
  reg r : BitVec 8 := 0#8
  rule a when go => r <~ 1
  rule b => r <~ 2
  schedule [a]
  return r

/-- error: rules do: unknown rule `zz` in the schedule -/
#guard_msgs in
rules sc2 (go : Bool) do
  reg r : BitVec 8 := 0#8
  rule a when go => r <~ 1
  schedule [a, zz]
  return r

/-- error: rules do: duplicate schedule entry `a` -/
#guard_msgs in
rules sc3 (go : Bool) do
  reg r : BitVec 8 := 0#8
  rule a when go => r <~ 1
  schedule [a, a]
  return r

/-- error: rules do: duplicate rule name `a` -/
#guard_msgs in
rules sc4 (go : Bool) do
  reg r : BitVec 8 := 0#8
  rule a when go => r <~ 1
  rule a => r <~ 2
  schedule [a]
  return r

-- let shadowing / aliasing
/-- error: rules do: `let r` shadows the register `r` -/
#guard_msgs in
rules lt1 (go : Bool) do
  reg r : BitVec 8 := 0#8
  let r := 5#8
  rule a when go => r <~ 1
  schedule [a]
  return r

/-- error: rules do: `let d` shadows the input `d` -/
#guard_msgs in
rules lt2 (go : Bool) (d : BitVec 8) do
  reg r : BitVec 8 := 0#8
  rule a when go =>
    let d := r
    r <~ d
  schedule [a]
  return r

/-- error: rules do: `let t` rebinds the let `t` -/
#guard_msgs in
rules lt3 (go : Bool) do
  reg r : BitVec 8 := 0#8
  let t := r
  let t := r + 1
  rule a when go => r <~ t
  schedule [a]
  return r

/-- error: rules do: `reg r` clashes with the earlier `let r` -/
#guard_msgs in
rules lt4 (go : Bool) do
  let r := 7#8
  reg r : BitVec 8 := 0#8
  rule tick when go => r <~ r + 1
  schedule [tick]
  return r

-- disallowed helpers and terms
def myAdd (a b : BitVec 8) : BitVec 8 := a + b

/-- error: rules do: `myAdd r 1#8` is not in the rule expression grammar: `myAdd` is a helper function or an arbitrary Lean term (only the core operators, `mux c a b` and `if c then a else b` are allowed) -/
#guard_msgs in
rules hp1 (go : Bool) do
  reg r : BitVec 8 := 0#8
  rule a when go => r <~ myAdd r 1#8
  schedule [a]
  return r

/-- error: rules do: `(fun v => v + 1#8) r` is not in the rule expression grammar (allowed: constants, register and input reads `r`, `r@1`, `+ - * &&& ||| ^^^ <<< >>> ~~~`, unary `-`, `== != < ≤ > ≥`, `<ₛ ≤ₛ >ₛ ≥ₛ`, `++`, `x[hi : lo]`, `mux c a b`, `if c then a else b`) -/
#guard_msgs in
rules hp2 (go : Bool) do
  reg r : BitVec 8 := 0#8
  rule a when go => r <~ (fun v => v + 1#8) r
  schedule [a]
  return r

/-- error: rules do: `Signal.register 0#8 r` is not in the rule expression grammar: `Signal.register` is a helper function or an arbitrary Lean term (only the core operators, `mux c a b` and `if c then a else b` are allowed) -/
#guard_msgs in
rules hp3 (go : Bool) do
  reg r : BitVec 8 := 0#8
  rule a when go => r <~ Signal.register 0#8 r
  schedule [a]
  return r

/-- error: rules do: `r.toNat` is not in the rule expression grammar: `r.toNat` is a qualified name or a projection, an arbitrary Lean term -/
#guard_msgs in
rules hp4 (go : Bool) do
  reg r : BitVec 8 := 0#8
  rule a when go => r <~ r.toNat
  schedule [a]
  return r

-- port annotation on an input, bad port, port-1 read in return
/-- error: rules do: port annotation on input `d`: inputs have no ports -/
#guard_msgs in
rules pi1 (go : Bool) (d : BitVec 8) do
  reg r : BitVec 8 := 0#8
  rule a when go => r <~ d@1
  schedule [a]
  return r

/-- error: rules do: `r@2`: a register has ports 0 and 1 -/
#guard_msgs in
rules pi2 (go : Bool) do
  reg r : BitVec 8 := 0#8
  rule a when go => r <~ r@2
  schedule [a]
  return r

/-- error: rules do: a port-1 read in `return` is refused: `r@1` is observed at the cycle start, only port-0 reads (`r` or `r@0`) are allowed -/
#guard_msgs in
rules pr1 (go : Bool) do
  reg r : BitVec 8 := 0#8
  rule a when go => r <~@1 r@1 + 1
  schedule [a]
  return r@1

/-- error: rules do: a port-1 read in `return` is refused: `t` is observed at the cycle start, only port-0 reads (`r` or `r@0`) are allowed -/
#guard_msgs in
rules pr2 (go : Bool) do
  reg r : BitVec 8 := 0#8
  let t := r@1
  rule a when go => r <~ 1
  schedule [a]
  return t

-- widths, literals, declarations, types
/-- error: rules do: width mismatch writing `r`: the register has 8 bit(s), `d` has 4 -/
#guard_msgs in
rules wd1 (go : Bool) (d : BitVec 4) do
  reg r : BitVec 8 := 0#8
  rule a when go => r <~ d
  schedule [a]
  return r

/-- error: rules do: the literal `300#8` does not fit in 8 bit(s) -/
#guard_msgs in
rules wd2 (go : Bool) do
  reg r : BitVec 8 := 300#8
  rule a when go => r <~ 1
  schedule [a]
  return r

/-- error: rules do: the guard `go` has 2 bit(s), a 1-bit guard is needed -/
#guard_msgs in
rules wd3 (go : BitVec 2) do
  reg r : BitVec 8 := 0#8
  rule a when go => r <~ 1
  schedule [a]
  return r

/-- error: rules do: duplicate declaration of `go` -/
#guard_msgs in
rules dc1 (go : Bool) do
  reg r : BitVec 8 := 0#8
  reg go : BitVec 8 := 0#8
  rule a when go => r <~ 1
  schedule [a]
  return r

/-- error: rules do: unsupported type `Nat`; allowed: `Bool`, `BitVec n` -/
#guard_msgs in
rules ty1 (go : Nat) do
  reg r : BitVec 8 := 0#8
  rule a when go => r <~ 1
  schedule [a]
  return r

/-- error: rules do: missing `return` -/
#guard_msgs in
rules rt1 (go : Bool) do
  reg r : BitVec 8 := 0#8
  rule a when go => r <~ 1
  schedule [a]

/-- error: rules do: the input `nm1` has the name of the system -/
#guard_msgs in
rules nm1 (nm1 : Bool) do
  reg r : BitVec 8 := 0#8
  rule a when nm1 => r <~ 1
  schedule [a]
  return r

/-- error: rules do: the input name `gaa_r0` is reserved (it would capture a name of the generated circuit) -/
#guard_msgs in
rules nm2 (gaa_r0 : Bool) do
  reg r : BitVec 8 := 0#8
  rule a when gaa_r0 => r <~ 1
  schedule [a]
  return r

end Tests.Gaa.RulesDoRefusals
