import Sparkle.Gaa.MethodsRulesFifo
import Sparkle.Gaa.AxiomCheck

/-!
  GAA unit E, part 2: the refusals of the frozen design (§4) as source-located errors of
  `rules module` / `rules do`.  The message is the core's `FlattenError.msg`: the elaborator evaluates
  the core's own checks (`resolveCall`, `Template.check`, `checkTemplates`, `RuleC.flatten`,
  `flattenOut`) and reports their result at the source position.  Each case has an accepted control.
  Test designs: instances of the surface `Fifo` (registers `head`, `count`, `d0`..`d3`; at design
  register 0..5 for the first instance), caller registers after them.
-/

namespace Tests.Gaa.MethodsRulesRefusals
open Sparkle.Gaa.RulesDo Sparkle.Gaa.Methods.Surface

-- ### same method called twice in one rule (action, value)

/-- error: rules do: refused: the same action method (instance 0, method 0) is called twice in one rule -/
#guard_msgs in
rules sm1 (go : Bool) (d : BitVec 32) do
  inst f : Fifo
  rule a when go => f.enq d; f.enq d
  return f.first

/-- error: rules do: refused: the same value method (instance 0, method 0) is called twice in one rule -/
#guard_msgs in
rules sm2 (go : Bool) do
  inst f : Fifo
  reg y : BitVec 32 := 0#32
  rule a when go => y <~ f.first + f.first
  return y

-- control: the same method names of two instances are two different methods
rules sm3 (go : Bool) (d : BitVec 32) do
  inst f : Fifo
  inst g : Fifo
  rule a when go => f.enq d; g.enq d
  return f.first

-- ### two calls writing the same register (`enq` and `deq` both write `count`)

/-- error: rules do: refused: two calls in one rule write the same register 1 -/
#guard_msgs in
rules cw1 (go : Bool) (d : BitVec 32) do
  inst f : Fifo
  rule a when go => f.enq d; f.deq
  return f.first

-- control: `enq` of one instance and `deq` of the other
rules cw2 (go : Bool) (d : BitVec 32) do
  inst f : Fifo
  inst g : Fifo
  rule a when go => f.enq d; g.deq
  return f.first

-- ### the rule and a call it makes write the same register

/-- error: rules do: refused: the rule and a call it makes both write register 1 -/
#guard_msgs in
rules ce1 (go : Bool) (d : BitVec 32) do
  inst f : Fifo
  rule a when go => f.enq d; f.count <~ 1
  return f.first

-- control: the rule writes its own register
rules ce2 (go : Bool) (d : BitVec 32) do
  inst f : Fifo
  reg y : BitVec 3 := 0#3
  rule a when go => f.enq d; y <~ 1
  return f.first

-- ### an instance's register written or read directly

/-- error: rules do: refused: the rule writes register 0 of an instance directly -/
#guard_msgs in
rules dw1 (go : Bool) do
  inst f : Fifo
  rule a when go => f.head <~ 1
  return f.first

/-- error: rules do: refused: the rule reads register 1 of an instance directly -/
#guard_msgs in
rules dr1 (go : Bool) do
  inst f : Fifo
  reg y : BitVec 3 := 0#3
  rule a when go => y <~ f.count
  return f.first

-- ### `return` through a value method that reads at port 1

rules module Peek do
  reg r : BitVec 8 := 0#8
  method peek : BitVec 8 := r@1
  method peek0 : BitVec 8 := r
  method idp (a : BitVec 8) : BitVec 8 := a
  method put (v : BitVec 8) => r <~@1 v

/-- error: rules do: refused: the returned value method reads register 0 at port 1 -/
#guard_msgs in
rules rp1 (go : Bool) do
  inst p : Peek
  rule a when go => p.put 1
  return p.peek

-- also through an argument of another value method
/-- error: rules do: refused: the returned value method reads register 0 at port 1 -/
#guard_msgs in
rules rp3 (go : Bool) do
  inst p : Peek
  rule a when go => p.put 1
  return p.idp p.peek

-- control: the same at port 0
rules rp2 (go : Bool) do
  inst p : Peek
  rule a when go => p.put 1
  return p.peek0

-- ### an action call inside `if`, and inside an expression

/-- error: rules do: refused: action call f.deq inside if/match (only top-level action calls) -/
#guard_msgs in
rules ab1 (go : Bool) do
  inst f : Fifo
  rule a when go =>
    if go then f.deq
  return f.first

/-- error: rules do: refused: action method f.enq used inside an expression -/
#guard_msgs in
rules ae1 (go : Bool) (d : BitVec 32) do
  inst f : Fifo
  reg y : BitVec 32 := 0#32
  rule a when go => y <~ f.enq d
  return y

-- control: the value method `first` in an expression, the action `enq` at the top level
rules ab2 (go : Bool) (d : BitVec 32) do
  inst f : Fifo
  reg y : BitVec 32 := 0#32
  rule a when go => y <~ f.first; f.enq d
  return y

-- ### unknown instance / method, wrong arity / width

/-- error: rules do: refused: unknown instance g -/
#guard_msgs in
rules un1 (go : Bool) (d : BitVec 32) do
  inst f : Fifo
  rule a when go => g.enq d
  return f.first

/-- error: rules do: refused: unknown method f.foo -/
#guard_msgs in
rules un2 (go : Bool) (d : BitVec 32) do
  inst f : Fifo
  rule a when go => f.foo d
  return f.first

/-- error: rules do: refused: unknown method f.bar -/
#guard_msgs in
rules un3 (go : Bool) do
  inst f : Fifo
  reg y : BitVec 32 := 0#32
  rule a when go => y <~ f.bar
  return y

/-- error: rules do: refused: wrong number of arguments (expected 1, got 0) -/
#guard_msgs in
rules ar1 (go : Bool) do
  inst f : Fifo
  rule a when go => f.enq
  return f.first

/-- error: rules do: refused: wrong number of arguments (expected 0, got 1) -/
#guard_msgs in
rules ar2 (go : Bool) (d : BitVec 32) do
  inst f : Fifo
  rule a when go => f.deq d
  return f.first

/-- error: rules do: refused: argument 0 has width 8, expected 32 -/
#guard_msgs in
rules wd1 (go : Bool) (d : BitVec 8) do
  inst f : Fifo
  rule a when go => f.enq d
  return f.first

-- ### `f.m.valid` is a value of `return`

/-- error: rules do: `f.m.valid` is only allowed in `return` (rule `a`) -/
#guard_msgs in
rules vd1 (go : Bool) do
  inst f : Fifo
  reg y : BitVec 1 := 0#1
  rule a when go => y <~ f.first.valid
  return y

-- control: in `return`, also through a `let`
rules vd2 (go : Bool) do
  inst f : Fifo
  let v := f.first.valid
  rule a when go => f.deq
  return v

-- ### a value method used as a statement

/-- error: rules do: `f.first`: `first` is a value method, it can only be used inside an expression -/
#guard_msgs in
rules vs1 (go : Bool) do
  inst f : Fifo
  rule a when go => f.first
  return f.first

-- ### template declarations

/-- error: rules module: refused: method Bad.b calls another method -/
#guard_msgs in
rules module Bad do
  reg r : BitVec 8 := 0#8
  method a : BitVec 8 := r
  method b : BitVec 8 := a + 1

/-- error: rules module: refused: method Bad2.t calls another method -/
#guard_msgs in
rules module Bad2 do
  reg r : BitVec 8 := 0#8
  method a : BitVec 8 := r
  method t (v : BitVec 8) => r <~ v; a

/-- error: rules module: refused: template Rec instantiates itself (recursion) -/
#guard_msgs in
rules module Rec do
  reg r : BitVec 8 := 0#8
  inst me : Rec
  method m : BitVec 8 := r

/-- error: rules module: refused: template Outer instantiates template Fifo inside (not in this version) -/
#guard_msgs in
rules module Outer do
  reg r : BitVec 8 := 0#8
  inst i : Fifo
  method m : BitVec 8 := r

-- a module-level let that calls a method (also through an expression or a further let)

/-- error: rules module: refused: `let alias` calls the method ready (methods cannot be called in a module-level let) -/
#guard_msgs in
rules module LetCall do
  reg r : BitVec 1 := 0#1
  method ready : BitVec 1 := 1#1
  let alias := ready
  method readAlias : BitVec 1 := alias

/-- error: rules module: refused: `let x` calls the method ready (methods cannot be called in a module-level let) -/
#guard_msgs in
rules module LetCall2 do
  reg r : BitVec 8 := 0#8
  method ready : BitVec 8 := r
  let x := ready + 1#8
  let y := x
  method m : BitVec 8 := y

-- control: pure module-level lets (also chained) are accepted
rules module LetPure do
  reg r : BitVec 8 := 0#8
  let x := r + 1#8
  let y := x
  method m : BitVec 8 := y
  method tick => r <~ y

-- a register and a module-level let with the same name, in both orders

/-- error: rules module: `reg r` has the name of the let `r` declared before it -/
#guard_msgs in
rules module LetReg do
  let r := 7#8
  reg r : BitVec 8 := 0#8
  method peek : BitVec 8 := r

/-- error: rules module: `let r` shadows the register `r` -/
#guard_msgs in
rules module RegLet do
  reg r : BitVec 8 := 0#8
  let r := 7#8
  method peek : BitVec 8 := r

-- control: a template without calls and without instances is accepted
rules module Ok do
  reg r : BitVec 8 := 0#8
  method a : BitVec 8 := r
  method b : BitVec 8 := r + 1

/-- error: rules module: only `reg`, `let`, `inst` and `method` items are allowed in a module, not `rule a => r <~ 1` -/
#guard_msgs in
rules module Bad3 do
  reg r : BitVec 8 := 0#8
  rule a => r <~ 1

-- the generated theorems of the accepted controls
#gaa_assert_axioms sm3.flatten_sched sm3.flatten_out cw2.flatten_sched ce2.flatten_sched
  rp2.flatten_sched rp2.flatten_out ab2.flatten_sched vd2.flatten_sched vd2.flatten_out
  sm3.disjoint cw2.disjoint

end Tests.Gaa.MethodsRulesRefusals
