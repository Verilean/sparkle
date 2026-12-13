import Sparkle.Gaa.RulesDo
import Sparkle.Gaa.MethodsFifo

/-!
  GAA unit E, part 2: the pipeline FIFO of `MethodsFifo.lean` written as a `rules module`.

  `Fifo` below elaborates to the `Template` value that `FifoT.tpl` is (`Fifo_eq : Fifo = FifoT.tpl`,
  `rfl`).  Its methods are `first`, `full` (value) and `enq`, `deq` (action), in the order of the
  hand-written template.
-/

namespace Sparkle.Gaa.Methods.Surface
open Sparkle.Gaa.RulesDo

rules module Fifo do
  reg head : BitVec 2 := 0#2
  reg count : BitVec 3 := 0#3
  reg d0 : BitVec 32 := 0#32
  reg d1 : BitVec 32 := 0#32
  reg d2 : BitVec 32 := 0#32
  reg d3 : BitVec 32 := 0#32
  let slot := head@1 + (count@1)[1:0]
  method first : BitVec 32 when count != 0 :=
    mux (head == 0) d0 (mux (head == 1) d1 (mux (head == 2) d2 d3))
  method full : BitVec 1 := count == 4
  method enq (v : BitVec 32) when count@1 != 4 =>
    count <~@1 count@1 + 1
    d0 <~@1 mux (slot == 0) v d0@1
    d1 <~@1 mux (slot == 1) v d1@1
    d2 <~@1 mux (slot == 2) v d2@1
    d3 <~@1 mux (slot == 3) v d3@1
  method deq when count != 0 =>
    head <~ head + 1
    count <~ count - 1

/-- The surface FIFO is the hand-written template, as a value. -/
theorem Fifo_eq : Fifo = FifoT.tpl := rfl

/-- Its initial register values are those of `Fifo.init` (all zero). -/
theorem Fifo_inits : Fifo.inits = [0, 0, 0, 0, 0, 0] := rfl

end Sparkle.Gaa.Methods.Surface
