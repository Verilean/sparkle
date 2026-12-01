-- Tutorial example 7: the SAME input stream on the two sides of the theorem.
--
-- The theorem `delay8.ved_u1` (docs/research/ReadingTheTheorem.md) takes ONE input
-- stream `ins : Nat → String → Nat` and says two things about it:
--   * the DSL side:  `srcOf c f ins "out" t`  (your Lean function, applied to `ins`);
--   * the IR side:   the run `runModule … (seedFwd m K ins) K (st0 c m) …`.
-- This file picks a concrete `ins` and computes both sides, cycle by cycle.
-- Every number quoted in docs/tutorial/md/Ch07c_VerifiedSynthesis.md §7c.9 is pinned here.
--
-- Run from the repository root:
--   lake build Tools.VedU1Entry
--   lake env lean docs/research/examples/tutorial/Ex7_TwoSides.lean ; echo "exit $?"
--
-- Note on the checks. `#ved_u1` registers `delay8.ved_mod` and `delay8.ved_contract` as
-- kernel constants WITHOUT compiled code, so `#guard` / `#eval` cannot call them. The
-- checks on them are therefore `by decide +kernel`: the kernel evaluates the statement
-- (no `native_decide`, no extra axiom; see the `#print axioms` at the end).
-- `#guard` is used where no entry constant is involved.
import Tools.VedU1Entry
import Sparkle.Core.CircuitMonad

open Sparkle.Core Sparkle.Core.Domain Sparkle.Core.Signal
open Sparkle.IR.Semantics Tools.VedU1Contract

set_option maxRecDepth 100000

/-! ## Helpers (in this file only) -/

/-- An input stream from columns: `mkIns [("_gen_x", [5, 9])]` has `_gen_x` = 5 at t = 0,
9 at t = 1, and 0 at every other time; every name not listed is 0 at every time
(this includes `clk` and `rst`). -/
def mkIns (cols : List (String × List Nat)) : Nat → String → Nat :=
  fun t n => ((cols.lookup n).getD []).getD t 0

/-- IR side: run the statement list `b` of module `m` for `K` cycles from `st0`, seeded by
`seedFwd` exactly as in `OutputsOn`; per cycle, read the values of `names` in the cycle's
final environment. `none` means the run failed. -/
def irOut (c : Contract) (m : Sparkle.IR.AST.Module) (b : List Sparkle.IR.AST.Stmt)
    (ins : Nat → String → Nat) (K : Nat) (names : List String) : Option (List (List Nat)) :=
  (runModule (declWidth m) b (seedFwd m K ins) K (st0 c m) (fun _ _ => 0)).map
    (·.map fun e => names.map e)

/-- DSL side: `srcOf` (the declaration `f` applied to `ins`, observed at port `o`) at t < K. -/
def dslOut (c : Contract) (f : c.table.Ty) (ins : Nat → String → Nat) (K : Nat) (o : String) :
    List Nat :=
  (List.range K).map (srcOf c f ins o)

/-- A well-ordered arrangement of a body: repeatedly take the first statement none of whose
reads is written by another remaining statement. The same rule as `Tools.VedU1Entry.orderBody`,
written over (index, statement) pairs and with a fuel argument so that the kernel can evaluate
it (statements are removed by index, not by `==`). -/
def orderFuel : Nat → List (Nat × Sparkle.IR.AST.Stmt) → List Sparkle.IR.AST.Stmt →
    List Sparkle.IR.AST.Stmt
  | 0, rest, out => out ++ rest.map (·.2)
  | n + 1, rest, out =>
    match rest.find? (fun p => (Sparkle.IR.Reorder.stmtReads p.2).all
        (fun r => !(Sparkle.IR.Reorder.writesOf ((rest.filter (·.1 != p.1)).map (·.2))).contains r)) with
    | some p => orderFuel n (rest.filter (·.1 != p.1)) (out ++ [p.2])
    | none => out ++ rest.map (·.2)

/-- `orderFuel` on a whole body. -/
def ordered (body : List Sparkle.IR.AST.Stmt) : List Sparkle.IR.AST.Stmt :=
  orderFuel body.length (body.zipIdx.map fun p => (p.2, p.1)) []

/-! ## The circuit and the input of the tutorial waveform -/

def delay8 (x : Signal defaultDomain (BitVec 8)) : Signal defaultDomain (BitVec 8) :=
  Signal.register 0#8 x

#ved_u1 delay8

/-- (a) `_gen_x` = 5, 9, 9, 3, 7 at t = 0..4; `rst` = 0; `clk` = 0 (it is free in the theorem). -/
def ins5 : Nat → String → Nat := mkIns [("_gen_x", [5, 9, 9, 3, 7])]

-- The value table of `ins5` at t = 0..4 (one list per name):
#guard (List.range 5).map (fun t => ins5 t "_gen_x") == [5, 9, 9, 3, 7]
#guard (List.range 5).map (fun t => ins5 t "rst") == [0, 0, 0, 0, 0]
#guard (List.range 5).map (fun t => ins5 t "clk") == [0, 0, 0, 0, 0]

/-! ## (b) DSL side -/

-- `PTy.sig` turns the stream of numbers into a `Signal` of `BitVec 8`: value at t is
-- `BitVec.ofNat 8 (ins t "_gen_x")`.
#guard (List.range 5).map (fun t => (((PTy.bv 8).sig ins5 "_gen_x").val t).toNat) == [5, 9, 9, 3, 7]
-- `PTy.bit` turns a number into a Bool: nonzero is `true`.
#guard (List.range 3).map (fun t =>
    (show Bool from ((PTy.bit).sig (mkIns [("en", [1, 0, 7])]) "en").val t)) == [true, false, true]

-- `applyIns` feeds `delay8` with that signal; observe the result at t = 0..4.
-- (`BitVec` values, converted to Nat.)
example : (List.range 5).map (fun t =>
    ((applyIns delay8.ved_contract.table.ins delay8.ved_contract.inNames ins5 delay8).val t).toNat)
    = [0, 5, 9, 9, 3] := by decide +kernel

-- `srcOf` = `applyIns` + observation as a number, read at the port named "out".
example : dslOut delay8.ved_contract delay8 ins5 5 "out" = [0, 5, 9, 9, 3] := by decide +kernel

/-! ## (c) IR side -/

-- `st0`: the register `_gen_out` starts at its init value 0; every other name is 0.
example : delay8.ved_contract.inits = [("_gen_out", 0)] := by decide +kernel
example : st0 delay8.ved_contract delay8.ved_mod "_gen_out" = 0 := by decide +kernel

-- `seedFwd m 5 ins j` feeds `_gen_x` at stream time K-1-j = 4-j. `runModule` counts its
-- cycle index DOWN, so index j = 0, 1, 2, 3, 4 reads stream time 4, 3, 2, 1, 0:
-- `ins5` at times 4, 3, 2, 1, 0 is 7, 3, 9, 9, 5.
example : (List.range 5).map (fun j =>
    seedFwd delay8.ved_mod 5 ins5 j (st0 delay8.ved_contract delay8.ved_mod) "_gen_x")
    = [7, 3, 9, 9, 5] := by decide +kernel
-- The run starts at index K-1 = 4 (the first trace entry), so trace position t sees time t.
-- `clk` and `rst` come from `ins5` too (both 0); the register `_gen_out` comes from the state.

/-- The run, per cycle: (`_gen_x`, `_gen_out`, `out`). -/
example : irOut delay8.ved_contract delay8.ved_mod delay8.ved_mod.body ins5 5
      ["_gen_x", "_gen_out", "out"] =
    some [[5, 0, 0], [9, 5, 5], [9, 9, 9], [3, 9, 9], [7, 3, 3]] := by decide +kernel

/-! ## (d) both sides in one table, and the theorem at this input -/

-- t:           0  1  2  3  4
-- _gen_x:      5  9  9  3  7
-- DSL  out:    0  5  9  9  3
-- IR   out:    0  5  9  9  3
example : (irOut delay8.ved_contract delay8.ved_mod delay8.ved_mod.body ins5 5 ["out"]).map
      (·.map (·.head!)) = some (dslOut delay8.ved_contract delay8 ins5 5 "out") := by
  decide +kernel

-- `InputsOk` for this `ins5`: every data input fits its declared width (8 bits) at every time,
-- and `rst` is 0 at every time. (`clk` is not constrained.)
theorem ok5 : InputsOk delay8.ved_contract delay8.ved_mod ins5 := by
  refine ⟨?_, ?_⟩
  · intro t p hp
    have hd : delay8.ved_contract.dataInputs = [⟨"_gen_x", .bitVector 8⟩] := by decide +kernel
    have hw : declWidth delay8.ved_mod "_gen_x" = 8 := by decide +kernel
    rw [hd] at hp
    have hp' : p = ⟨"_gen_x", .bitVector 8⟩ := by simpa using hp
    subst hp'
    show ins5 t "_gen_x" < 2 ^ declWidth delay8.ved_mod "_gen_x"
    rw [hw]
    show [5, 9, 9, 3, 7].getD t 0 < 2 ^ 8
    match t with
    | 0 | 1 | 2 | 3 | 4 => decide
    | n + 5 => simp
  · intro t kr hkr
    have hc : delay8.ved_contract.clkRst = some ("clk", "rst") := by decide +kernel
    rw [hc] at hkr
    cases hkr
    have hl : List.lookup "rst" [("_gen_x", [5, 9, 9, 3, 7])] = none := rfl
    show ((List.lookup "rst" [("_gen_x", [5, 9, 9, 3, 7])]).getD [])[t]?.getD 0 = 0
    rw [hl]
    simp

/-- The theorem `delay8.ved_u1`, instantiated at `ins5` and K = 5: the run does not fail, and
`out` at t = 0..4 is the number the DSL side computes: 0, 5, 9, 9, 3. -/
theorem delay8_at_ins5 :
    ∃ envs, runModule (declWidth delay8.ved_mod) delay8.ved_mod.body
        (seedFwd delay8.ved_mod 5 ins5) 5 (st0 delay8.ved_contract delay8.ved_mod)
        (fun _ _ => 0) = some envs ∧
      ∀ t, t < 5 → ∃ env, envs[t]? = some env ∧ env "out" = [0, 5, 9, 9, 3].getD t 0 := by
  have hwo : Sparkle.IR.Reorder.woCheck [] delay8.ved_mod.body = true := by decide
  obtain ⟨envs, hrun, hall⟩ := outputs_body delay8.ved_u1.2.2.2.2 hwo ins5 ok5 5
  refine ⟨envs, hrun, fun t ht => ?_⟩
  have hmem : (⟨"out", .bitVector 8⟩ : Sparkle.IR.AST.Port) ∈ delay8.ved_contract.outputs :=
    List.Mem.head _
  obtain ⟨env, he, hv⟩ := hall t ht _ hmem
  refine ⟨env, he, ?_⟩
  rw [hv]
  obtain rfl | rfl | rfl | rfl | rfl : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 := by omega
  all_goals decide +kernel

/-- info: 'delay8_at_ins5' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms delay8_at_ins5

/-! ## (e) inputs OUTSIDE `InputsOk` -/

/-- Not 8-bit: 300 at t = 2. -/
def insBig : Nat → String → Nat := mkIns [("_gen_x", [5, 9, 300, 3, 7])]
/-- Reset high at t = 2 (data as in `ins5`). -/
def insRst : Nat → String → Nat := mkIns [("_gen_x", [5, 9, 9, 3, 7]), ("rst", [0, 0, 1, 0, 0])]

-- Both are outside the statement: `InputsOk` is false for them.
theorem insBig_not_ok : ¬ InputsOk delay8.ved_contract delay8.ved_mod insBig := by
  intro h
  have hd : delay8.ved_contract.dataInputs = [⟨"_gen_x", .bitVector 8⟩] := by decide +kernel
  have hw : declWidth delay8.ved_mod "_gen_x" = 8 := by decide +kernel
  have := h.1 2 ⟨"_gen_x", .bitVector 8⟩ (by rw [hd]; exact List.Mem.head _)
  rw [hw] at this
  revert this
  decide +kernel

theorem insRst_not_ok : ¬ InputsOk delay8.ved_contract delay8.ved_mod insRst := by
  intro h
  have hc : delay8.ved_contract.clkRst = some ("clk", "rst") := by decide +kernel
  have := h.2 2 ("clk", "rst") hc
  revert this
  decide +kernel

-- (e1) 300 on the 8-bit port of `delay8`. DSL: `BitVec.ofNat 8 300 = 44`.
#guard (BitVec.ofNat 8 300).toNat == 44
example : dslOut delay8.ved_contract delay8 insBig 5 "out" = [0, 5, 9, 44, 3] := by
  decide +kernel
-- IR: the input wire carries 300 as it is (second column), the register stores it MASKED to
-- 8 bits (`_gen_out` = 44 at t = 3), so for `delay8` the two sides still agree on `out`.
example : irOut delay8.ved_contract delay8.ved_mod delay8.ved_mod.body insBig 5
      ["_gen_x", "_gen_out", "out"] =
    some [[5, 0, 0], [9, 5, 5], [300, 9, 9], [3, 44, 44], [7, 3, 3]] := by decide +kernel

-- A circuit that reads the input directly shows the difference: `pass8 x = x`.
def pass8 (x : Signal defaultDomain (BitVec 8)) : Signal defaultDomain (BitVec 8) := x
#ved_u1 pass8
-- DSL: 5, 9, 44, 3, 7.  IR: 5, 9, 300, 3, 7.  They first differ at t = 2.
example : dslOut pass8.ved_contract pass8 insBig 5 "out" = [5, 9, 44, 3, 7] := by decide +kernel
example : irOut pass8.ved_contract pass8.ved_mod pass8.ved_mod.body insBig 5 ["_gen_x", "out"] =
    some [[5, 5], [9, 9], [300, 300], [3, 3], [7, 7]] := by decide +kernel

-- A comparison with 44: `eq44 x = (x === 44)`. At t = 2: DSL sees 44 and answers 1, IR sees 300
-- and answers 0.
def eq44 (x : Signal defaultDomain (BitVec 8)) : Signal defaultDomain Bool := x === 44#8
#ved_u1 eq44
example : dslOut eq44.ved_contract eq44 insBig 5 "out" = [0, 0, 1, 0, 0] := by decide +kernel
example : irOut eq44.ved_contract eq44.ved_mod eq44.ved_mod.body insBig 5 ["_gen_x", "out"] =
    some [[5, 0], [9, 0], [300, 0], [3, 0], [7, 0]] := by decide +kernel

-- `add8` (defined below) with a = 300, b = 1 at t = 1 happens to agree: the IR masks the sum,
-- 301 mod 256 = 45, and the DSL adds 44 + 1 = 45.
-- (checked in the add8 section at the end of this file)

-- (e2) rst = 1 at t = 2. DSL: `Signal.register` has no reset input: it ignores `rst`.
example : dslOut delay8.ved_contract delay8 insRst 5 "out" = [0, 5, 9, 9, 3] := by
  decide +kernel
-- IR: the register is synchronous-reset: when `rst` is 1 at t = 2 the register loads its init
-- value 0 instead of `_gen_x`, so `out` is 0 at t = 3 (DSL: 9). First difference: t = 3.
example : irOut delay8.ved_contract delay8.ved_mod delay8.ved_mod.body insRst 5
      ["_gen_x", "rst", "_gen_out", "out"] =
    some [[5, 0, 0, 0], [9, 0, 5, 5], [9, 1, 9, 9], [3, 0, 0, 0], [7, 0, 3, 3]] := by
  decide +kernel

/-! ## (f) more circuits, same method -/

-- enReg8: two inputs, one of them a Bool. `en` = 1,0,1,1,0,0 and `x` = 5,9,9,3,7,1.
def enReg8 (en : Signal defaultDomain Bool) (x : Signal defaultDomain (BitVec 8)) :
    Signal defaultDomain (BitVec 8) :=
  Signal.registerWithEnable 0#8 en x
#ved_u1 enReg8

def insE : Nat → String → Nat :=
  mkIns [("_gen_en", [1, 0, 1, 1, 0, 0]), ("_gen_x", [5, 9, 9, 3, 7, 1])]

-- t:         0 1 2 3 4 5
-- en:        1 0 1 1 0 0
-- x:         5 9 9 3 7 1
-- DSL out:   0 5 5 9 3 3
-- IR  out:   0 5 5 9 3 3
example : dslOut enReg8.ved_contract enReg8 insE 6 "out" = [0, 5, 5, 9, 3, 3] := by
  decide +kernel
example : irOut enReg8.ved_contract enReg8.ved_mod enReg8.ved_mod.body insE 6
      ["_gen_en", "_gen_x", "out"] =
    some [[1, 5, 0], [0, 9, 5], [1, 9, 5], [1, 3, 9], [0, 7, 3], [0, 1, 3]] := by decide +kernel

-- counter8: feedback. `en` = 1,1,0,1,1,1.
def counter8 (en : Signal defaultDomain Bool) : Signal defaultDomain (BitVec 8) :=
  runCircuitH (αs := [BitVec 8]) (0#8, ())
    (fun regs => do
      let (r0, _) := regs
      Circuit.next r0 (Signal.mux en (Circuit.read r0 + 1#8) (Circuit.read r0))
      return Circuit.read r0)
#ved_u1 counter8

def insC : Nat → String → Nat := mkIns [("_gen_en", [1, 1, 0, 1, 1, 1])]

-- The synthesizer writes the body of counter8 with a read before the assignment. The
-- theorem is about every arrangement in which each wire is assigned before it is read
-- (`OrderStmt`, `OutputsStmt`), NOT about the body as listed. Run the body AS LISTED and the
-- output stays 0 (the first pass reads stale values); run a well-ordered arrangement
-- (`ordered`, this file's copy of the entry's `orderBody`) and it counts.
example : Sparkle.IR.Reorder.woCheck [] counter8.ved_mod.body = false := by decide +kernel
example : OrderOk counter8.ved_mod (ordered counter8.ved_mod.body) = true := by
  decide +kernel
example : irOut counter8.ved_contract counter8.ved_mod counter8.ved_mod.body insC 6
      ["_gen_en", "out"] = some [[1, 0], [1, 0], [0, 0], [1, 0], [1, 0], [1, 0]] := by
  decide +kernel

-- t:         0 1 2 3 4 5
-- en:        1 1 0 1 1 1
-- DSL out:   0 1 2 2 3 4
-- IR  out:   0 1 2 2 3 4   (well-ordered arrangement)
example : dslOut counter8.ved_contract counter8 insC 6 "out" = [0, 1, 2, 2, 3, 4] := by
  decide +kernel
example : irOut counter8.ved_contract counter8.ved_mod
      (ordered counter8.ved_mod.body) insC 6 ["_gen_en", "out"] =
    some [[1, 0], [1, 1], [0, 2], [1, 2], [1, 3], [1, 4]] := by decide +kernel

-- add8: combinational, two inputs. The sum wraps at 256: 255 + 1 = 0 at t = 3.
def add8 (a b : Signal defaultDomain (BitVec 8)) : Signal defaultDomain (BitVec 8) := a + b
#ved_u1 add8

def insA : Nat → String → Nat :=
  mkIns [("_gen_a", [100, 200, 250, 255, 1]), ("_gen_b", [50, 55, 5, 1, 255])]

-- t:         0   1   2   3   4
-- a:         100 200 250 255 1
-- b:         50  55  5   1   255
-- DSL out:   150 255 255 0   0
-- IR  out:   150 255 255 0   0
example : dslOut add8.ved_contract add8 insA 5 "out" = [150, 255, 255, 0, 0] := by decide +kernel
example : irOut add8.ved_contract add8.ved_mod add8.ved_mod.body insA 5
      ["_gen_a", "_gen_b", "out"] =
    some [[100, 50, 150], [200, 55, 255], [250, 5, 255], [255, 1, 0], [1, 255, 0]] := by
  decide +kernel

/-! ## Axioms of the theorems added in this file -/

/- Which of the standard axioms a proof uses depends on the Lean version (`propext` alone on 4.32,
all three on 4.36), so the check is the policy itself: only `propext`, `Classical.choice`,
`Quot.sound`. -/
open Lean Elab Command in
run_cmd do
  for n in [``ok5, ``insBig_not_ok, ``insRst_not_ok] do
    let axs ← liftCoreM (collectAxioms n)
    unless axs.all ([``propext, ``Classical.choice, ``Quot.sound].contains ·) do
      throwError "{n}: axioms outside the standard three: {axs}"

def insA300 : Nat → String → Nat :=
  mkIns [("_gen_a", [100, 300, 250, 255, 1]), ("_gen_b", [50, 1, 5, 1, 255])]
example : dslOut add8.ved_contract add8 insA300 5 "out" = [150, 45, 255, 0, 0] := by
  decide +kernel
example : irOut add8.ved_contract add8.ved_mod add8.ved_mod.body insA300 5
      ["_gen_a", "_gen_b", "out"] =
    some [[100, 50, 150], [300, 1, 45], [250, 5, 255], [255, 1, 0], [1, 255, 0]] := by
  decide +kernel
