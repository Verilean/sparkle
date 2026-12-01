import Sparkle.Core.Domain
import Std.Data.HashMap

/-!
# Signal Module

This module defines the stream-based signal semantics for Sparkle HDL.

## Overview

Signals represent time-varying hardware values using infinite streams.
A `Signal d α` is essentially a function `Nat → α` where `Nat` represents
discrete time steps (clock cycles).

## Key Concepts

- **Stream**: An infinite sequence `Nat → α` representing values over time
- **Signal**: A stream tagged with a clock domain for type safety
- **Domain**: Type-level clock domain tracking prevents mixing signals from different clocks

## Core Primitives

### Registers

Use `Signal.register init input` to create state elements (delays by 1 cycle):

```lean
-- Simple register chain (feed-forward)
def registerChain (input : Signal Domain (BitVec 8)) : Signal Domain (BitVec 8) :=
  let d1 := Signal.register 0#8 input
  let d2 := Signal.register 0#8 d1
  d2

-- Counter with feedback (requires let rec)
def counter {dom : DomainConfig} : Signal dom (BitVec 8) :=
  let rec count := Signal.register 0#8 (count.map (· + 1))
  count
```

### Multiplexers

Use `Signal.mux` for conditional logic (NOT if-then-else):

```lean
def conditionalInc (enable : Signal Domain Bool) (input : Signal Domain (BitVec 8))
    : Signal Domain (BitVec 8) :=
  let next := input.map (· + 1)
  Signal.mux enable next input  -- Select between increment or hold
```

## Simulation

Signals can be simulated directly to verify behavior before synthesis:

```lean
#eval Signal.simulate myCircuit inputs |>.take 10
```

See also: `Sparkle.Core.Domain` for clock domain configuration.
-/

namespace Sparkle.Core.Signal

open Sparkle.Core.Domain

-- Cache reader: reads arr[t] from an IORef, with the entire read in C.
-- Prevents LICM from hoisting `unsafeIO cacheRef.get` out of lambdas by
-- making the read genuinely depend on `t` (opaque + @[extern]).
-- First observed on Lean 4.28.  The barrier is retained across the v4.32.1
-- bump; whether the compiler still needs it has not been re-tested.
@[extern "sparkle_cache_get"]
private opaque cacheGet {α : Type} [Nonempty α] (ref : @& IO.Ref (Array α)) (t : @& Nat) (fallback : α) : α

-- Signal evaluator: calls signal_val(t) inside IO for proper sequencing.
-- Prevents the Lean compiler from reordering pure signal evaluation after
-- IO operations like cacheRef.swap that empty the cache.
@[extern "sparkle_eval_at"]
private opaque evalSignalAt {α : Type} (f : @& (Nat → α)) (t : @& Nat) : IO α
/--
  Stream is an infinite sequence of values indexed by natural numbers.
  Time 0 is the initial state, time 1 is after first clock cycle, etc.
-/
def Stream (α : Type u) : Type u := Nat → α

/--
  Signal represents a time-varying value in a specific clock domain.
  It wraps a Stream and carries domain information at the type level.

  The domain parameter ensures signals from different clock domains
  cannot be accidentally mixed.
-/
structure Signal (dom : DomainConfig) (α : Type u) where
  val : Stream α

-- Inhabited instance needed for opaque definitions
instance [Inhabited α] : Inhabited (Signal dom α) where
  default := ⟨fun _ => default⟩

namespace Signal

variable {dom : DomainConfig} {α β γ : Type u}

/-- Access the value of a signal at a specific time -/
@[inline]
def atTime (s : Signal dom α) (t : Nat) : α := s.val t

/-- Create a constant signal (same value at all times) -/
def pure (x : α) : Signal dom α :=
  ⟨fun _ => x⟩

/-- Map a function over a signal (combinational logic) -/
def map (f : α → β) (s : Signal dom α) : Signal dom β :=
  ⟨fun t => f (s.val t)⟩

/-- Apply a signal of functions to a signal of values -/
def ap (sf : Signal dom (α → β)) (s : Signal dom α) : Signal dom β :=
  ⟨fun t => sf.val t (s.val t)⟩

/-- Sequence two signals -/
def seq (sf : Signal dom (α → β)) (s : Unit → Signal dom α) : Signal dom β :=
  ap sf (s ())

/-- Monadic bind for signals -/
def bind (s : Signal dom α) (f : α → Signal dom β) : Signal dom β :=
  ⟨fun t => (f (s.val t)).val t⟩

/--
  Register (D Flip-Flop) primitive.

  At time 0: outputs the initial value
  At time t > 0: outputs the input value from time (t-1)

  This implements a single-cycle delay, the fundamental building block
  of sequential logic.
-/
def register (init : α) (input : Signal dom α) : Signal dom α :=
  ⟨fun t => match t with
    | 0 => init
    | n + 1 => input.val n⟩

/--
  Register with enable signal.

  When enable is true: register updates normally
  When enable is false: register holds its current value

  At time 0: outputs the initial value.
  At time n + 1: captures input[n] if enabled, otherwise retains output[n].
-/
def registerWithEnable (init : α) (en : Signal dom Bool) (input : Signal dom α) : Signal dom α :=
  let rec go : Nat → α
    | 0 => init
    | n + 1 =>
      if en.val n then input.val n else go n
  ⟨go⟩

/-- Helper to create a signal from a stream -/
def fromStream (s : Stream α) : Signal dom α := ⟨s⟩

/-- Helper to extract stream from signal -/
def toStream (s : Signal dom α) : Stream α := s.val

/-- Sample a signal for the first n cycles -/
def sample (s : Signal dom α) (n : Nat) : List α :=
  List.range n |>.map s.val

end Signal

-- Functor instance for Signal
instance : Functor (Signal dom) where
  map := Signal.map

-- Applicative instance for Signal
instance : Applicative (Signal dom) where
  pure := Signal.pure
  seq := Signal.seq

-- Monad instance for Signal
instance : Monad (Signal dom) where
  pure := Signal.pure
  bind := Signal.bind

-- Hardware operator overloading for Signal (BitVec n)
-- Enables writing `a + b` instead of `(· + ·) <$> a <*> b`

instance : HAdd (Signal dom (BitVec n)) (Signal dom (BitVec n)) (Signal dom (BitVec n)) where
  hAdd a b := (· + ·) <$> a <*> b

instance : HSub (Signal dom (BitVec n)) (Signal dom (BitVec n)) (Signal dom (BitVec n)) where
  hSub a b := (· - ·) <$> a <*> b

instance : HMul (Signal dom (BitVec n)) (Signal dom (BitVec n)) (Signal dom (BitVec n)) where
  hMul a b := (· * ·) <$> a <*> b

instance : HAnd (Signal dom (BitVec n)) (Signal dom (BitVec n)) (Signal dom (BitVec n)) where
  hAnd a b := (· &&& ·) <$> a <*> b

instance : HOr (Signal dom (BitVec n)) (Signal dom (BitVec n)) (Signal dom (BitVec n)) where
  hOr a b := (· ||| ·) <$> a <*> b

instance : HXor (Signal dom (BitVec n)) (Signal dom (BitVec n)) (Signal dom (BitVec n)) where
  hXor a b := (· ^^^ ·) <$> a <*> b

-- Bit concatenation for Signal (BitVec)
-- Enables: a ++ b instead of (· ++ ·) <$> a <*> b

instance : HAppend (Signal dom (BitVec m)) (Signal dom (BitVec n)) (Signal dom (BitVec (m + n))) where
  hAppend a b := (· ++ ·) <$> a <*> b

instance : HAppend (Signal dom (BitVec m)) (BitVec n) (Signal dom (BitVec (m + n))) where
  hAppend a b := (· ++ ·) <$> a <*> Signal.pure b

instance : HAppend (BitVec m) (Signal dom (BitVec n)) (Signal dom (BitVec (m + n))) where
  hAppend a b := (· ++ ·) <$> Signal.pure a <*> b

-- Mixed Signal/constant operator overloading
-- Enables: `count + 1#8`, `val &&& 0xFF#8` without explicit Signal.pure

-- Implementation uses (· op ·) <$> a <*> Signal.pure b form so that the
-- synthesis compiler's Seq.seq + Functor.map pattern recognizes the operation
-- even inside inlined private function bodies.

instance : HAdd (Signal dom (BitVec n)) (BitVec n) (Signal dom (BitVec n)) where
  hAdd a b := (· + ·) <$> a <*> Signal.pure b
instance : HAdd (BitVec n) (Signal dom (BitVec n)) (Signal dom (BitVec n)) where
  hAdd a b := (· + ·) <$> Signal.pure a <*> b

instance : HSub (Signal dom (BitVec n)) (BitVec n) (Signal dom (BitVec n)) where
  hSub a b := (· - ·) <$> a <*> Signal.pure b
instance : HSub (BitVec n) (Signal dom (BitVec n)) (Signal dom (BitVec n)) where
  hSub a b := (· - ·) <$> Signal.pure a <*> b

instance : HMul (Signal dom (BitVec n)) (BitVec n) (Signal dom (BitVec n)) where
  hMul a b := (· * ·) <$> a <*> Signal.pure b
instance : HMul (BitVec n) (Signal dom (BitVec n)) (Signal dom (BitVec n)) where
  hMul a b := (· * ·) <$> Signal.pure a <*> b

instance : HAnd (Signal dom (BitVec n)) (BitVec n) (Signal dom (BitVec n)) where
  hAnd a b := (· &&& ·) <$> a <*> Signal.pure b
instance : HAnd (BitVec n) (Signal dom (BitVec n)) (Signal dom (BitVec n)) where
  hAnd a b := (· &&& ·) <$> Signal.pure a <*> b

instance : HOr (Signal dom (BitVec n)) (BitVec n) (Signal dom (BitVec n)) where
  hOr a b := (· ||| ·) <$> a <*> Signal.pure b
instance : HOr (BitVec n) (Signal dom (BitVec n)) (Signal dom (BitVec n)) where
  hOr a b := (· ||| ·) <$> Signal.pure a <*> b

instance : HXor (Signal dom (BitVec n)) (BitVec n) (Signal dom (BitVec n)) where
  hXor a b := (· ^^^ ·) <$> a <*> Signal.pure b
instance : HXor (BitVec n) (Signal dom (BitVec n)) (Signal dom (BitVec n)) where
  hXor a b := (· ^^^ ·) <$> Signal.pure a <*> b

instance : HShiftLeft (Signal dom (BitVec n)) (BitVec n) (Signal dom (BitVec n)) where
  hShiftLeft a b := (· <<< ·) <$> a <*> Signal.pure b
instance : HShiftLeft (BitVec n) (Signal dom (BitVec n)) (Signal dom (BitVec n)) where
  hShiftLeft a b := (· <<< ·) <$> Signal.pure a <*> b
instance : HShiftRight (Signal dom (BitVec n)) (BitVec n) (Signal dom (BitVec n)) where
  hShiftRight a b := (· >>> ·) <$> a <*> Signal.pure b
instance : HShiftRight (BitVec n) (Signal dom (BitVec n)) (Signal dom (BitVec n)) where
  hShiftRight a b := (· >>> ·) <$> Signal.pure a <*> b

-- Boolean operator overloading for Signal Bool
-- Enables: a &&& b, a ||| b, a ^^^ b, ~~~a

instance : HAnd (Signal dom Bool) (Signal dom Bool) (Signal dom Bool) where
  hAnd a b := (· && ·) <$> a <*> b

instance : HOr (Signal dom Bool) (Signal dom Bool) (Signal dom Bool) where
  hOr a b := (· || ·) <$> a <*> b

instance : HXor (Signal dom Bool) (Signal dom Bool) (Signal dom Bool) where
  hXor a b := (xor · ·) <$> a <*> b

instance : Complement (Signal dom Bool) where
  complement a := (fun x => !x) <$> a

instance : Complement (Signal dom (BitVec n)) where
  complement a := (fun x => ~~~x) <$> a

-- Shift operators for Signal (BitVec n)
-- Enables: a <<< b, a >>> b

instance : HShiftLeft (Signal dom (BitVec n)) (Signal dom (BitVec n)) (Signal dom (BitVec n)) where
  hShiftLeft a b := (· <<< ·) <$> a <*> b

instance : HShiftRight (Signal dom (BitVec n)) (Signal dom (BitVec n)) (Signal dom (BitVec n)) where
  hShiftRight a b := (· >>> ·) <$> a <*> b

-- Comparison operators for Signal (BitVec n)
-- Return Signal dom Bool

/-- Unsigned less-than: `a <ₛ b` on signals. -/
def Signal.lt [LT α] [DecidableRel (α := α) (· < ·)] (a b : Signal dom α) : Signal dom Bool :=
  (fun x y => decide (x < y)) <$> a <*> b

/-- Unsigned less-or-equal: `a ≤ₛ b` on signals. -/
def Signal.le [LE α] [DecidableRel (α := α) (· ≤ ·)] (a b : Signal dom α) : Signal dom Bool :=
  (fun x y => decide (x ≤ y)) <$> a <*> b

-- Signed/unsigned comparison for Signal (BitVec n)

/-- Signed less-than on BitVec signals. -/
def Signal.slt (a b : Signal dom (BitVec n)) : Signal dom Bool :=
  (BitVec.slt · ·) <$> a <*> b

/-- Unsigned less-than on BitVec signals. -/
def Signal.ult (a b : Signal dom (BitVec n)) : Signal dom Bool :=
  (BitVec.ult · ·) <$> a <*> b

/-- Signed less-or-equal on BitVec signals. -/
def Signal.sle (a b : Signal dom (BitVec n)) : Signal dom Bool :=
  (BitVec.sle · ·) <$> a <*> b

/-- Unsigned less-or-equal on BitVec signals. -/
def Signal.ule (a b : Signal dom (BitVec n)) : Signal dom Bool :=
  (BitVec.ule · ·) <$> a <*> b

/-- Arithmetic shift right on BitVec signals. -/
def Signal.ashr (a b : Signal dom (BitVec n)) : Signal dom (BitVec n) :=
  (fun x y => BitVec.sshiftRight x y.toNat) <$> a <*> b

-- Mixed constant variants for slt/ult/ashr
def Signal.sltC (a : Signal dom (BitVec n)) (b : BitVec n) : Signal dom Bool :=
  (fun x => BitVec.slt x b) <$> a
def Signal.ultC (a : Signal dom (BitVec n)) (b : BitVec n) : Signal dom Bool :=
  (fun x => BitVec.ult x b) <$> a
def Signal.ashrC (a : Signal dom (BitVec n)) (b : BitVec n) : Signal dom (BitVec n) :=
  (fun x => BitVec.sshiftRight x b.toNat) <$> a

-- Negation for Signal (BitVec n)

instance : Neg (Signal dom (BitVec n)) where
  neg a := (fun x => -x) <$> a

-- Hardware equality operator
-- Expands to (· == ·) <$> a <*> b, which the synthesis compiler recognizes

/-- Hardware equality: `a === b` compares two signals element-wise each cycle. -/
def Signal.beq [BEq α] (a b : Signal dom α) : Signal dom Bool :=
  (· == ·) <$> a <*> b

scoped infix:50 " === " => Signal.beq

/-- Constant signal with explicit domain binding.
    Use instead of `Signal.pure` when the domain can't be inferred:
    `let rnd := Signal.lit dom 32#16` instead of `let rnd := Signal.pure 32#16` -/
abbrev Signal.lit (dom : DomainConfig) (x : α) : Signal dom α := Signal.pure x

-- Implicit constant lifting (scoped to avoid global instance pollution)

scoped instance {n : Nat} : Coe (BitVec n) (Signal dom (BitVec n)) where
  coe x := Signal.pure x

scoped instance : Coe Bool (Signal dom Bool) where
  coe x := Signal.pure x

-- Additional combinators

namespace Signal

variable {dom : DomainConfig} {α β : Type u}

/-- Lift a binary operation to signals (combinational logic) -/
def lift2 (f : α → β → γ) (sa : Signal dom α) (sb : Signal dom β) : Signal dom γ :=
  f <$> sa <*> sb

/-- Delay a signal by n cycles, filling with initial value -/
def delay (n : Nat) (init : α) (s : Signal dom α) : Signal dom α :=
  ⟨fun t => if t < n then init else s.val (t - n)⟩

/-- Create a signal that counts up from 0 -/
partial def counter : Signal dom Nat :=
  let rec cnt := register 0 (cnt.map (· + 1))
  cnt

/-- Mux (multiplexer): select between two signals based on condition -/
def mux (cond : Signal dom Bool) (thenSig : Signal dom α) (elseSig : Signal dom α) : Signal dom α :=
  ⟨fun t => if cond.val t then thenSig.val t else elseSig.val t⟩

/--
  Synchronous memory primitive (RAM/BRAM).

  Creates a memory with registered read (1-cycle latency).
  Writes occur on the clock edge when writeEnable is true.

  Parameters:
  - addrWidth: Address width (memory size = 2^addrWidth)
  - dataWidth: Data width (width of each memory word)
  - writeAddr: Write address signal
  - writeData: Write data signal
  - writeEnable: Write enable signal (write occurs when true)
  - readAddr: Read address signal

  Returns: Read data signal (registered, 1-cycle latency)

  Behavior:
  - At time t, if writeEnable.atTime t is true:
      memory[writeAddr.atTime t] := writeData.atTime t
  - readData.atTime (t+1) = memory[readAddr.atTime t]

  Example:
    ```lean
    -- 256-byte memory (8-bit address, 8-bit data)
    let readData := Signal.memory 8 8 writeAddr writeData writeEnable readAddr
    ```
-/
-- Memoized memory implementation: uses a flat Array (size 2^addrWidth) to cache
-- memory state incrementally. Writes are applied sequentially; reads are O(1).
-- Falls back to the recursive O(t) implementation for addrWidth > 20.
-- HashMap-backed sparse memory for large address spaces (addrWidth > 20).
-- Uses a HashMap instead of a dense Array to avoid O(2^addrWidth) initialization.
-- Only stores entries that have been written, so memory usage is proportional
-- to the number of unique addresses written, not the address space size.
private unsafe def memorySparseImpl {addrWidth dataWidth : Nat}
    (writeAddr : Signal dom (BitVec addrWidth))
    (writeData : Signal dom (BitVec dataWidth))
    (writeEnable : Signal dom Bool)
    (readAddr : Signal dom (BitVec addrWidth))
    : Signal dom (BitVec dataWidth) :=
  match unsafeIO (do
    let mapRef ← IO.mkRef (Std.HashMap.emptyWithCapacity : Std.HashMap Nat (BitVec dataWidth))
    let stepRef ← IO.mkRef (0 : Nat)
    let processAndRead (t : Nat) : IO (BitVec dataWidth) := do
      if t == 0 then return 0#dataWidth
      let mut step ← stepRef.get
      while step + 1 < t do
        let we := writeEnable.val step
        let waddr := (writeAddr.val step).toNat
        let wdata := writeData.val step
        if we then
          let m ← mapRef.get
          mapRef.set (m.insert waddr wdata)
        step := step + 1
      stepRef.set step
      let raddr := (readAddr.val (t - 1)).toNat
      let m ← mapRef.get
      return m.getD raddr (0#dataWidth)
    return (⟨fun t =>
      match unsafeIO (processAndRead t) with
      | .ok v => v
      | .error _ => 0#dataWidth
    ⟩ : Signal dom (BitVec dataWidth))
  ) with
  | .ok sig => sig
  | .error _ => ⟨fun _ => 0#dataWidth⟩

private unsafe def memoryImpl {addrWidth dataWidth : Nat}
    (writeAddr : Signal dom (BitVec addrWidth))
    (writeData : Signal dom (BitVec dataWidth))
    (writeEnable : Signal dom Bool)
    (readAddr : Signal dom (BitVec addrWidth))
    : Signal dom (BitVec dataWidth) :=
  if addrWidth > 20 then
    memorySparseImpl writeAddr writeData writeEnable readAddr
  else
    let size := 2 ^ addrWidth
    match unsafeIO (do
      let arrRef ← IO.mkRef (Array.replicate size (0#dataWidth))
      let stepRef ← IO.mkRef (0 : Nat)
      -- Process writes and read in a single IO action so the result is used
      -- and the compiler cannot DCE the write operations.
      -- IMPORTANT: Never hold a `take`d array while evaluating signals (.val).
      -- Signal evaluation can re-enter this function at a different timestep,
      -- causing a double-take on arrRef → segfault (Lean's take leaves a dummy).
      -- Fix: evaluate signals first, then briefly take/mutate/set.
      let processAndRead (t : Nat) : IO (BitVec dataWidth) := do
        if t == 0 then return 0#dataWidth
        let mut step ← stepRef.get
        while step + 1 < t do
          -- Evaluate signals BEFORE touching the array ref
          -- through the IO barrier, so the compiler cannot move an evaluation past
          -- the `take` below (Lean 4.36 sank the pure `let`s into the branch)
          let we ← evalSignalAt writeEnable.val step
          let waddr := (← evalSignalAt writeAddr.val step).toNat
          let wdata ← evalSignalAt writeData.val step
          if we && waddr < size then
            -- Briefly take, mutate in-place (rc=1), set back
            let arr ← arrRef.take
            arrRef.set (arr.set! waddr wdata)
          step := step + 1
        stepRef.set step
        -- Evaluate read address first
        let raddrV ← evalSignalAt readAddr.val (t - 1)
        let raddr := raddrV.toNat
        -- Briefly take to read
        let arr ← arrRef.take
        let result := if raddr < arr.size then arr[raddr]! else 0#dataWidth
        arrRef.set arr
        return result
      return (⟨fun t =>
        match unsafeIO (processAndRead t) with
        | .ok v => v
        | .error _ => 0#dataWidth
      ⟩ : Signal dom (BitVec dataWidth))
    ) with
    | .ok sig => sig
    | .error _ => ⟨fun _ => 0#dataWidth⟩

/-- Memory contents after the writes of cycles `< t`, starting from
    `init`: the pure specification shared by `memory`,
    `memoryComboRead` and `memoryWithInit`.  At cycle `n` the write port
    (`writeEnable`/`writeAddr`/`writeData` sampled at `n`) updates one
    word; everything else carries over.  This is what the `implemented_by`
    array/HashMap implementations compute (and what the IR semantics'
    `MEnv` / the Verilog `always_ff` describe), stated without `IO`. -/
def memState {addrWidth dataWidth : Nat}
    (init : BitVec addrWidth → BitVec dataWidth)
    (writeAddr : Signal dom (BitVec addrWidth))
    (writeData : Signal dom (BitVec dataWidth))
    (writeEnable : Signal dom Bool) :
    Nat → BitVec addrWidth → BitVec dataWidth
  | 0 => init
  | n + 1 => fun addr =>
    if writeEnable.val n && addr == writeAddr.val n then writeData.val n
    else memState init writeAddr writeData writeEnable n addr

/-- Logically: registered (read-old) read.  `(memory …).val (n+1)` is the
    word at `readAddr.val n` of the contents after the writes of cycles
    `< n` — the write of cycle `n` itself is not yet visible, exactly as
    the `always_ff` nonblocking read and the IR's `syncReadLatches`.
    `.val 0 = 0`.  Executed via the array-backed `memoryImpl`. -/
@[implemented_by memoryImpl]
def memory {addrWidth dataWidth : Nat}
    (writeAddr : Signal dom (BitVec addrWidth))
    (writeData : Signal dom (BitVec dataWidth))
    (writeEnable : Signal dom Bool)
    (readAddr : Signal dom (BitVec addrWidth))
    : Signal dom (BitVec dataWidth) :=
  ⟨fun t => match t with
    | 0 => 0#dataWidth
    | n + 1 => memState (fun _ => 0#dataWidth) writeAddr writeData writeEnable n
        (readAddr.val n)⟩

theorem memory_val_zero {addrWidth dataWidth : Nat}
    (wa : Signal dom (BitVec addrWidth)) (wd : Signal dom (BitVec dataWidth))
    (we : Signal dom Bool) (ra : Signal dom (BitVec addrWidth)) :
    (memory wa wd we ra).val 0 = 0#dataWidth := rfl

theorem memory_val_succ {addrWidth dataWidth : Nat}
    (wa : Signal dom (BitVec addrWidth)) (wd : Signal dom (BitVec dataWidth))
    (we : Signal dom Bool) (ra : Signal dom (BitVec addrWidth)) (n : Nat) :
    (memory wa wd we ra).val (n + 1)
      = memState (fun _ => 0#dataWidth) wa wd we n (ra.val n) := rfl

theorem memState_zero {addrWidth dataWidth : Nat}
    (init : BitVec addrWidth → BitVec dataWidth)
    (wa : Signal dom (BitVec addrWidth)) (wd : Signal dom (BitVec dataWidth))
    (we : Signal dom Bool) :
    memState init wa wd we 0 = init := rfl

theorem memState_succ {addrWidth dataWidth : Nat}
    (init : BitVec addrWidth → BitVec dataWidth)
    (wa : Signal dom (BitVec addrWidth)) (wd : Signal dom (BitVec dataWidth))
    (we : Signal dom Bool) (n : Nat) (addr : BitVec addrWidth) :
    memState init wa wd we (n + 1) addr
      = if we.val n && addr == wa.val n then wd.val n
        else memState init wa wd we n addr := rfl

/--
  Memory with combinational (same-cycle) reads.

  Unlike `memory` which has 1-cycle read latency (reads `readAddr` from the
  previous cycle), `memoryComboRead` reads `readAddr` from the current cycle.
  Writes from previous cycles (0..t-1) are visible; the write at cycle t is not.

  Use this for register files where reads must be combinational.
  NOT synthesizable — use `memory` for synthesis targets.
-/
-- HashMap-backed sparse memory with combinational (same-cycle) reads.
-- For large address spaces (addrWidth > 20) where a flat Array would be too large.
-- Writes from cycles 0..t-1 are applied, then readAddr at cycle t is looked up.
private unsafe def memoryComboReadSparseImpl {addrWidth dataWidth : Nat}
    (writeAddr : Signal dom (BitVec addrWidth))
    (writeData : Signal dom (BitVec dataWidth))
    (writeEnable : Signal dom Bool)
    (readAddr : Signal dom (BitVec addrWidth))
    : Signal dom (BitVec dataWidth) :=
  match unsafeIO (do
    let mapRef ← IO.mkRef (Std.HashMap.emptyWithCapacity : Std.HashMap Nat (BitVec dataWidth))
    let stepRef ← IO.mkRef (0 : Nat)
    let processAndRead (t : Nat) : IO (BitVec dataWidth) := do
      let mut step ← stepRef.get
      while step < t do
        let we := writeEnable.val step
        let waddr := (writeAddr.val step).toNat
        let wdata := writeData.val step
        if we then
          let m ← mapRef.get
          mapRef.set (m.insert waddr wdata)
        step := step + 1
      stepRef.set step
      let raddr := (readAddr.val t).toNat
      let m ← mapRef.get
      return m.getD raddr (0#dataWidth)
    return (⟨fun t =>
      match unsafeIO (processAndRead t) with
      | .ok v => v
      | .error _ => 0#dataWidth
    ⟩ : Signal dom (BitVec dataWidth))
  ) with
  | .ok sig => sig
  | .error _ => ⟨fun _ => 0#dataWidth⟩

private unsafe def memoryComboReadImpl {addrWidth dataWidth : Nat}
    (writeAddr : Signal dom (BitVec addrWidth))
    (writeData : Signal dom (BitVec dataWidth))
    (writeEnable : Signal dom Bool)
    (readAddr : Signal dom (BitVec addrWidth))
    : Signal dom (BitVec dataWidth) :=
  if addrWidth > 20 then
    memoryComboReadSparseImpl writeAddr writeData writeEnable readAddr
  else
    let size := 2 ^ addrWidth
    match unsafeIO (do
      let arrRef ← IO.mkRef (Array.replicate size (0#dataWidth))
      let stepRef ← IO.mkRef (0 : Nat)
      -- IMPORTANT: Never hold a `take`d array while evaluating signals (.val).
      -- Signal evaluation can re-enter this function at a different timestep,
      -- causing a double-take on arrRef → segfault (Lean's take leaves a dummy).
      -- Fix: evaluate signals first, then briefly take/mutate/set.
      let processAndRead (t : Nat) : IO (BitVec dataWidth) := do
        let mut step ← stepRef.get
        -- Process writes from step 0..t-1
        while step < t do
          -- Evaluate signals BEFORE touching the array ref
          -- through the IO barrier, so the compiler cannot move an evaluation past
          -- the `take` below (Lean 4.36 sank the pure `let`s into the branch)
          let we ← evalSignalAt writeEnable.val step
          let waddr := (← evalSignalAt writeAddr.val step).toNat
          let wdata ← evalSignalAt writeData.val step
          if we && waddr < size then
            -- Briefly take, mutate in-place (rc=1), set back
            let arr ← arrRef.take
            arrRef.set (arr.set! waddr wdata)
          step := step + 1
        stepRef.set step
        -- Evaluate read address BEFORE taking array
        let raddr := (← evalSignalAt readAddr.val t).toNat
        -- Briefly take to read
        let arr ← arrRef.take
        let result := if raddr < arr.size then arr[raddr]! else 0#dataWidth
        arrRef.set arr
        return result
      return (⟨fun t =>
        match unsafeIO (processAndRead t) with
        | .ok v => v
        | .error _ => 0#dataWidth
      ⟩ : Signal dom (BitVec dataWidth))
    ) with
    | .ok sig => sig
    | .error _ => ⟨fun _ => 0#dataWidth⟩

/-- Logically: combinational read of the contents after the writes of
    cycles `< t`, at `readAddr.val t` (the write of cycle `t` is not
    visible).  Executed via `memoryComboReadImpl`. -/
@[implemented_by memoryComboReadImpl]
def memoryComboRead {addrWidth dataWidth : Nat}
    (writeAddr : Signal dom (BitVec addrWidth))
    (writeData : Signal dom (BitVec dataWidth))
    (writeEnable : Signal dom Bool)
    (readAddr : Signal dom (BitVec addrWidth))
    : Signal dom (BitVec dataWidth) :=
  ⟨fun t => memState (fun _ => 0#dataWidth) writeAddr writeData writeEnable t
      (readAddr.val t)⟩

theorem memoryComboRead_val {addrWidth dataWidth : Nat}
    (wa : Signal dom (BitVec addrWidth)) (wd : Signal dom (BitVec dataWidth))
    (we : Signal dom Bool) (ra : Signal dom (BitVec addrWidth)) (t : Nat) :
    (memoryComboRead wa wd we ra).val t
      = memState (fun _ => 0#dataWidth) wa wd we t (ra.val t) := rfl

/--
  Synchronous memory with initial contents (RAM/BRAM).

  Like `memory`, but starts with pre-loaded data instead of all zeros.
  Synthesizable: generates Verilog `initial $readmemh(...)` or inline
  `initial begin mem[0]=...; end` blocks.

  Parameters:
  - initData: Initial memory contents as a function from address to data
  - writeAddr: Write address signal
  - writeData: Write data signal
  - writeEnable: Write enable signal
  - readAddr: Read address signal

  Returns: Read data signal (registered, 1-cycle latency)
-/
private unsafe def memoryWithInitImpl {addrWidth dataWidth : Nat}
    (initData : BitVec addrWidth → BitVec dataWidth)
    (writeAddr : Signal dom (BitVec addrWidth))
    (writeData : Signal dom (BitVec dataWidth))
    (writeEnable : Signal dom Bool)
    (readAddr : Signal dom (BitVec addrWidth))
    : Signal dom (BitVec dataWidth) :=
  if addrWidth > 20 then
    -- Fallback: recursive implementation for huge address spaces
    let rec memState (t : Nat) : BitVec addrWidth → BitVec dataWidth :=
      match t with
      | 0 => initData
      | n + 1 =>
        let prevMem := memState n
        fun addr =>
          if writeEnable.val n && addr == writeAddr.val n then
            writeData.val n
          else
            prevMem addr
    ⟨fun t =>
      match t with
      | 0 => initData (readAddr.val 0)
      | n + 1 => memState n (readAddr.val n)⟩
  else
    let size := 2 ^ addrWidth
    -- Initialize array from initData
    let initArr := Array.ofFn (n := size) fun (i : Fin size) =>
      initData (BitVec.ofNat addrWidth i.val)
    match unsafeIO (do
      let arrRef ← IO.mkRef initArr
      let stepRef ← IO.mkRef (0 : Nat)
      -- IMPORTANT: Never hold a `take`d array while evaluating signals (.val).
      -- Signal evaluation can re-enter this function at a different timestep,
      -- causing a double-take on arrRef → segfault (Lean's take leaves a dummy).
      -- Fix: evaluate signals first, then briefly take/mutate/set.
      let processAndRead (t : Nat) : IO (BitVec dataWidth) := do
        if t == 0 then return initData (readAddr.val 0)
        let mut step ← stepRef.get
        while step + 1 < t do
          -- Evaluate signals BEFORE touching the array ref
          -- through the IO barrier, so the compiler cannot move an evaluation past
          -- the `take` below (Lean 4.36 sank the pure `let`s into the branch)
          let we ← evalSignalAt writeEnable.val step
          let waddr := (← evalSignalAt writeAddr.val step).toNat
          let wdata ← evalSignalAt writeData.val step
          if we && waddr < size then
            -- Briefly take, mutate in-place (rc=1), set back
            let arr ← arrRef.take
            arrRef.set (arr.set! waddr wdata)
          step := step + 1
        stepRef.set step
        -- Evaluate read address first
        let raddrV ← evalSignalAt readAddr.val (t - 1)
        let raddr := raddrV.toNat
        -- Briefly take to read
        let arr ← arrRef.take
        let result := if raddr < arr.size then arr[raddr]! else initData raddrV
        arrRef.set arr
        return result
      return (⟨fun t =>
        match unsafeIO (processAndRead t) with
        | .ok v => v
        | .error _ => initData (readAddr.val 0)
      ⟩ : Signal dom (BitVec dataWidth))
    ) with
    | .ok sig => sig
    | .error _ => ⟨fun _ => initData (readAddr.val 0)⟩

/-- Logically: `memory` starting from `initData` (`.val 0` reads the
    initial contents at `readAddr.val 0`, matching the implementation).
    Executed via `memoryWithInitImpl`. -/
@[implemented_by memoryWithInitImpl]
def memoryWithInit {addrWidth dataWidth : Nat}
    (initData : BitVec addrWidth → BitVec dataWidth)
    (writeAddr : Signal dom (BitVec addrWidth))
    (writeData : Signal dom (BitVec dataWidth))
    (writeEnable : Signal dom Bool)
    (readAddr : Signal dom (BitVec addrWidth))
    : Signal dom (BitVec dataWidth) :=
  ⟨fun t => match t with
    | 0 => initData (readAddr.val 0)
    | n + 1 => memState initData writeAddr writeData writeEnable n (readAddr.val n)⟩

theorem memoryWithInit_val_succ {addrWidth dataWidth : Nat}
    (initData : BitVec addrWidth → BitVec dataWidth)
    (wa : Signal dom (BitVec addrWidth)) (wd : Signal dom (BitVec dataWidth))
    (we : Signal dom Bool) (ra : Signal dom (BitVec addrWidth)) (n : Nat) :
    (memoryWithInit initData wa wd we ra).val (n + 1)
      = memState initData wa wd we n (ra.val n) := rfl

-- Fixed-point combinator for feedback loops.
-- Uses memoized evaluation via C FFI barriers (cacheGet/evalSignalAt)
-- to prevent stack overflow during simulation. The pure `Signal dom α`
-- signature is preserved via `unsafeIO` in the returned signal.
--
-- ─── Sim-speed caveat (`BitVec n` for n > 64) ─────────────────────
-- Lean 4.28 stored `BitVec n` as a Nat under the hood, so every
-- `>>>`, `<<<`, `&&&`, `^^^`, `==` allocates a fresh Nat object
-- and goes through GMP-style multi-precision arithmetic.  For
-- `BitVec 128` this costs ~1ms per primitive op, and a typical
-- HW engine cycle invokes ~20 ops, giving ~20ms per cycle for
-- 128-bit-wide designs.  Concretely:
--
--   * 32-bit-wide SHA-256 HW engine (19 reg + 64-way kMux + 512-bit
--     wBuf, run for 70 cycles) — 3.8 s total.  Fast.
--   * 128-bit GHASH gmulHW (single Signal.loop, 5 regs) —
--     ~0ms/cycle up to t≈500 (cache pre-warmed), then ~360ms/cycle
--     for fresh fills.
--   * 128-bit ghashFullHW (nested gmulHW inside an outer FSM) —
--     ~60 s for a single `result.val 131` sample (one block × 130
--     inner cycles).
--
-- This is a Lean Nat representation cost, not a Sparkle DSL bug,
-- and does NOT affect production paths:
--   * `#synthesizeVerilog` (the synth elaborator) does NOT execute
--     any of this code at all — it walks IR types.
--   * `#verify_fpga` / `#verify_cost` likewise stay in IR-space.
--   * Pure-data crypto references (e.g. SHA256, AES, GHASH.gmul)
--     loop over BitVec at the data level, not the Signal level —
--     they're fine because they use plain Nat ops without the
--     extra Signal-Layer overhead.
--
-- If sim speed for wide-BitVec HW becomes a problem in practice,
-- options (none yet attempted):
--   (a) Add `@[extern]` C primitives for BitVec128 shift/xor/eq
--       and let `Signal.map (· ^^^ ·)` inline through them.
--   (b) Represent `Signal dom (BitVec n)` for n ≤ 128 internally
--       as `Signal dom (UInt64 × UInt64)` with explicit conversion
--       at observe time.
--   (c) Use Verilog/iverilog through `#writeVerilogDesign` for
--       cycle-accurate sim of large designs (already supported).
-- Sticking with (c) by default — Sparkle's HW DSL value is in
-- synthesis + formal verify, not native-Lean cycle-by-cycle sim
-- for huge designs.
-- ──────────────────────────────────────────────────────────────────
private unsafe def loopImpl {dom : DomainConfig} {α : Type} [Inhabited α]
    (f : Signal dom α → Signal dom α) : Signal dom α :=
  match unsafeIO (loopMemoCore f) with
  | .ok sig => sig
  | .error _ => default
where
  loopMemoCore (f : Signal dom α → Signal dom α) : IO (Signal dom α) := do
    let cacheRef ← IO.mkRef (#[] : Array α)
    let cacheSizeRef ← IO.mkRef (0 : Nat)
    -- cacheGet is an @[extern] C function: reads cacheRef[t] entirely in C.
    -- The Lean compiler cannot hoist this because cacheGet is opaque and
    -- genuinely depends on t. Without this, LICM hoists unsafeIO cacheRef.get
    -- out of the lambda, caching a stale empty array forever.
    let result : Signal dom α := ⟨fun t => cacheGet cacheRef t default⟩
    -- Memoize the body output (`f result`) internally so that any
    -- duplicated subtrees in the body (typically the `bundle2 /
    -- Signal.map Prod.fst / Signal.map Prod.snd` chain produced by
    -- runCircuitH for N register slots) evaluate each underlying
    -- signal at most once per cycle, instead of O(2^N) times.
    --
    -- Previously this O(2^N) blow-up was patched in CircuitMonad
    -- via explicit `Signal.memoize live` / `Signal.memoize (b' liveCached)`
    -- wraps (Compiler C2 fix).  Folding that wrap into `loop`'s
    -- own implementation keeps the runtime benefit while removing
    -- the `Signal.memoize` term from the user-visible expression
    -- tree — the synth elaborator no longer has to special-case
    -- memoize wrappers, and FSM-shaped circuits that nest Signal.loop
    -- (memcachedServer + kvHw) no longer trigger the inline-and-
    -- translate cycle that the explicit memoize chain caused.
    let innerCacheRef ← IO.mkRef (#[] : Array α)
    let innerSizeRef ← IO.mkRef (0 : Nat)
    let inner := f result
    let innerMemo : Signal dom α := ⟨fun t =>
      match unsafeIO (do
        let sz ← innerSizeRef.get
        if t < sz then
          let arr ← innerCacheRef.get
          return if h : t < arr.size then arr[t] else default
        else
          for i in [sz:t + 1] do
            let v ← evalSignalAt inner.val i
            let arr ← innerCacheRef.swap #[]
            innerCacheRef.set (arr.push v)
          innerSizeRef.set (t + 1)
          let arr ← innerCacheRef.get
          return if h : t < arr.size then arr[t] else default) with
      | .ok v => v
      | .error _ => default⟩
    -- evalAt: populate cache sequentially up to t, return value at t.
    -- Each innerMemo.val i reads result.val (i-1) which is a cache hit
    -- (already pushed).
    let evalAt (t : Nat) : IO α := do
      let sz ← cacheSizeRef.get
      if t < sz then
        let arr ← cacheRef.get
        return if h : t < arr.size then arr[t] else default
      else
        for i in [sz:t + 1] do
          -- evalSignalAt forces evaluation BEFORE the swap.
          -- Without it, the compiler reorders `innerMemo.val i` (pure) after
          -- `cacheRef.swap #[]` (IO), emptying the cache during evaluation.
          let v ← evalSignalAt innerMemo.val i
          -- swap out (rc=1), push in-place, set back
          let arr ← cacheRef.swap #[]
          cacheRef.set (arr.push v)
        cacheSizeRef.set (t + 1)
        let arr ← cacheRef.get
        return if h : t < arr.size then arr[t] else default
    return ⟨fun t =>
      match unsafeIO (evalAt t) with
      | .ok v => v
      | .error _ => default⟩

/-- The pure fixpoint value of a feedback loop, computed by strong
    recursion on the time index.

    To compute the value at time `t`, we apply the loop body `f` to a
    signal that recursively supplies the already-computed values for
    every earlier cycle `i < t` and `default` at `t` and beyond.  For a
    *strictly causal* `f` (every feedback path runs through a
    `Signal.register`, so the output at `t` reads only inputs strictly
    before `t`), the `default` placeholder at `≥ t` is never observed,
    so this is exactly the loop's fixpoint — see `loop_unfold` in
    `Sparkle/Verification/LoopProps.lean`, now a *theorem* rather than
    an axiom.

    The `if i < t` guard makes the recursion well-founded (`t`
    strictly decreases), so this is a total, axiom-free definition.

    Runtime note: this naive form recomputes the `< t` prefix on every
    cycle (O(t) work per cycle → O(n²) for an n-cycle sim).  The
    `@[implemented_by loopImpl]` on `loop` below swaps in the
    memoizing `loopImpl` for *execution*, keeping O(n); the pure
    `loopGo`/`loop` definitions are what the kernel and the proofs
    see. -/
def loopGo {dom : DomainConfig} {α : Type} [Inhabited α]
    (f : Signal dom α → Signal dom α) (t : Nat) : α :=
  (f ⟨fun i => if i < t then loopGo f i else default⟩).val t
termination_by t

/-- Fixed-point combinator for feedback loops.

    Logically this is the pure `loopGo` fixpoint (no axiom, no
    `opaque`, no `unsafe`).  For *execution* it is compiled to the
    memoizing `loopImpl` via `@[implemented_by]`, which keeps
    cycle-by-cycle simulation at O(n) instead of the O(n²) the naive
    `loopGo` would cost. -/
@[implemented_by loopImpl]
def loop {dom : DomainConfig} {α : Type} [Inhabited α]
    (f : Signal dom α → Signal dom α) : Signal dom α :=
  ⟨loopGo f⟩

/-- `loopGo`'s defining equation, exposed for proofs. -/
theorem loopGo_eq {dom : DomainConfig} {α : Type} [Inhabited α]
    (f : Signal dom α → Signal dom α) (t : Nat) :
    loopGo f t = (f ⟨fun i => if i < t then loopGo f i else default⟩).val t := by
  rw [loopGo]

/-! ### Loop view of a memory

`memState` is the trace of a `Signal.loop` over the contents, and a
registered memory is a register over that loop read at the read
address.  To the certification bridge a memory inside a `circuit do`
body is therefore a NESTED LOOP whose state is the contents array — the
same shape as an instantiated sub-circuit. -/

/-- The contents recurrence as a loop body: at cycle `n+1` the write
    port sampled at `n` updates one word of the previous contents. -/
def memStep {addrWidth dataWidth : Nat}
    (init : BitVec addrWidth → BitVec dataWidth)
    (writeAddr : Signal dom (BitVec addrWidth))
    (writeData : Signal dom (BitVec dataWidth))
    (writeEnable : Signal dom Bool) :
    Signal dom (BitVec addrWidth → BitVec dataWidth) →
    Signal dom (BitVec addrWidth → BitVec dataWidth) :=
  fun live => ⟨fun t => match t with
    | 0 => init
    | n + 1 => fun addr =>
      if writeEnable.val n && addr == writeAddr.val n then writeData.val n
      else live.val n addr⟩

theorem memState_eq_loop {addrWidth dataWidth : Nat}
    (init : BitVec addrWidth → BitVec dataWidth)
    (wa : Signal dom (BitVec addrWidth)) (wd : Signal dom (BitVec dataWidth))
    (we : Signal dom Bool) (t : Nat) :
    memState init wa wd we t = (loop (memStep init wa wd we)).val t := by
  induction t with
  | zero =>
    show init = loopGo (memStep init wa wd we) 0
    rw [loopGo_eq]
    rfl
  | succ n ih =>
    show (fun addr => if we.val n && addr == wa.val n then wd.val n
        else memState init wa wd we n addr)
      = loopGo (memStep init wa wd we) (n + 1)
    rw [loopGo_eq]
    funext addr
    show _ = (if we.val n && addr == wa.val n then wd.val n
        else (if n < n + 1 then loopGo (memStep init wa wd we) n else default) addr)
    rw [if_pos (Nat.lt_succ_self n)]
    rw [ih]
    rfl

/-- A registered memory IS a register over the contents loop, read at
    the read address (a `Signal` equation, usable anywhere). -/
theorem memory_eq_register_loop {addrWidth dataWidth : Nat}
    (wa : Signal dom (BitVec addrWidth)) (wd : Signal dom (BitVec dataWidth))
    (we : Signal dom Bool) (ra : Signal dom (BitVec addrWidth)) :
    memory wa wd we ra
      = register 0#dataWidth
          ⟨fun t => (loop (memStep (fun _ => 0#dataWidth) wa wd we)).val t (ra.val t)⟩ := by
  unfold memory register
  congr 1
  funext t
  cases t with
  | zero => rfl
  | succ n =>
    show memState (fun _ => 0#dataWidth) wa wd we n (ra.val n) = _
    rw [memState_eq_loop]

/-- A combinational-read memory IS the contents loop read at the read
    address, same cycle (the bridge form of `memoryComboRead`). -/
theorem memoryComboRead_eq_loop {addrWidth dataWidth : Nat}
    (wa : Signal dom (BitVec addrWidth)) (wd : Signal dom (BitVec dataWidth))
    (we : Signal dom Bool) (ra : Signal dom (BitVec addrWidth)) :
    memoryComboRead wa wd we ra
      = ⟨fun t => (loop (memStep (fun _ => 0#dataWidth) wa wd we)).val t (ra.val t)⟩ := by
  unfold memoryComboRead
  congr 1
  funext t
  rw [memState_eq_loop]

/-- Any signal is the (constant-body) loop of itself — used to present a
    memory's read latch as a one-slot nested loop to the bridge. -/
theorem eq_loop_const {α : Type} [Inhabited α] (x : Signal dom α) :
    x = loop (fun _ => x) := by
  show x = ⟨loopGo (fun _ => x)⟩
  cases x with
  | mk v =>
    congr 1
    funext t
    rw [loopGo_eq]

/-- The bridge form of a registered memory: a one-slot loop (the latch,
    `Signal.register 0 …`) reading the contents loop at the read address. -/
theorem memory_eq_loops {addrWidth dataWidth : Nat}
    (wa : Signal dom (BitVec addrWidth)) (wd : Signal dom (BitVec dataWidth))
    (we : Signal dom Bool) (ra : Signal dom (BitVec addrWidth)) :
    memory wa wd we ra
      = loop (fun _ => register 0#dataWidth
          ⟨fun t => (loop (memStep (fun _ => 0#dataWidth) wa wd we)).val t (ra.val t)⟩) := by
  rw [memory_eq_register_loop]
  exact eq_loop_const _

theorem memoryWithInit_eq_register_loop {addrWidth dataWidth : Nat}
    (initData : BitVec addrWidth → BitVec dataWidth)
    (wa : Signal dom (BitVec addrWidth)) (wd : Signal dom (BitVec dataWidth))
    (we : Signal dom Bool) (ra : Signal dom (BitVec addrWidth)) :
    memoryWithInit initData wa wd we ra
      = register (initData (ra.val 0))
          ⟨fun t => (loop (memStep initData wa wd we)).val t (ra.val t)⟩ := by
  unfold memoryWithInit register
  congr 1
  funext t
  cases t with
  | zero => rfl
  | succ n =>
    show memState initData wa wd we n (ra.val n) = _
    rw [memState_eq_loop]

/-- Memoize an existing Signal so each `.val t` is computed
    at most once.  Same C-FFI cache trick as `loop`, but for
    a plain (non-fixpoint) Signal.  Used by `runCircuitH` to
    break the O(2^N) blow-up that happens when the per-cycle
    next-state Signal references `live` N times via deeply
    nested `bundle2` / `Signal.map` chains.

    Functionally identical to its argument; only the
    evaluation cost differs (cached after first hit per `t`). -/
private unsafe def memoizeImpl {dom : DomainConfig} {α : Type} [Inhabited α]
    (s : Signal dom α) : Signal dom α :=
  match unsafeIO (memoizeCore s) with
  | .ok sig => sig
  | .error _ => default
where
  memoizeCore (s : Signal dom α) : IO (Signal dom α) := do
    let cacheRef ← IO.mkRef (#[] : Array α)
    let cacheSizeRef ← IO.mkRef (0 : Nat)
    let evalAt (t : Nat) : IO α := do
      let sz ← cacheSizeRef.get
      if t < sz then
        let arr ← cacheRef.get
        return if h : t < arr.size then arr[t] else default
      else
        for i in [sz:t + 1] do
          let v ← evalSignalAt s.val i
          let arr ← cacheRef.swap #[]
          cacheRef.set (arr.push v)
        cacheSizeRef.set (t + 1)
        let arr ← cacheRef.get
        return if h : t < arr.size then arr[t] else default
    return ⟨fun t =>
      match unsafeIO (evalAt t) with
      | .ok v => v
      | .error _ => default⟩

@[implemented_by memoizeImpl]
opaque memoize {dom : DomainConfig} {α : Type} [Inhabited α]
    (s : Signal dom α) : Signal dom α

/--
  Memoized fixed-point combinator for feedback loops (IO variant).

  Identical semantics to `loop`, but returns `IO` explicitly.
  Kept for backward compatibility with existing simulation code.
  New code should prefer `Signal.loop` directly (or `circuit do`).
-/
private unsafe def loopMemoImpl {dom : DomainConfig} {α : Type} [Inhabited α]
    (f : Signal dom α → Signal dom α) : IO (Signal dom α) :=
  return loopImpl f

@[implemented_by loopMemoImpl]
opaque loopMemo {dom : DomainConfig} {α : Type} [Inhabited α] (f : Signal dom α → Signal dom α) : IO (Signal dom α)

/-- Chained conditional mux: priority-encoded multiplexer.
    `Signal.cond [(c1, v1), (c2, v2), ...] default` selects the first
    matching condition's value, falling back to `default`. -/
def cond (cases : List (Signal dom Bool × Signal dom α)) (default : Signal dom α) : Signal dom α :=
  cases.foldr (fun (c, v) acc => Signal.mux c v acc) default

end Signal

-- Hardware conditional macro (synthesis-compatible)
-- Defined after Signal.mux so ``Signal.mux`` resolves correctly.
-- Uses mkIdent to bypass macro hygiene (prevents _hyg suffixes that would
-- break the synthesis compiler's `name.endsWith ".mux"` check).

/-- Hardware switch: replaces deeply nested `Signal.mux` chains.
    Default value comes first, then condition/value pairs (first match wins):
    ```
    hw_cond fsmReg
      | startAndIdle  => (1#4 : Signal dom _)
      | stemDone      => (2#4 : Signal dom _)
    ```
    expands to `Signal.mux startAndIdle (1#4) (Signal.mux stemDone (2#4) fsmReg)` -/
scoped syntax "hw_cond" term ("|" term " => " term)* : term

macro_rules
  | `(hw_cond $default) => `($default)
  | `(hw_cond $default | $cond => $val $[| $conds => $vals]*) => do
    let rest ← `(hw_cond $default $[| $conds => $vals]*)
    let muxId := Lean.mkIdent ``Signal.mux
    `($muxId $cond $val $rest)

-- ============================================================================
-- BitVec Utilities for Signal DSL
-- ============================================================================

/-- Arithmetic shift right with BitVec shift amount.
    Wraps `BitVec.sshiftRight` (which takes Nat) so it can be used
    in the applicative Signal DSL pattern: `(ashr · ·) <$> a <*> b` -/
def ashr (a b : BitVec n) : BitVec n :=
  a.sshiftRight b.toNat

-- Notation and syntax sugar

/-- Bundle multiple signals for convenience -/
private unsafe def bundle2Impl {dom : DomainConfig} {α β : Type u}
    (a : Signal dom α) (b : Signal dom β) : Signal dom (α × β) :=
  ⟨fun t => (a.val t, b.val t)⟩

@[implemented_by bundle2Impl]
def bundle2 {dom : DomainConfig} {α β : Type u}
    (a : Signal dom α) (b : Signal dom β) : Signal dom (α × β) :=
  (·, ·) <$> a <*> b

private unsafe def bundle3Impl {dom : DomainConfig} {α β γ : Type u}
    (a : Signal dom α) (b : Signal dom β) (c : Signal dom γ) : Signal dom (α × β × γ) :=
  ⟨fun t => (a.val t, b.val t, c.val t)⟩

@[implemented_by bundle3Impl]
def bundle3 {dom : DomainConfig} {α β γ : Type u}
    (a : Signal dom α) (b : Signal dom β) (c : Signal dom γ) : Signal dom (α × β × γ) :=
  (·, ·, ·) <$> a <*> b <*> c

/-- Unbundle a signal of pairs.

⚠️  Returns a Lean-level tuple. Pattern-matching on the result
(`let (a, b) := unbundle2 signal`) silently breaks in synthesis because the
tuple is destructured at elaboration time. Use `Signal.fst` / `Signal.snd`
directly instead. This binding is kept only so legacy test files still
compile. -/
@[deprecated "Use `Signal.fst` and `Signal.snd` directly. Pattern-matching on `unbundle2` breaks in synthesis." (since := "2026-04-08")]
def unbundle2 {dom : DomainConfig} {α β : Type u}
    (s : Signal dom (α × β)) : Signal dom α × Signal dom β :=
  (s.map Prod.fst, s.map Prod.snd)

-- ============================================================================
-- Tuple Projection Methods (Readable alternatives to map Prod.fst/snd)
-- ============================================================================

/-- Project first element from a 2-tuple signal -/
private unsafe def fstImpl {dom : DomainConfig} {α β : Type u}
    (s : Signal dom (α × β)) : Signal dom α :=
  ⟨fun t => (s.val t).1⟩

@[implemented_by fstImpl]
def Signal.fst {dom : DomainConfig} {α β : Type u} (s : Signal dom (α × β)) : Signal dom α :=
  s.map Prod.fst

/-- Project second element from a 2-tuple signal -/
private unsafe def sndImpl {dom : DomainConfig} {α β : Type u}
    (s : Signal dom (α × β)) : Signal dom β :=
  ⟨fun t => (s.val t).2⟩

@[implemented_by sndImpl]
def Signal.snd {dom : DomainConfig} {α β : Type u} (s : Signal dom (α × β)) : Signal dom β :=
  s.map Prod.snd

/-- Unbundle a 3-tuple signal.

⚠️  Same caveat as `unbundle2`: the returned Lean tuple cannot be pattern-matched
in synthesis code. Use `Signal.proj3_1 / proj3_2 / proj3_3` instead. -/
@[deprecated "Use `Signal.proj3_1`, `Signal.proj3_2`, `Signal.proj3_3` directly." (since := "2026-04-08")]
def unbundle3 {dom : DomainConfig} {α β γ : Type u}
    (s : Signal dom (α × β × γ)) : Signal dom α × Signal dom β × Signal dom γ :=
  (s.map (·.1), s.map (·.2.1), s.map (·.2.2))

/-- Project first element from a 3-tuple signal -/
def Signal.proj3_1 {dom : DomainConfig} {α β γ : Type u}
    (s : Signal dom (α × β × γ)) : Signal dom α :=
  s.map (·.1)

/-- Project second element from a 3-tuple signal -/
def Signal.proj3_2 {dom : DomainConfig} {α β γ : Type u}
    (s : Signal dom (α × β × γ)) : Signal dom β :=
  s.map (·.2.1)

/-- Project third element from a 3-tuple signal -/
def Signal.proj3_3 {dom : DomainConfig} {α β γ : Type u}
    (s : Signal dom (α × β × γ)) : Signal dom γ :=
  s.map (·.2.2)

/-- Unbundle a 4-tuple signal.

⚠️  Same caveat as `unbundle2`. Use `Signal.proj4_1..proj4_4` instead. -/
@[deprecated "Use `Signal.proj4_1..proj4_4` directly." (since := "2026-04-08")]
def unbundle4 {dom : DomainConfig} {α β γ δ : Type u}
    (s : Signal dom (α × β × γ × δ)) : Signal dom α × Signal dom β × Signal dom γ × Signal dom δ :=
  (s.map (·.1), s.map (·.2.1), s.map (·.2.2.1), s.map (·.2.2.2))

/-- Project first element from a 4-tuple signal -/
def Signal.proj4_1 {dom : DomainConfig} {α β γ δ : Type u}
    (s : Signal dom (α × β × γ × δ)) : Signal dom α :=
  s.map (·.1)

/-- Project second element from a 4-tuple signal -/
def Signal.proj4_2 {dom : DomainConfig} {α β γ δ : Type u}
    (s : Signal dom (α × β × γ × δ)) : Signal dom β :=
  s.map (·.2.1)

/-- Project third element from a 4-tuple signal -/
def Signal.proj4_3 {dom : DomainConfig} {α β γ δ : Type u}
    (s : Signal dom (α × β × γ × δ)) : Signal dom γ :=
  s.map (·.2.2.1)

/-- Project fourth element from a 4-tuple signal -/
def Signal.proj4_4 {dom : DomainConfig} {α β γ δ : Type u}
    (s : Signal dom (α × β × γ × δ)) : Signal dom δ :=
  s.map (·.2.2.2)

/-- Unbundle a 5-tuple signal -/
def unbundle5 {dom : DomainConfig} {α β γ δ ε : Type u}
    (s : Signal dom (α × β × γ × δ × ε)) : Signal dom α × Signal dom β × Signal dom γ × Signal dom δ × Signal dom ε :=
  (s.map (·.1), s.map (·.2.1), s.map (·.2.2.1), s.map (·.2.2.2.1), s.map (·.2.2.2.2))

/-- Unbundle a 6-tuple signal -/
def unbundle6 {dom : DomainConfig} {α β γ δ ε ζ : Type u}
    (s : Signal dom (α × β × γ × δ × ε × ζ)) : Signal dom α × Signal dom β × Signal dom γ × Signal dom δ × Signal dom ε × Signal dom ζ :=
  (s.map (·.1), s.map (·.2.1), s.map (·.2.2.1), s.map (·.2.2.2.1), s.map (·.2.2.2.2.1), s.map (·.2.2.2.2.2))

/-- Unbundle a 7-tuple signal -/
def unbundle7 {dom : DomainConfig} {α β γ δ ε ζ η : Type u}
    (s : Signal dom (α × β × γ × δ × ε × ζ × η)) : Signal dom α × Signal dom β × Signal dom γ × Signal dom δ × Signal dom ε × Signal dom ζ × Signal dom η :=
  (s.map (·.1), s.map (·.2.1), s.map (·.2.2.1), s.map (·.2.2.2.1), s.map (·.2.2.2.2.1), s.map (·.2.2.2.2.2.1), s.map (·.2.2.2.2.2.2))

/-- Unbundle an 8-tuple signal -/
def unbundle8 {dom : DomainConfig} {α β γ δ ε ζ η θ : Type u}
    (s : Signal dom (α × β × γ × δ × ε × ζ × η × θ)) : Signal dom α × Signal dom β × Signal dom γ × Signal dom δ × Signal dom ε × Signal dom ζ × Signal dom η × Signal dom θ :=
  (s.map (·.1), s.map (·.2.1), s.map (·.2.2.1), s.map (·.2.2.2.1), s.map (·.2.2.2.2.1), s.map (·.2.2.2.2.2.1), s.map (·.2.2.2.2.2.2.1), s.map (·.2.2.2.2.2.2.2))

-- ============================================================================
-- Tuple Macros for Signal.loop Pipeline Pattern
-- ============================================================================

/-- Project the i-th element (0-indexed) from a right-nested pair signal.
    `projN! state n i` extracts element `i` from `n`-element nested pair.

    Example (4-element tuple `(A × (B × (C × D)))`):
      `projN! s 4 0` → `Signal.fst s`              -- A
      `projN! s 4 1` → `Signal.fst (Signal.snd s)`  -- B
      `projN! s 4 2` → `Signal.fst (Signal.snd (Signal.snd s))`  -- C
      `projN! s 4 3` → `Signal.snd (Signal.snd (Signal.snd s))`  -- D (last uses snd) -/
syntax "projN!" term:max num num : term

macro_rules
  | `(projN! $s $n 0) => do
    if n.getNat == 1 then `($s)
    else `(Signal.fst $s)
  | `(projN! $s $n $i) => do
    let n' := n.getNat
    let i' := i.getNat
    if i' == n' - 1 then
      -- Last element: chain of Signal.snd
      let mut result ← `($s)
      for _ in [:i'] do
        result ← `(Signal.snd $result)
      return result
    else
      -- Middle element: Signal.fst after i chains of Signal.snd
      let mut result ← `($s)
      for _ in [:i'] do
        result ← `(Signal.snd $result)
      `(Signal.fst $result)

/-- Bundle a list of signals into a right-nested pair using `bundle2`.
    `bundleAll! [a, b, c, d]` → `bundle2 a (bundle2 b (bundle2 c d))`

    For a single element, returns that element directly. -/
syntax "bundleAll!" "[" term,+ "]" : term

macro_rules
  | `(bundleAll! [$a]) => `($a)
  | `(bundleAll! [$a, $b]) => `(bundle2 $a $b)
  | `(bundleAll! [$a, $bs,*]) => `(bundle2 $a (bundleAll! [$bs,*]))

-- ============================================================================
-- hw_let: Tuple Destructuring for Signal Pipeline Pattern
-- ============================================================================

/-- Destructure a 2-element right-nested pair signal into named bindings.
    `hw_let (a, b) := sig; body` expands to:
    `let a := Signal.fst sig; let b := Signal.snd sig; body` -/
macro "hw_let" "(" a:ident "," b:ident ")" " := " e:term ";" body:term : term =>
  `(let _hw_tmp := $e; let $a := Signal.fst _hw_tmp; let $b := Signal.snd _hw_tmp; $body)

/-- Destructure a 3-element right-nested pair signal `(A × (B × C))`. -/
macro "hw_let" "(" a:ident "," b:ident "," c:ident ")" " := " e:term ";" body:term : term =>
  `(let _hw_tmp := $e;
    let $a := Signal.fst _hw_tmp;
    let $b := Signal.fst (Signal.snd _hw_tmp);
    let $c := Signal.snd (Signal.snd _hw_tmp);
    $body)

/-- Destructure a 4-element right-nested pair signal `(A × (B × (C × D)))`. -/
macro "hw_let" "(" a:ident "," b:ident "," c:ident "," d:ident ")" " := " e:term ";" body:term : term =>
  `(let _hw_tmp := $e;
    let $a := Signal.fst _hw_tmp;
    let $b := Signal.fst (Signal.snd _hw_tmp);
    let $c := Signal.fst (Signal.snd (Signal.snd _hw_tmp));
    let $d := Signal.snd (Signal.snd (Signal.snd _hw_tmp));
    $body)

-- namespace BitVec

/-- Verilog-style slice: `bitsHL inst hi lo` ≡ `inst[hi,lo]`. -/
@[inline]
def bitsHL {w : Nat} (x : BitVec w) (hi lo : Nat) : BitVec (hi - lo + 1) :=
  x.extractLsb' lo (hi - lo + 1)

--syntax:max term noWs "[" term ":" term "]" : term
syntax:max term noWs "[" term "," term "]" : term

class HasBitSlice (α : Type) (β : outParam (Nat → Type)) where
  slice : α → (hi lo : Nat) → β (hi - lo + 1)

instance : HasBitSlice (BitVec w) BitVec where
  slice x hi lo := x.extractLsb' lo (hi - lo + 1)

instance {dom : DomainConfig} {w : Nat} :
    HasBitSlice (Signal dom (BitVec w)) (fun n => Signal dom (BitVec n)) where
  slice s hi lo := s.map (·.extractLsb' lo (hi - lo + 1))

macro_rules | `($s[$hi , $lo]) => `(HasBitSlice.slice $s $hi $lo)

-- equivalence between v[hi,lo] and extractLsb' lo (hi - lo + 1)
example {dom : DomainConfig} {w : Nat} (v : Signal dom (BitVec w)) (hi lo : Nat) :
    v[hi, lo] = v.map (BitVec.extractLsb' lo (hi - lo + 1) ·) := rfl


end Sparkle.Core.Signal
