/-
  Placement checks for the SDRAM / BSRAM memory map (hand written; the table itself is generated, see `Placement/Table.lean`).

  All checks are total Boolean functions over plain `Nat` lists so they can be run by `#eval`/`decide` and by the test executable.
  `accepts` is the single acceptance predicate: capacity, burst alignment, padding, non-empty, unique names, no overlap, BSRAM budget.
-/

namespace Sparkle.IP.BitNet.Placement

/-- One SDRAM tensor: byte address, allocated bytes (burst padded), payload bytes (without padding). -/
structure Entry where
  name : String
  addr : Nat
  bytes : Nat
  payload : Nat
  deriving Repr, BEq

/-- One small memory: depth x width bits, BSRAM blocks needed (0 = distributed RAM). -/
structure Mem where
  name : String
  depth : Nat
  width : Nat
  blocks : Nat
  deriving Repr, BEq

def Entry.stop (e : Entry) : Nat := e.addr + e.bytes

def inCapacity (cap : Nat) (es : List Entry) : Bool := es.all fun e => e.stop ≤ cap

/-- address and size are multiples of the burst; padding is smaller than one burst; payload is not larger than the allocation; non-empty. -/
def aligned (burst : Nat) (es : List Entry) : Bool :=
  es.all fun e => e.addr % burst == 0 && e.bytes % burst == 0 && e.payload ≤ e.bytes && e.bytes < e.payload + burst && 0 < e.bytes

/-- Pairwise disjoint (quadratic; used by the test executable). -/
def pairwiseDisjoint : List Entry → Bool
  | [] => true
  | e :: es => es.all (fun f => e.stop ≤ f.addr || f.stop ≤ e.addr) && pairwiseDisjoint es

/-- Sorted by address and disjoint (linear; used by `decide`). -/
def sortedDisjoint : List Entry → Bool
  | e :: f :: r => e.stop ≤ f.addr && sortedDisjoint (f :: r)
  | _ => true

def namesUnique : List Entry → Bool
  | [] => true
  | e :: es => es.all (fun f => e.name != f.name) && namesUnique es

def bsramTotal (ms : List Mem) : Nat := ms.foldl (fun a m => a + m.blocks) 0

/-- The single acceptance predicate (linear). -/
def accepts (cap burst blocksAvail : Nat) (es : List Entry) (ms : List Mem) : Bool :=
  inCapacity cap es && aligned burst es && sortedDisjoint es && namesUnique es && bsramTotal ms ≤ blocksAvail

/-- Same with the quadratic overlap test (does not require sorted input). -/
def acceptsAnyOrder (cap burst blocksAvail : Nat) (es : List Entry) (ms : List Mem) : Bool :=
  inCapacity cap es && aligned burst es && pairwiseDisjoint es && namesUnique es && bsramTotal ms ≤ blocksAvail

end Sparkle.IP.BitNet.Placement
