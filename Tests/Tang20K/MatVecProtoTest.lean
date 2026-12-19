/-
  The Tang Nano 20K matvec protocol (notes/tang20k/bitlinear-plan.md §4) driven
  through the real UART blocks by a simulated serial line (JIT).

  The top is `uartRxHW → matVecProto (with the core) → uartTxHW`.  A Lean host
  model drives the RX line bit by bit (8 cycles per bit) and decodes the TX line
  every cycle.  `idleLimit` is 300 cycles here (the board uses 27,000).

  Ports after `#sim`: inputs rxLine 0, bitDiv 1, idleLimit 2; outputs
  txLine 0, state 1, weightsValid 2, resultValid 3.

  Simulation of the RTL only: the bit timing of a real line, the BL616 bridge
  and the board are not covered.
-/
import IP.Tang20K.MatVecSpec
import IP.Tang20K.MatVecProto
import IP.Net.UART
import Sparkle.Compiler.Elab

open Sparkle.Core.Domain
open Sparkle.Core.Signal
open Sparkle.Core.JIT
open Sparkle.IP.Tang20K.MatVec

namespace Sparkle.Tests.Tang20K.MatVecProtoTest

structure TopOut (dom : DomainConfig) where
  txLine : Signal dom Bool
  state : Signal dom (BitVec 4)
  weightsValid : Signal dom Bool
  resultValid : Signal dom Bool

instance {dom : DomainConfig} : Sparkle.Core.HasDomain (TopOut dom) dom := ⟨⟩

def protoTop (rxLine : Signal defaultDomain Bool) (bitDiv : Signal defaultDomain (BitVec 16))
    (idleLimit : Signal defaultDomain (BitVec 16)) : TopOut defaultDomain :=
  circuit do
    let txReadyR ← Signal.reg true
    let rx := uartRxMod rxLine bitDiv
    let pr := matVecProto rx.rxByte rx.rxValid (txReadyR : Signal defaultDomain Bool) idleLimit
    let tx := uartTxMod pr.txByte pr.txValid bitDiv
    txReadyR <~ tx.txReady
    return ({ txLine := tx.txLine, state := pr.state, weightsValid := pr.weightsValid,
              resultValid := pr.resultValid } : TopOut defaultDomain)

#sim protoTop

#synthesizeVerilog protoTop

def bitCycles : Nat := 8
def idleLimit : Nat := 300

def frame (cmd : Nat) (payload : List Nat) (sumAdj : Nat := 0) : List Nat :=
  let len := payload.length
  let body := [cmd, len % 256, len / 256] ++ payload
  [0xA5] ++ body ++ [((body.foldl (· + ·) 0) + sumAdj) % 256]

/-- Pack 64 rows of 64 codes into the 1024 weight bytes. -/
def packW (W : List (List Nat)) : List Nat :=
  W.flatMap fun row =>
    (List.range 16).map fun q =>
      (List.range 4).foldl (fun b r => b ||| ((row.getD (4 * q + r) 0 % 4) <<< (2 * r))) 0

def lcg (seed n : Nat) : List Nat :=
  (List.range n).foldl (fun (acc : List Nat × Nat) _ =>
    let s := (acc.2 * 1103515245 + 12345) % 2147483648
    (acc.1 ++ [s / 65536], s)) ([], seed) |>.1

def matOf (f : Nat → Nat → Nat) : List (List Nat) :=
  (List.range 64).map fun i => (List.range 64).map fun j => f i j

def signed16 (v : Nat) : Int := if v ≥ 32768 then (v : Int) - 65536 else v

/-- A response frame `5A status cmd lenLo lenHi payload sum`, checked. -/
structure Resp where
  status : Nat
  cmd : Nat
  payload : List Nat
  deriving Repr

def parseResp (bs : List Nat) : Option Resp :=
  match bs with
  | 0x5A :: st :: cmd :: lo :: hi :: rest =>
    let len := lo + 256 * hi
    if rest.length != len + 1 then none
    else
      let payload := rest.take len
      let sum := ([st, cmd, lo, hi] ++ payload).foldl (· + ·) 0 % 256
      if rest.getD len 0 == sum then some { status := st, cmd, payload } else none
  | _ => none

/-- The serial-line host model around the JIT handle. -/
structure Host where
  h : JITHandle
  /-- decoder state: none = idle; some (cycles to the next sample, bits so far, value) -/
  dec : IO.Ref (Option (Nat × Nat × Nat))
  got : IO.Ref (Array Nat)

def Host.step (H : Host) (line : Bool) : IO Unit := do
  JIT.setInput H.h 0 (if line then 1 else 0)
  JIT.eval H.h
  let tx := (← JIT.getOutput H.h 0) != 0
  match ← H.dec.get with
  | none => if !tx then H.dec.set (some (bitCycles + bitCycles / 2, 0, 0))
  | some (0, n, v) =>
    if n < 8 then H.dec.set (some (bitCycles - 1, n + 1, v ||| ((if tx then 1 else 0) <<< n)))
    else do H.got.modify (·.push v); H.dec.set none   -- stop bit sampled
  | some (c + 1, n, v) => H.dec.set (some (c, n, v))
  JIT.tick H.h

def Host.idle (H : Host) (n : Nat) : IO Unit := do
  for _ in [0:n] do H.step true

def Host.sendByte (H : Host) (b : Nat) : IO Unit := do
  let bits := [false] ++ (List.range 8).map (fun i => (b >>> i) % 2 == 1) ++ [true]
  for bit in bits do
    for _ in [0:bitCycles] do H.step bit

def Host.sendBytes (H : Host) (bs : List Nat) : IO Unit := do
  for b in bs do H.sendByte b

/-- Send a frame and collect one response (or `none` within `wait` cycles). -/
def Host.transact (H : Host) (bs : List Nat) (wait : Nat := 120000) : IO (Option Resp) := do
  H.got.set #[]
  H.sendBytes bs
  let mut n := 0
  let mut r : Option Resp := none
  while n < wait do
    H.step true; n := n + 1
    let g := (← H.got.get).toList
    if g.length ≥ 6 then
      let len := g.getD 3 0 + 256 * g.getD 4 0
      if g.length ≥ len + 6 then r := parseResp (g.take (len + 6)); break
  return r

def main : IO Unit := do
  IO.println "=== Tang20K matvec protocol over a simulated UART line (JIT) ==="
  let sim ← protoTop.Sim.load
  let h := sim.handle
  JIT.reset h
  JIT.setInput h 1 (UInt64.ofNat (bitCycles - 1))
  JIT.setInput h 2 (UInt64.ofNat idleLimit)
  let H : Host := { h, dec := ← IO.mkRef none, got := ← IO.mkRef #[] }
  H.idle 50
  let mut ok := true
  let expect (label : String) (r : Option Resp) (st : Nat) (pay : Option (List Nat) := none) :
      IO Bool := do
    match r with
    | none => IO.println s!"  ✗ {label}: no valid response"; return false
    | some r =>
      let good := r.status == st && (pay.map (· == r.payload)).getD true
      IO.println s!"  {if good then "✓" else "✗"} {label}: status {r.status}, {r.payload.length} payload bytes"
      unless good do IO.println s!"      want status {st}, payload {pay}; got {r.payload.take 8}"
      return good
  let lnBytes (n : Nat) : List Nat := [n % 256, n / 256]
  let chunk (o : Nat) (bytes : List Nat) : List Nat := frame 2 (lnBytes o ++ (bytes.drop o).take 64)
  let yOf (r : Option Resp) : List Int :=
    match r with
    | some r => (List.range 64).map fun i => signed16 (r.payload.getD (2 * i) 0 + 256 * r.payload.getD (2 * i + 1) 0)
    | none => []
  let cycOf (r : Option Resp) : Nat :=
    match r with
    | some r => (List.range 4).foldl (fun a i => a + (r.payload.getD (128 + i) 0 <<< (8 * i))) 0
    | none => 0
  let upload (W : List (List Nat)) : IO Bool := do
    let bytes := packW W
    let mut good := true
    for q in List.range 16 do
      let o := 64 * q
      let r ← H.transact (chunk o bytes)
      let want := if o == 960 then 0xFFFF else o + 64
      good := (← expect s!"LOAD_W {o}" r 0 (some (lnBytes want))) && good
    return good
  let xBytes (x : List Int) : List Nat := x.map fun v => Int.toNat (v % 256)
  let runOk (label : String) (W : List (List Nat)) (x : List Int) : IO Bool := do
    let r ← H.transact (frame 3 (xBytes x))
    let good1 ← expect label r 0
    let good := good1 && yOf r == matvecList W x && cycOf r == 4097
    unless good do IO.println s!"      y[0..3] {(yOf r).take 4} want {(matvecList W x).take 4}, cycles {cycOf r}"
    return good

  -- identification and preconditions
  ok := (← expect "ID" (← H.transact (frame 1 [])) 0 (some [0xB1, 0x7A, 1, 64, 64, 64])) && ok
  ok := (← expect "RUN before weights → no weights" (← H.transact (frame 3 (List.replicate 64 1))) 5) && ok
  ok := (← expect "READ_Y before any run → no result" (← H.transact (frame 4 [])) 6) && ok
  -- an in-order load and runs
  let W1 := matOf fun i j => (lcg 7 4096).getD (64 * i + j) 0 % 4
  let x1 : List Int := (lcg 8 64).map fun v => (v % 256 : Nat) - (128 : Int)
  ok := (← upload W1) && ok
  ok := (← runOk "RUN (W1, x1)" W1 x1) && ok
  let rr ← H.transact (frame 4 [])
  ok := (← expect "READ_Y repeats the last result" rr 0) && yOf rr == matvecList W1 x1 && ok
  ok := (← runOk "RUN again (repeat)" W1 x1) && ok
  -- x with A5 and 5A bytes inside the payload
  let x2 : List Int := (List.range 64).map fun j => if j % 2 == 0 then (0xA5 : Int) - 256 else 0x5A
  ok := (← runOk "RUN with A5/5A in the payload" W1 x2) && ok
  -- errors, each followed at once by a correct frame
  ok := (← expect "bad checksum" (← H.transact (frame 3 (xBytes x1) (sumAdj := 1))) 1) && ok
  ok := (← expect "  then READ_Y at once" (← H.transact (frame 4 [])) 0) && ok
  ok := (← expect "bad length (RUN with 63 bytes)" (← H.transact (frame 3 (List.replicate 63 0))) 2) && ok
  ok := (← expect "  then ID at once" (← H.transact (frame 1 [])) 0) && ok
  ok := (← expect "unknown cmd" (← H.transact (frame 9 [1, 2, 3])) 4) && ok
  ok := (← expect "  then ID at once" (← H.transact (frame 1 [])) 0) && ok
  ok := (← expect "bad offset (64, no load in progress)" (← H.transact (chunk 64 (packW W1))) 3
    (some (lnBytes 0xFFFF))) && ok
  ok := (← expect "  then READ_Y at once (state unchanged)" (← H.transact (frame 4 [])) 0) && ok
  ok := (← runOk "  weights still valid after the errors" W1 x1) && ok
  -- upload faults
  let W2 := matOf fun i j => if (i * 7 + j) % 5 == 0 then 0 else if (i + j) % 3 == 0 then 2 else 1
  let b2 := packW W2
  ok := (← expect "W2 chunk 0 starts a load" (← H.transact (chunk 0 b2)) 0 (some (lnBytes 64))) && ok
  ok := (← expect "  gap (128) refused" (← H.transact (chunk 128 b2)) 3 (some (lnBytes 64))) && ok
  ok := (← expect "  chunk 64" (← H.transact (chunk 64 b2)) 0 (some (lnBytes 128))) && ok
  ok := (← expect "  repeated chunk 64 (lost ACK) refused" (← H.transact (chunk 64 b2)) 3 (some (lnBytes 128))) && ok
  ok := (← expect "  RUN in the middle of a load → no weights" (← H.transact (frame 3 (xBytes x1))) 5) && ok
  ok := (← expect "  READ_Y after a new load started → no result" (← H.transact (frame 4 [])) 6) && ok
  for q in List.range 14 do
    let o := 128 + 64 * q
    let want := if o == 960 then 0xFFFF else o + 64
    ok := (← expect s!"  chunk {o}" (← H.transact (chunk o b2)) 0 (some (lnBytes want))) && ok
  ok := (← expect "  lost final ACK: resent 960 refused with FFFF" (← H.transact (chunk 960 b2)) 3
    (some (lnBytes 0xFFFF))) && ok
  ok := (← runOk "RUN with W2 (weight change)" W2 x1) && ok
  -- a truncated frame is dropped after the idle time, then a correct frame works
  H.got.set #[]
  H.sendBytes ((frame 3 (xBytes x1)).take 14)
  H.idle (idleLimit + 2000)
  let silent := (← H.got.get).isEmpty
  IO.println s!"  {if silent then "✓" else "✗"} truncated frame: no response"
  ok := silent && ok
  ok := (← runOk "  then RUN" W2 x1) && ok
  -- a frame sent while the device computes is dropped: one response only
  H.got.set #[]
  H.sendBytes (frame 3 (xBytes x1))
  H.sendBytes (frame 1 [])                 -- arrives during Check/Execute
  H.idle 60000
  let g := (← H.got.get).toList
  let single := g.length == 138 && (parseResp g).isSome
  IO.println s!"  {if single then "✓" else "✗"} frame during compute dropped: {g.length} response bytes (138 = one RUN response)"
  ok := single && ok
  -- reset in the middle of a load: weights are not valid afterwards
  ok := (← expect "W1 chunk 0 (load in progress)" (← H.transact (chunk 0 (packW W1))) 0) && ok
  JIT.reset h
  JIT.setInput h 1 (UInt64.ofNat (bitCycles - 1))
  JIT.setInput h 2 (UInt64.ofNat idleLimit)
  H.dec.set none
  H.idle 50
  ok := (← expect "after reset: RUN → no weights" (← H.transact (frame 3 (xBytes x1))) 5) && ok
  ok := (← expect "after reset: READ_Y → no result" (← H.transact (frame 4 [])) 6) && ok
  ok := (← expect "after reset: chunk 64 → bad offset" (← H.transact (chunk 64 (packW W1))) 3
    (some (lnBytes 0xFFFF))) && ok
  JIT.destroy h
  if !ok then
    IO.println "\nFAIL"
    IO.Process.exit 1
  IO.println "\nALL PASS"

end Sparkle.Tests.Tang20K.MatVecProtoTest
