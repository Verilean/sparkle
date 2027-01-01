/-
  JIT test of `IP.PQC.VerifierFrame.verifierFrame` (notes/pqc/contract.md §5.1, VERIFY only):
  the framed byte stream around the verifier core, on the official leanSPHINCS vectors.

  Inputs (port order): inValid, inData, outReady.
  Outputs: inReady, outValid, outData, busy, done, phase.
  Every cycle is checked against the §5.1 phase table (ready / valid / busy per phase), `done`
  against the last-response-byte handshake, and output stability while the host stalls.
-/
import IP.PQC.VerifierFrame
import IP.PQC.LeanSphincs
import Tests.PQC.LeanSphincsRef
import Sparkle.Compiler.Elab

open Sparkle.Core.Domain
open Sparkle.Core.Signal
open Sparkle.Core.JIT
open Sparkle.IP.PQC.LeanSphincs
open Sparkle.Tests.PQC.LeanSphincsRef (publicKey message signature highPublicKey highSignature sum376Signature rootBitPublicKey rootBitSignature)

namespace Sparkle.Tests.PQC.VerifierFrameJIT

set_option maxRecDepth 200000

def verifierFrameTop (inValid : Signal defaultDomain Bool) (inData : Signal defaultDomain (BitVec 8))
    (outReady : Signal defaultDomain Bool) : Sparkle.IP.PQC.VerifierFrame.FrameOut defaultDomain :=
  Sparkle.IP.PQC.VerifierFrame.verifierFrame inValid inData outReady

#sim verifierFrameTop

structure Obs where
  ready : Bool
  valid : Bool
  data : Nat
  busy : Bool
  done : Bool
  phase : Nat

structure Env where
  h : JITHandle
  errs : IO.Ref (List String)
  cyc : IO.Ref Nat
  dones : IO.Ref Nat
  stall : IO.Ref (Option Nat)   -- output byte that must still be presented (host held ready low)

def Env.fail (e : Env) (msg : String) : IO Unit := do
  let c ← e.cyc.get
  e.errs.modify (· ++ [s!"cycle {c}: {msg}"])

/-- One clock: drive the inputs, read the (combinational) outputs, check them, tick. -/
def step (e : Env) (v : Bool) (d : Nat) (r : Bool) : IO Obs := do
  let h := e.h
  JIT.setInput h 0 (if v then 1 else 0); JIT.setInput h 1 d.toUInt64; JIT.setInput h 2 (if r then 1 else 0)
  JIT.eval h
  let o : Obs := { ready := (← JIT.getOutput h 0) != 0, valid := (← JIT.getOutput h 1) != 0,
                   data := (← JIT.getOutput h 2).toNat, busy := (← JIT.getOutput h 3) != 0,
                   done := (← JIT.getOutput h 4) != 0, phase := (← JIT.getOutput h 5).toNat }
  let (wr, wv, wb) := match o.phase with
    | 0 => (true, false, false) | 1 => (true, false, true) | 2 => (false, false, true)
    | 3 => (false, true, true) | _ => (false, false, true)
  if o.phase > 4 || o.ready != wr || o.valid != wv || o.busy != wb then
    e.fail s!"phase {o.phase}: ready={o.ready} valid={o.valid} busy={o.busy}, want {wr}/{wv}/{wb}"
  if o.done && !(o.phase == 3 && r && o.valid) then e.fail "done outside a response-byte handshake"
  match ← e.stall.get with
  | some dd => if !(o.valid && o.data == dd) then e.fail s!"output changed during stall (valid={o.valid} data={o.data}, want {dd})"
  | none => pure ()
  e.stall.set (if o.valid && !r then some o.data else none)
  if o.done then e.dones.modify (· + 1)
  JIT.tick h
  e.cyc.modify (· + 1)
  return o

def idleStep (e : Env) (n : Nat) (r : Bool := true) : IO Obs := do
  let mut o ← step e false 0 r
  for _ in [1:n] do o ← step e false 0 r
  return o

/-- Offer one byte until it is taken; returns the cycles it waited. -/
def sendByte (e : Env) (b : Nat) (limit : Nat := 4000000) : IO Nat := do
  let mut w := 0
  while w < limit do
    let o ← step e true b false
    if o.ready then return w
    w := w + 1
  e.fail s!"byte {b} never taken"
  return w

def sendReq (e : Env) (cmd len : Nat) (payload : Bytes) : IO Unit := do
  discard <| sendByte e cmd
  discard <| sendByte e (len / 256)
  discard <| sendByte e (len % 256)
  for b in payload do discard <| sendByte e b.toNat

/-- Wait (no input, ready low) for the response to start; returns the cycles waited. -/
def waitValid (e : Env) (limit : Nat := 4000000) : IO Nat := do
  let mut w := 0
  while w < limit do
    let o ← step e false 0 false
    if o.valid then return w
    w := w + 1
  e.fail "response never started"
  return w

/-- Take one response byte after holding ready low for `stallN` extra cycles. `push`: a command byte
    the host offers continuously meanwhile (it must not be taken before Idle). Assumes valid is up. -/
def recvByte (e : Env) (stallN : Nat) (push : Option Nat) : IO (Nat × Bool × Bool) := do
  let v := push.isSome
  let d := push.getD 0
  let o ← step e v d false
  let mut taken := o.ready && v
  for _ in [0:stallN] do
    let o2 ← step e v d false
    taken := taken || (o2.ready && v)
  let o3 ← step e v d true
  taken := taken || (o3.ready && v)
  return (o3.data, o3.done, taken)

/-- Receive a full response (valid is up); returns (status, len, payload, pushTaken). -/
def recvResp (e : Env) (stallN : Nat) (push : Option Nat) : IO (Nat × Nat × List Nat × Bool) := do
  let mut taken := false
  let (st, d0, t0) ← recvByte e stallN push; taken := taken || t0
  let (hi, d1, t1) ← recvByte e stallN push; taken := taken || t1
  let (lo, d2, t2) ← recvByte e stallN push; taken := taken || t2
  let len := hi * 256 + lo
  let mut pl : List Nat := []
  let mut dn := [d0, d1, d2]
  for _ in [0:len] do
    let (b, dd, t) ← recvByte e stallN push; taken := taken || t
    pl := pl ++ [b]; dn := dn ++ [dd]
  let expect := (List.range (3 + len)).map (· == 2 + len)
  if dn != expect then e.fail s!"done pulses {dn}, want only on the last byte"
  return (st, len, pl, taken)

structure Case where
  name : String
  cmd : Nat
  len : Nat
  payload : Bytes
  status : Nat
  result : List Nat

def pattern (n : Nat) : Bytes := (List.range n).map (fun i => (if i % 5 == 0 then 1 else (i * 7 + 3) % 256).toUInt8)

def runCase (e : Env) (c : Case) (stallN : Nat) : IO Bool := do
  let before ← e.errs.get
  let c0 ← e.cyc.get
  let d0 ← e.dones.get
  sendReq e c.cmd c.len c.payload
  let c1 ← e.cyc.get
  let wait ← waitValid e
  let c2 ← e.cyc.get
  let (st, len, pl, _) ← recvResp e stallN none
  let c3 ← e.cyc.get
  let d1 ← e.dones.get
  let good := st == c.status && len == c.result.length && pl == c.result && d1 == d0 + 1 &&
    (c.status == 0 || wait ≤ 2) && (← e.errs.get) == before
  IO.println s!"  {if good then "✓" else "✗"} {c.name}: status {st} len {len} payload {pl}; cycles: receive {c1 - c0}, compute {wait}, respond {c3 - c2}"
  return good

def verifyCase (name : String) (pk m sig : Bytes) : Case :=
  { name, cmd := 1, len := 6852, payload := pk ++ m ++ sig, status := 0,
    result := [if verify pk m sig then 1 else 0] }

def flipLast (sig : Bytes) : Bytes := sig.dropLast ++ [sig.getLastD 0 ^^^ 1]

def main : IO UInt32 := do
  IO.println "=== verifierFrame (JIT): framed VERIFY stream on the official vectors ==="
  let sim ← verifierFrameTop.Sim.load
  let h := sim.handle
  JIT.reset h
  let e : Env := { h, errs := ← IO.mkRef [], cyc := ← IO.mkRef 0, dones := ← IO.mkRef 0, stall := ← IO.mkRef none }
  let mut ok := true
  let good := verifyCase "accept" publicKey message signature
  let vcases : List Case :=
    [ verifyCase "VERIFY accept: publicKey / message / signature" publicKey message signature,
      verifyCase "VERIFY accept: highPublicKey / message / highSignature" highPublicKey message highSignature,
      verifyCase "VERIFY reject: reversed message" publicKey message.reverse signature,
      verifyCase "VERIFY reject: last bit flipped" publicKey message (flipLast signature),
      verifyCase "VERIFY reject: digit sum 376" highPublicKey message sum376Signature,
      verifyCase "VERIFY reject: root-bit key" rootBitPublicKey message rootBitSignature,
      verifyCase "VERIFY accept again (back to back)" publicKey message signature ]
  for c in vcases do
    ok := (← runCase e c 0) && ok
  let bad : List Case :=
    [ { name := "VERIFY len 6851 -> length", cmd := 1, len := 6851, payload := pattern 6851, status := 1, result := [] },
      { name := "VERIFY len 6853 -> length", cmd := 1, len := 6853, payload := pattern 6853, status := 1, result := [] },
      { name := "VERIFY len 0 -> length", cmd := 1, len := 0, payload := [], status := 1, result := [] },
      { name := "unknown cmd 0x07 len 3 -> unknown cmd", cmd := 7, len := 3, payload := [1, 1, 1], status := 2, result := [] },
      { name := "KEYGEN 0x02 len 36 -> unknown cmd (not in hardware yet)", cmd := 2, len := 36, payload := pattern 36, status := 2, result := [] },
      { name := "SIGN 0x03 len 40 -> unknown cmd (not in hardware yet)", cmd := 3, len := 40, payload := pattern 40, status := 2, result := [] },
      { name := "unknown cmd 0x00 len 0", cmd := 0, len := 0, payload := [], status := 2, result := [] },
      { name := "payload of 0x01 bytes inside an unknown-cmd frame (not a cmd)", cmd := 9, len := 20, payload := List.replicate 20 1, status := 2, result := [] },
      verifyCase "VERIFY accept after the error cases" publicKey message signature ]
  for c in bad do
    ok := (← runCase e c 0) && ok
  -- output stall in the middle of the response (every byte held 5 cycles), also on an accept
  ok := (← runCase e { good with name := "VERIFY accept, host stalls 5 cycles on every response byte" } 5) && ok
  ok := (← runCase e { name := "length error, host stalls 5 cycles on every byte", cmd := 1, len := 2, payload := [1, 1], status := 1, result := [] } 5) && ok
  -- a next cmd offered during Compute / Respond / Clear is not taken before Idle
  let nextOk ← do
    let before ← e.errs.get
    sendReq e 1 6852 (publicKey ++ message ++ signature)
    -- offer the next cmd (0x01, then a 0-length frame) from the first Compute cycle on
    let mut taken := false
    let mut st := 0
    -- compute: ready must stay 0 (table), offer the byte continuously
    let mut w := 0
    while w < 4000000 do
      let o ← step e true 1 false
      if o.ready then taken := true
      if o.valid then break
      w := w + 1
    let (s1, l1, p1, t1) ← recvResp e 2 (some 1)
    st := s1
    taken := taken || t1
    -- the offered byte is the next cmd the moment Idle is reached: finish that request (len 0)
    -- (still offered through Clear: ready is 0 there, checked every cycle; taken at the first Idle cycle)
    discard <| sendByte e 1
    discard <| sendByte e 0
    discard <| sendByte e 0
    let _ ← waitValid e
    let (s2, l2, _, _) ← recvResp e 0 none
    let d := st == 0 && l1 == 1 && p1 == [1] && !taken && s2 == 1 && l2 == 0 && (← e.errs.get) == before
    IO.println s!"  {if d then "✓" else "✗"} next cmd offered during Compute/Respond/Clear: not taken early (taken early: {taken}), taken in Idle, answered status {s2}"
    pure d
  ok := ok && nextOk
  -- reset in Receive, Compute, Respond: nothing more sent, next request works
  let idleCheck (tag : String) : IO Bool := do
    let before ← e.errs.get
    let o ← idleStep e 6
    let g := !o.valid && o.phase == 0 && !o.busy && o.ready && (← e.errs.get) == before
    IO.println s!"  {if g then "✓" else "✗"} after reset in {tag}: valid={o.valid} phase={o.phase} busy={o.busy}"
    pure g
  let payload := publicKey ++ message ++ signature
  -- Receive
  discard <| sendByte e 1; discard <| sendByte e (6852 / 256); discard <| sendByte e (6852 % 256)
  for b in payload.take 100 do discard <| sendByte e b.toNat
  JIT.reset h; e.stall.set none
  ok := (← idleCheck "Receive") && ok
  ok := (← runCase e { good with name := "VERIFY accept after reset in Receive" } 0) && ok
  -- Compute
  sendReq e 1 6852 payload
  for _ in [0:3000] do discard <| step e false 0 true
  JIT.reset h; e.stall.set none
  ok := (← idleCheck "Compute") && ok
  ok := (← runCase e { good with name := "VERIFY accept after reset in Compute" } 0) && ok
  -- Respond (after the first response byte was taken)
  sendReq e 1 6852 payload
  let _ ← waitValid e
  discard <| step e false 0 true
  discard <| step e false 0 false
  JIT.reset h; e.stall.set none
  ok := (← idleCheck "Respond") && ok
  ok := (← runCase e { good with name := "VERIFY accept after reset in Respond" } 0) && ok
  let errs ← e.errs.get
  for m in errs.take 20 do IO.println s!"  ✗ {m}"
  ok := ok && errs.isEmpty
  IO.println s!"done pulses total: {← e.dones.get}, cycles total: {← e.cyc.get}"
  IO.println (if ok then "ALL PASS" else "FAIL")
  return (if ok then 0 else 1)

end Sparkle.Tests.PQC.VerifierFrameJIT
