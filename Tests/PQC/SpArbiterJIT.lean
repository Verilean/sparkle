/-
  JIT test of the shared-sponge arbiter (notes/pqc/shared-sponge.md): three clients (IP.PQC.SpPort.spClient) and ONE narrow
  sponge, byte feeders played by this bench (Tests/PQC/SpArbiterHarness.lean, generated).

  Each client's request is (ds, message, output length); the bytes it receives are compared with the pure sponge
  `IP.PQC.Shake256.sponge` of ITS OWN request. Scenarios: each client alone (latency over the private sponge), all three
  starting in the same cycle (fixed priority A, B, C), staggered starts while another request is in flight, and the same
  client twice in a row while another waits. Monitored every cycle: at most one of the three `outValid` / `inReady` /
  `done` is high (the grant is exclusive); every client gets `done` exactly once per request.

  Controls (each must be DETECTED, i.e. the corresponding run must differ from the reference or fail the monitor):
    mutGrant   the arbiter also grants while a request is in flight (a second client granted mid-request)
    mutFlip    bit 0 of the response byte is inverted
  Inputs (port order): for A, B, C: start, ds, outLen, inValid, inByte, inLast (0..5, 6..11, 12..17); mutGrant 18, mutFlip 19.
  Outputs: for A, B, C: inReady, outValid, outByte, done (0..3, 4..7, 8..11); busy 12.
-/
import Tests.PQC.SpArbiterHarness
import IP.PQC.Shake256
import Sparkle.Compiler.Elab

open Sparkle.Core.Domain
open Sparkle.Core.Signal
open Sparkle.Core.JIT
open Sparkle.Tests.PQC.SpArbiterHarness

namespace Sparkle.Tests.PQC.SpArbiterJIT

set_option maxRecDepth 400000
set_option maxHeartbeats 16000000

def harnessTop (sA : Signal defaultDomain Bool) (dA : Signal defaultDomain (BitVec 8)) (lA : Signal defaultDomain (BitVec 16))
    (vA : Signal defaultDomain Bool) (bA : Signal defaultDomain (BitVec 8)) (xA : Signal defaultDomain Bool)
    (sB : Signal defaultDomain Bool) (dB : Signal defaultDomain (BitVec 8)) (lB : Signal defaultDomain (BitVec 16))
    (vB : Signal defaultDomain Bool) (bB : Signal defaultDomain (BitVec 8)) (xB : Signal defaultDomain Bool)
    (sC : Signal defaultDomain Bool) (dC : Signal defaultDomain (BitVec 8)) (lC : Signal defaultDomain (BitVec 16))
    (vC : Signal defaultDomain Bool) (bC : Signal defaultDomain (BitVec 8)) (xC : Signal defaultDomain Bool)
    (mg : Signal defaultDomain Bool) (mf : Signal defaultDomain Bool) : HarnessOut defaultDomain :=
  spHarness sA dA lA vA bA xA sB dB lB vB bB xB sC dC lC vC bC xC mg mf

#sim harnessTop

def ramp (n : Nat) (seed : Nat) : Array UInt8 :=
  (Array.range n).map fun i => UInt8.ofNat ((i * 7 + seed * 13 + 1) % 256)

/-- One request: client index, start cycle, ds, message, output length. -/
structure Req where
  who : Nat
  at_ : Nat
  ds : UInt8
  msg : Array UInt8
  len : Nat
  over : Bool := false   -- keeps inValid high (garbage, inLast 0) after its last byte, as ForsSignHW does
  deriving Inhabited

/-- Per-request bench state. phase 0 not started, 1 started (feeding / collecting), 2 done. -/
structure St where
  phase : Nat := 0
  fed : Nat := 0
  out : Array UInt8 := #[]
  dones : Nat := 0
  startCyc : Nat := 0
  doneCyc : Nat := 0
  deriving Inhabited

/-- Runs a list of requests (a client's requests run one after another, a request starts at max(its cycle, the end of
    the client's previous request + 1)). Returns (the per-request states, cycles, monitor violations). -/
def run (h : JITHandle) (reqs : Array Req) (mutGrant mutFlip : Bool) (limit : Nat) : IO (Array St × Nat × Nat) := do
  let set (i : Nat) (v : Nat) := JIT.setInput h (UInt32.ofNat i) (UInt64.ofNat v)
  let mut sts : Array St := reqs.map fun _ => {}
  let mut cyc := 0
  let mut viol := 0
  -- reset the engine between scenarios
  JIT.reset h
  for i in [0:20] do set i 0
  set 18 (if mutGrant then 1 else 0); set 19 (if mutFlip then 1 else 0)
  while cyc < limit && !(sts.all fun s => s.phase == 2) do
    -- drive: per client, the request in flight (phase 1) or a start pulse
    let mut active : Array (Option Nat) := #[none, none, none]
    for i in [0:3] do set (6 * i) 0; set (6 * i + 3) 0; set (6 * i + 5) 0
    for k in [0:reqs.size] do
      let r := reqs[k]!
      let s := sts[k]!
      let prevDone := (List.range k).all fun j => reqs[j]!.who != r.who || sts[j]!.phase == 2 && sts[j]!.doneCyc < cyc
      if s.phase == 0 && cyc >= r.at_ && prevDone then
        set (6 * r.who) 1; set (6 * r.who + 1) r.ds.toNat; set (6 * r.who + 2) r.len
        sts := sts.set! k { s with phase := 1, startCyc := cyc }
      else if s.phase == 1 then
        if s.startCyc < cyc then
          active := active.set! r.who (some k)
          if s.fed < r.msg.size then
            set (6 * r.who + 3) 1; set (6 * r.who + 4) r.msg[s.fed]!.toNat
            set (6 * r.who + 5) (if s.fed + 1 == r.msg.size then 1 else 0)
          else if r.over then
            set (6 * r.who + 3) 1; set (6 * r.who + 4) 0xEE; set (6 * r.who + 5) 0
    JIT.eval h
    let mut nIn := 0
    let mut nOv := 0
    let mut nDn := 0
    for c in [0:3] do
      let inReady := (← JIT.getOutput h (UInt32.ofNat (4 * c))) != 0
      let outValid := (← JIT.getOutput h (UInt32.ofNat (4 * c + 1))) != 0
      let outByte := (← JIT.getOutput h (UInt32.ofNat (4 * c + 2))).toNat
      let done := (← JIT.getOutput h (UInt32.ofNat (4 * c + 3))) != 0
      if inReady then nIn := nIn + 1
      if outValid then nOv := nOv + 1
      if done then nDn := nDn + 1
      if let some k := active[c]! then
        let r := reqs[k]!
        let s := sts[k]!
        let mut s' := s
        if inReady && s.fed < r.msg.size then s' := { s' with fed := s'.fed + 1 }
        if outValid then s' := { s' with out := s'.out.push (UInt8.ofNat outByte) }
        if done then s' := { s' with dones := s'.dones + 1, phase := 2, doneCyc := cyc }
        sts := sts.set! k s'
      else if outValid || done then viol := viol + 1   -- a response to a client with no request in flight
    if nIn > 1 || nOv > 1 || nDn > 1 then viol := viol + 1
    JIT.tick h
    cyc := cyc + 1
  return (sts, cyc, viol)

def check (name : String) (reqs : Array Req) (sts : Array St) (viol : Nat) : IO Bool := do
  let mut ok := viol == 0
  let mut lat := ""
  for k in [0:reqs.size] do
    let r := reqs[k]!
    let s := sts[k]!
    let want := Sparkle.IP.PQC.Shake256.sponge r.ds r.msg r.len
    let good := s.phase == 2 && s.out == want && s.dones == 1
    ok := ok && good
    lat := lat ++ s!" [{"ABC".get ⟨r.who⟩}: {r.msg.size}B->{r.len}B start {s.startCyc} done {s.doneCyc}{if good then "" else " WRONG"}]"
  IO.println s!"  {if ok then "✓" else "✗"} {name}: monitor violations {viol};{lat}"
  return ok

def main : IO UInt32 := do
  IO.println "=== shared-sponge arbiter (JIT): three clients, one narrow sponge ==="
  let sim ← harnessTop.Sim.load
  let h := sim.handle
  let mk (w a : Nat) (ds : UInt8) (n sd len : Nat) : Req := { who := w, at_ := a, ds := ds, msg := ramp n sd, len := len }
  let scenarios : List (String × Array Req) :=
    [ ("A alone, 74 B -> 52 B", #[mk 0 5 0x1F 74 1 52]),
      ("B alone, 137 B keccak -> 32 B (two blocks)", #[mk 1 5 0x01 137 2 32]),
      ("C alone, 66 B -> 300 B (three squeeze blocks)", #[mk 2 5 0x1F 66 3 300]),
      ("A, B, C start in the same cycle", #[mk 0 5 0x1F 74 4 52, mk 1 5 0x01 120 5 32, mk 2 5 0x1F 62 6 20]),
      ("B starts while A is absorbing, C while A is squeezing", #[mk 0 5 0x1F 300 7 200, mk 1 60 0x01 82 8 32, mk 2 400 0x1F 66 9 20]),
      ("A twice in a row while B waits, C after", #[mk 0 5 0x1F 74 10 52, mk 0 6 0x01 120 11 32, mk 1 8 0x1F 66 12 40, mk 2 9 0x01 137 13 32]),
      ("B keeps inValid high after its last byte (garbage must not enter), A waits", #[{ mk 1 5 0x01 137 20 32 with over := true }, mk 0 6 0x1F 74 21 52, { mk 2 7 0x01 62 22 32 with over := true }]),
      ("one-block hashes, client order C, B, A (priority is by index, not by arrival)", #[mk 2 5 0x01 62 14 32, mk 1 5 0x01 66 15 32, mk 0 6 0x01 82 16 32]) ]
  let mut ok := true
  for (name, reqs) in scenarios do
    let (sts, cyc, viol) ← run h reqs false false 400000
    let _ := cyc
    ok := ok && (← check name reqs sts viol)
  -- controls: both must be detected (the run is wrong or the monitor fires)
  let ctlReqs := #[mk 0 5 0x1F 300 7 200, mk 1 60 0x01 82 8 32, mk 2 400 0x1F 66 9 20]
  let (sg, _, vg) ← run h ctlReqs true false 60000
  let okG ← check "control mutGrant (expected ✗ below: the run must NOT match the reference)" ctlReqs sg vg
  let detG := !okG
  IO.println s!"  {if detG then "✓" else "✗"} control: an arbiter that grants a second client mid-request is detected"
  let (sf, _, vf) ← run h ctlReqs false true 400000
  let okF ← check "control mutFlip (expected ✗ below: the run must NOT match the reference)" ctlReqs sf vf
  let detF := !okF
  IO.println s!"  {if detF then "✓" else "✗"} control: a flipped response bit is detected"
  ok := ok && detG && detF
  IO.println (if ok then "ALL PASS" else "FAIL")
  return (if ok then 0 else 1)

end Sparkle.Tests.PQC.SpArbiterJIT
