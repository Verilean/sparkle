/-
  JIT co-sim of the generated hardware for `IP.Net.ARP`: `arpRxParser`,
  `arpResponder`, `arpRequester`.  The existing ARPTest runs the Signal
  interpreter on one request/reply exchange; this test drives the JIT cycle by
  cycle and checks values and handshakes at every cycle.

  Ports after `#sim` (input index = parameter position, output index = field
  position):
    arpRxTop    in  byte, valid, sopArp
                out oper, sha, spa, tpa, done
    arpRespTop  in  rxByte, rxValid, sopArp, ownMac, ownIp
                out replyDmac, replyEthType, payloadByte, payloadValid,
                    payloadLast, txStart
    arpReqTop   in  trigger, tpaIn, ownMac, ownIp, rxByte, rxValid, sopArp
                out reqDmac, reqEthType, payloadByte, payloadValid,
                    payloadLast, txStart, cache, cacheValid

  Reference.  No pure model of the parser / responder exists in the tree, so
  `rxModel` / `respModel` / `reqModel` below are cycle models written from the
  documented contract (ARP.lean header + the 28-byte RFC 826 layout built by
  `arpBytes`).  Two layers are checked:
   (1) packet level (handshake): per packet exactly one `done` pulse, one cycle
       after the last byte, fields = the pure parse of the packet bytes at
       `done` and unchanged until the next packet; the responder's burst
       (`txStart` at done, 28 `payloadValid` cycles from txStart+1, `payloadLast`
       on the 28th, bytes = the pure reply packet) only for requests for its IP,
       none for a reply / a request for another host / junk; the requester's
       28-byte broadcast request, latched target, cache / cacheValid behaviour;
   (2) cycle level: every output of every cycle equal to the cycle model over
       directed scenarios and 3 x 4000 random cycles (packets aborted mid-way,
       valid without sop, sop while emitting, trigger while emitting, ...).
  Controls (no JIT): the packet checker rejects a late / missing / doubled
  `done` and a wrong field, the burst checker a wrong byte / extra valid cycle /
  early `last`; live control: a wrong reference packet is rejected on the real
  trace.

  NOT checked: behaviour of the Ethernet side (that is the ethernet test),
  correctness of an upstream that never gates `rxValid` to the ARP payload
  (see the trailing-bytes probe).
-/
import IP.Net.ARP
import Sparkle.Compiler.Elab
import Tests.IP.Net.NetHWJITHarness

open Sparkle.Core.Domain
open Sparkle.Core.Signal
open Sparkle.Core.JIT
open Sparkle.IP.Net.ARP
open Sparkle.Tests.IP.Net.NetHW

namespace Sparkle.Tests.IP.Net.ArpHWJITTest

set_option maxRecDepth 100000
set_option maxHeartbeats 40000000

abbrev D := defaultDomain

def arpRxTop (byte : Signal D (BitVec 8)) (valid sop : Signal D Bool) : ArpRxOut D :=
  arpRxParser byte valid sop

def arpRespTop (rxByte : Signal D (BitVec 8)) (rxValid sopArp : Signal D Bool)
    (ownMac : Signal D (BitVec 48)) (ownIp : Signal D (BitVec 32)) : ArpResponderOut D :=
  arpResponder rxByte rxValid sopArp ownMac ownIp

def arpReqTop (trigger : Signal D Bool) (tpaIn : Signal D (BitVec 32))
    (ownMac : Signal D (BitVec 48)) (ownIp : Signal D (BitVec 32))
    (rxByte : Signal D (BitVec 8)) (rxValid sopArp : Signal D Bool) : ArpRequesterOut D :=
  arpRequester trigger tpaIn ownMac ownIp rxByte rxValid sopArp

#sim arpRxTop
#sim arpRespTop
#sim arpReqTop

/-! ## Pure packet reference -/

/-- The 28-byte IPv4-over-Ethernet ARP packet (RFC 826). -/
def arpBytes (oper sha spa tha tpa : Nat) : List Nat :=
  [0, 1, 8, 0, 6, 4] ++ beBytes 2 oper ++ beBytes 6 sha ++ beBytes 4 spa ++ beBytes 6 tha ++ beBytes 4 tpa

/-- Fields the parser exposes, from the packet bytes: oper, sha, spa, tpa. -/
def parseArp (bs : List Nat) : Array Nat :=
  #[beVal (bs.drop 6 |>.take 2), beVal (bs.drop 8 |>.take 6), beVal (bs.drop 14 |>.take 4), beVal (bs.drop 24 |>.take 4)]

/-! ## Cycle models (written from the documented behaviour) -/

/-- state: cnt, oper, sha, spa, tpa, done -/
def rxStep (st : Array Nat) (byte : Nat) (valid sop : Bool) : Array Nat :=
  let cnt := st[0]!
  let inOper := cnt == 6 || cnt == 7
  let inSha := 8 ≤ cnt && cnt ≤ 13
  let inSpa := 14 ≤ cnt && cnt ≤ 17
  let inTpa := 24 ≤ cnt && cnt ≤ 27
  let cnt' := if sop then 1 else if valid then (cnt + 1) % 64 else cnt
  #[cnt',
    if valid && inOper then (st[1]! * 256 + byte) % 65536 else st[1]!,
    if valid && inSha then (st[2]! * 256 + byte) % (2 ^ 48) else st[2]!,
    if valid && inSpa then (st[3]! * 256 + byte) % (2 ^ 32) else st[3]!,
    if valid && inTpa then (st[4]! * 256 + byte) % (2 ^ 32) else st[4]!,
    if valid && cnt == 27 then 1 else 0]

def rxModel : Model where
  init := #[0, 0, 0, 0, 0, 0]
  step := fun st i =>
    (#[st[1]!, st[2]!, st[3]!, st[4]!, st[5]!], rxStep st i[0]! (i[1]! != 0) (i[2]! != 0))

/-- state: rx state (6), txCnt -/
def respModel : Model where
  init := #[0, 0, 0, 0, 0, 0, 0]
  step := fun st i =>
    let rx := st.extract 0 6
    let tx := st[6]!
    let ownMac := i[3]!
    let ownIp := i[4]!
    let isMatch := rx[5]! == 1 && rx[1]! == 1 && rx[4]! == ownIp
    let pkt := arpBytes 2 ownMac ownIp rx[2]! rx[3]!
    let byte := if 1 ≤ tx && tx ≤ 28 then pkt[tx - 1]! else 0
    let outs := #[rx[2]!, 0x806, byte, if tx != 0 then 1 else 0, if tx == 28 then 1 else 0, if isMatch then 1 else 0]
    let tx' := if isMatch then 1 else if tx == 28 then 0 else if tx != 0 then tx + 1 else tx
    (outs, (rxStep rx i[0]! (i[1]! != 0) (i[2]! != 0)).push tx')

/-- state: rx state (6), txCnt, tpaReg, cache, cacheValid -/
def reqModel : Model where
  init := #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  step := fun st i =>
    let rx := st.extract 0 6
    let tx := st[6]!
    let tpaReg := st[7]!
    let trig := i[0]! != 0
    let ownMac := i[2]!
    let ownIp := i[3]!
    let tpaNow := if trig then i[1]! else tpaReg
    let pkt := arpBytes 1 ownMac ownIp 0 tpaNow
    let byte := if 1 ≤ tx && tx ≤ 28 then pkt[tx - 1]! else 0
    let outs := #[0xFFFFFFFFFFFF, 0x806, byte, if tx != 0 then 1 else 0, if tx == 28 then 1 else 0,
                  if trig then 1 else 0, st[8]!, st[9]!]
    let cap := rx[5]! == 1 && rx[1]! == 2 && rx[3]! == tpaReg
    let tx' := if trig then 1 else if tx == 28 then 0 else if tx != 0 then tx + 1 else tx
    let rx' := rxStep rx i[4]! (i[5]! != 0) (i[6]! != 0)
    (outs, rx'.push tx' |>.push (if trig then i[1]! else tpaReg)
      |>.push (if cap then rx[2]! else st[8]!) |>.push (if trig then 0 else if cap then 1 else st[9]!))

def normBurst (validCol byteCol : Nat) (r : Row) : Row :=
  if r[validCol]! == 0 then r.set! byteCol 0 else r

/-! ## Stimulus -/

def mkRx (b : Nat) (v s : Bool) : Row := #[b, if v then 1 else 0, if s then 1 else 0]
def mkResp (mac ip : Nat) (b : Nat) (v s : Bool) : Row := #[b, if v then 1 else 0, if s then 1 else 0, mac, ip]
def mkReq (mac ip : Nat) (b : Nat) (v s : Bool) : Row := #[0, 0, mac, ip, b, if v then 1 else 0, if s then 1 else 0]

def ownMac : Nat := 0xAABBCCDDEEFF
def ownIp : Nat := 0x0A000014
def peerMac : Nat := 0x010203040506
def peerIp : Nat := 0x0A00000A

/-- Random packet source for the random runs: requests for `ip`, requests for
    others, replies, all-zero / all-ones, plain noise. -/
def randPacket (seed ip : Nat) : List Nat :=
  match rnd seed 6 with
  | 0 | 1 => arpBytes 1 (rnd (lcg seed) (2 ^ 48) * 65537 % (2 ^ 48)) (rnd (lcg (lcg seed)) (2 ^ 32) * 40503 % (2 ^ 32)) 0 ip
  | 2 => arpBytes 1 peerMac peerIp 0 (ip + 1)
  | 3 => arpBytes 2 peerMac peerIp ownMac ip
  | 4 => arpBytes 1 0xFFFFFFFFFFFF 0xFFFFFFFF 0 ip
  | _ => (List.range 28).map fun k => rnd (lcg (seed + k * 977)) 256

/-- Random cycle stimulus of byte-stream parsers: packets with aborts, gaps,
    valid without sop and sop while busy. -/
def randRows (mk : Nat → Bool → Bool → Row) (gen : Nat → List Nat) (cycles seed0 : Nat) : Array Row := Id.run do
  let mut rows : Array Row := #[]
  let mut seed := seed0
  let mut cur : List Nat := []
  let mut first := true
  while rows.size < cycles do
    seed := lcg seed
    let r := rnd seed 100
    if !cur.isEmpty then
      if r < 80 then
        rows := rows.push (mk cur.head! true first); cur := cur.tail; first := false
      else if r < 90 then rows := rows.push (mk (rnd (lcg seed) 256) false false)
      else cur := []
    else
      if r < 30 then
        seed := lcg seed
        cur := gen seed; first := true
      else if r < 40 then rows := rows.push (mk (rnd (lcg seed) 256) true false)
      else rows := rows.push (mk (rnd (lcg seed) 256) false false)
  return rows

/-! ## Controls (no JIT) -/

def controls : IO Bool := do
  let mut ok := true
  let mk := mkRx
  let pkts := [arpBytes 1 peerMac peerIp 0 ownIp, arpBytes 2 ownMac ownIp peerMac peerIp]
  let mut s : Stream := {}
  s := s.idle mk 3
  for p in pkts do
    s := (s.packet mk p 1).idle mk 5
  let tr := runModel rxModel s.rows
  let good := parserPacketErrors "ctl" tr s.pkts 4 #[0, 1, 2, 3] parseArp
  ok := (← check "parser checker accepts the model trace" good.isEmpty) && ok
  let d0 := s.pkts[0]!.2.1 + 1
  let late := tr.set! d0 (tr[d0]!.set! 4 0) |>.set! (d0 + 1) (tr[d0 + 1]!.set! 4 1)
  ok := (← check "parser checker rejects a late done" (!(parserPacketErrors "ctl" late s.pkts 4 #[0, 1, 2, 3] parseArp).isEmpty)) && ok
  let miss := tr.set! d0 (tr[d0]!.set! 4 0)
  ok := (← check "parser checker rejects a missing done" (!(parserPacketErrors "ctl" miss s.pkts 4 #[0, 1, 2, 3] parseArp).isEmpty)) && ok
  let dbl := tr.set! (d0 + 4) (tr[d0 + 4]!.set! 4 1)
  ok := (← check "parser checker rejects a second done" (!(parserPacketErrors "ctl" dbl s.pkts 4 #[0, 1, 2, 3] parseArp).isEmpty)) && ok
  let badf := (List.range tr.size).foldl (fun (t : Array Row) c => if c ≥ d0 then t.set! c (t[c]!.set! 2 0x0A000015) else t) tr
  ok := (← check "parser checker rejects a wrong spa" (!(parserPacketErrors "ctl" badf s.pkts 4 #[0, 1, 2, 3] parseArp).isEmpty)) && ok
  let early := tr.set! (d0 - 1) (tr[d0 - 1]!.set! 4 1) |>.set! d0 (tr[d0]!.set! 4 0)
  ok := (← check "parser checker rejects an early done" (!(parserPacketErrors "ctl" early s.pkts 4 #[0, 1, 2, 3] parseArp).isEmpty)) && ok
  -- burst checker on a synthetic reply burst
  let rs := s.pkts[0]!.2.1 + 1
  let rpkt := arpBytes 2 ownMac ownIp peerMac peerIp
  let rrows := Array.replicate (rs + 40) (#[0, 0, 0, 0, 0, 0] : Row)
  let mut btr := rrows.set! rs (rrows[rs]!.set! 5 1)
  for k in [0:28] do
    btr := btr.set! (rs + 1 + k) #[0, 0, rpkt[k]!, 1, if k == 27 then 1 else 0, 0]
  let bok := burstErrors "ctl" btr 3 2 (some 4) (some 5) #[(rs, rpkt)]
  ok := (← check "burst checker accepts an ideal reply burst" bok.isEmpty) && ok
  let wb := btr.set! (rs + 5) (btr[rs + 5]!.set! 2 0x77)
  ok := (← check "burst checker rejects a wrong byte" (!(burstErrors "ctl" wb 3 2 (some 4) (some 5) #[(rs, rpkt)]).isEmpty)) && ok
  let xv := btr.set! (rs + 29) (btr[rs + 29]!.set! 3 1)
  ok := (← check "burst checker rejects a 29th valid cycle" (!(burstErrors "ctl" xv 3 2 (some 4) (some 5) #[(rs, rpkt)]).isEmpty)) && ok
  let el := btr.set! (rs + 27) (btr[rs + 27]!.set! 4 1)
  ok := (← check "burst checker rejects an early last" (!(burstErrors "ctl" el 3 2 (some 4) (some 5) #[(rs, rpkt)]).isEmpty)) && ok
  ok := (← check "burst checker rejects a burst that never appears" (!(burstErrors "ctl" rrows 3 2 (some 4) (some 5) #[(rs, rpkt)]).isEmpty)) && ok
  pure ok

/-! ## JIT runs -/

def rxCase (h : JITHandle) (label : String) (gap : Nat) (pkts : List (List Nat)) : IO Bool := do
  let mut s : Stream := {}
  s := s.idle mkRx 4
  for p in pkts do
    s := (s.packet mkRx p gap).idle mkRx 3
  s := s.idle mkRx 6
  let tr ← runJit h 5 s.rows
  let exp := runModel rxModel s.rows
  let mut ok ← report s!"rx {label}: packet level ({pkts.length} packets, {tr.size} cycles)"
    (parserPacketErrors "rx" tr s.pkts 4 #[0, 1, 2, 3] parseArp)
  ok := (← report s!"rx {label}: every output of every cycle = model" (diffRows #["oper", "sha", "spa", "tpa", "done"] exp tr)) && ok
  pure ok

def respCase (h : JITHandle) (label : String) (mac ip : Nat) (idle gap : Nat) (pkts : List (List Nat)) : IO Bool := do
  let mk := mkResp mac ip
  let mut s : Stream := {}
  s := s.idle mk 4
  for p in pkts do
    s := (s.packet mk p gap).idle mk idle
  let tr ← runJit h 6 s.rows
  let exp := runModel respModel s.rows
  let mut bursts : Array (Nat × List Nat) := #[]
  for p in s.pkts do
    let f := parseArp p.2.2
    if f[0]! == 1 && f[3]! == ip then
      bursts := bursts.push (p.2.1 + 1, arpBytes 2 mac ip f[1]! f[2]!)
  let mut ok ← report s!"resp {label}: {bursts.size} reply bursts of {pkts.length} packets, {tr.size} cycles"
    (burstErrors "resp" tr 3 2 (some 4) (some 5) bursts)
  -- constant outputs and the reply header fields at txStart
  let mut hdr : Array String := #[]
  for b in bursts do
    let f := parseArp (pkts[(s.pkts.findIdx? (·.2.1 + 1 == b.1)).getD 0]!)
    if tr[b.1]![0]! != f[1]! then hdr := hdr.push s!"replyDmac {hex tr[b.1]![0]!} at txStart {b.1}, expected requester MAC {hex f[1]!}"
    if tr[b.1]![1]! != 0x806 then hdr := hdr.push s!"replyEthType {hex tr[b.1]![1]!}"
  ok := (← report s!"resp {label}: replyDmac = requester MAC and EthType 0x0806 at txStart" hdr) && ok
  ok := (← report s!"resp {label}: every output of every cycle = model"
    (diffRows #["dmac", "ethType", "byte", "valid", "last", "txStart"] exp tr (normBurst 3 2))) && ok
  pure ok

def reqCase (h : JITHandle) : IO Bool := do
  -- directed: trigger for 10.0.0.20, tpaIn changes right after, reply from the right host, a reply from another host,
  -- a request (oper 1) from the right host, then a second trigger clears cacheValid
  let mk := mkReq ownMac peerIp
  let tgt := 0x0A000014
  let other := 0x0A000063
  let mut rows : Array Row := #[]
  let trig := fun (ip : Nat) (junk : Nat) => #[1, ip, ownMac, peerIp, junk, 0, 0]
  let idle := fun (junk : Nat) => #[0, junk * 7919 % 0x100000000, ownMac, peerIp, junk % 256, 0, 0]
  for k in [0:3] do rows := rows.push (idle k)
  let t0 := rows.size
  rows := rows.push (trig tgt 0)
  for k in [0:34] do rows := rows.push (idle (k + 5))
  let mut s : Stream := { rows := rows }
  let rep := fun (oper spa sha : Nat) => arpBytes oper sha spa ownMac peerIp
  let pk := [rep 2 other 0x111111111111, rep 1 tgt 0x222222222222, rep 2 tgt 0xAABBCCDDEEFF]
  for p in pk do
    s := (s.packet mk p 0).idle (fun b v sp => #[0, 0, ownMac, peerIp, b, if v then 1 else 0, if sp then 1 else 0]) 6
  let mut all := s.rows.push (trig 0x0A000015 3)
  for k in [0:40] do all := all.push (idle (k + 9))
  let tr ← runJit h 8 all
  let exp := runModel reqModel all
  let reqPkt := arpBytes 1 ownMac peerIp 0 tgt
  let mut errs := burstErrors "req" tr 3 2 (some 4) (some 5) #[(t0, reqPkt), (all.size - 41, arpBytes 1 ownMac peerIp 0 0x0A000015)]
  -- cache: still 0 / invalid before the last reply; MAC + valid after; cleared by the second trigger
  let lastRep := s.pkts[2]!.2.1
  let capCycle := lastRep + 2
  if tr[capCycle - 1]![7]! != 0 then errs := errs.push "cacheValid high before the matching reply was parsed"
  if tr[capCycle]![7]! != 1 || tr[capCycle]![6]! != 0xAABBCCDDEEFF then
    errs := errs.push s!"cache {hex tr[capCycle]![6]!} valid {tr[capCycle]![7]!} at {capCycle}, expected AABBCCDDEEFF / 1"
  let t1 := all.size - 41
  if tr[t1]![7]! != 1 then errs := errs.push "cacheValid dropped on the trigger cycle itself (clears one cycle later)"
  if tr[t1 + 1]![7]! != 0 then errs := errs.push "cacheValid not cleared by the next trigger"
  if tr[t1 + 1]![6]! != 0xAABBCCDDEEFF then errs := errs.push "cache value lost on trigger (it keeps the old MAC until the next reply)"
  for c in [0:capCycle - 1] do
    if tr[c]![7]! != 0 then errs := errs.push s!"cacheValid at {c} for a reply from the wrong host / wrong oper"; break
  let mut ok ← report s!"req directed: request burst, latched target, cache capture / clear ({tr.size} cycles)" errs
  ok := (← report "req directed: every output of every cycle = model"
    (diffRows #["dmac", "ethType", "byte", "valid", "last", "txStart", "cache", "cacheValid"] exp tr (normBurst 3 2))) && ok
  pure ok

def randCase (name : String) (h : JITHandle) (nOut : Nat) (m : Model) (names : Array String) (norm : Row → Row)
    (events : Array (String × Nat)) (rows : Array Row) : IO Bool := do
  let tr ← runJit h nOut rows
  let cnt := events.map fun (n, c) => s!"{n}={(tr.filter (·[c]! != 0)).size}"
  report s!"{name}: {rows.size} random cycles ({", ".intercalate cnt.toList} cycles), every output = model"
    (diffRows names (runModel m rows) tr norm)

def main : IO Unit := do
  IO.println "=== ARP parser / responder / requester — JIT co-sim ==="
  (← IO.getStdout).flush
  let mut ok ← controls
  let rx ← arpRxTop.Sim.load
  let resp ← arpRespTop.Sim.load
  let req ← arpReqTop.Sim.load
  let reqP := arpBytes 1 peerMac peerIp 0 ownIp
  let repP := arpBytes 2 ownMac ownIp peerMac peerIp
  let ones := arpBytes 1 0xFFFFFFFFFFFF 0xFFFFFFFF 0xFFFFFFFFFFFF 0xFFFFFFFF
  let zero := arpBytes 0 0 0 0 0
  let noise := (List.range 28).map fun k => (k * 37 + 11) % 256
  for gap in [0, 1, 3] do
    ok := (← rxCase rx.handle s!"gap={gap}" gap [reqP, repP, ones, zero, noise, reqP]) && ok
  let myReq := fun (mac ip : Nat) => arpBytes 1 mac peerIp 0 ip
  let bank := [myReq peerMac ownIp, myReq 0x112233445566 ownIp, myReq peerMac (ownIp + 1), repP, myReq 0xFFFFFFFFFFFF 0xFFFFFFFF, myReq peerMac ownIp]
  ok := (← respCase resp.handle "spaced (idle 40)" ownMac ownIp 40 0 bank) && ok
  ok := (← respCase resp.handle "spaced, gaps in the byte stream" ownMac ownIp 40 2 bank) && ok
  ok := (← respCase resp.handle "min Ethernet spacing (idle 20)" ownMac ownIp 20 0 bank) && ok
  ok := (← respCase resp.handle "other host (ownIp 10.0.0.99)" 0x00112233AABB 0x0A000063 40 0 (bank ++ [myReq peerMac 0x0A000063])) && ok
  ok := (← respCase resp.handle "own IP 0 / all-ones MAC" 0xFFFFFFFFFFFF 0 40 0 [myReq peerMac 0, myReq peerMac 0xFFFFFFFF]) && ok
  ok := (← reqCase req.handle) && ok
  -- live control: the real trace against a wrong reference must be flagged
  let mut s : Stream := {}
  s := s.idle mkRx 3
  s := (s.packet mkRx reqP 0).idle mkRx 5
  let tr ← runJit rx.handle 5 s.rows
  let wrong := parserPacketErrors "ctl" tr s.pkts 4 #[0, 1, 2, 3] (fun _ => #[1, peerMac, peerIp + 1, ownIp])
  ok := (← check "live control: wrong reference field flagged on the real trace" (!wrong.isEmpty)) && ok
  let shifted := parserPacketErrors "ctl" tr (s.pkts.map fun p => (p.1, p.2.1 + 1, p.2.2)) 4 #[0, 1, 2, 3] parseArp
  ok := (← check "live control: done expected one cycle late flagged on the real trace" (!shifted.isEmpty)) && ok
  -- random cycle runs
  for sd in [11, 12, 13] do
    ok := (← randCase s!"rx seed {sd}" rx.handle 5 rxModel #["oper", "sha", "spa", "tpa", "done"] id #[("done", 4)]
      (randRows mkRx (fun x => randPacket x ownIp) 4000 sd)) && ok
    ok := (← randCase s!"resp seed {sd}" resp.handle 6 respModel #["dmac", "ethType", "byte", "valid", "last", "txStart"] (normBurst 3 2) #[("txStart", 5), ("valid", 3)]
      (randRows (mkResp ownMac ownIp) (fun x => randPacket x ownIp) 4000 sd)) && ok
    -- requester: random trigger pulses + tpaIn noise overlaid on the random byte stream
    let base := randRows (mkReq ownMac peerIp) (fun x => randPacket x ownIp) 4000 sd
    let mut seed := sd * 7
    let mut rows : Array Row := #[]
    for r in base do
      seed := lcg seed
      let trg := if rnd seed 40 == 0 then 1 else 0
      -- replies (spa = peerIp) match the latched target part of the time
      let tp := if rnd (lcg seed) 3 == 0 then peerIp else rnd (lcg (lcg seed)) 0x100000000
      rows := rows.push ((r.set! 0 trg).set! 1 tp)
    ok := (← randCase s!"req seed {sd}" req.handle 8 reqModel #["dmac", "ethType", "byte", "valid", "last", "txStart", "cache", "cacheValid"] (normBurst 3 2) #[("txStart", 5), ("valid", 3), ("cacheValid", 7)] rows) && ok
  JIT.destroy rx.handle
  JIT.destroy resp.handle
  JIT.destroy req.handle
  if !ok then
    IO.println "\nFAIL"
    IO.Process.exit 1
  IO.println "\nALL PASS"

end Sparkle.Tests.IP.Net.ArpHWJITTest
