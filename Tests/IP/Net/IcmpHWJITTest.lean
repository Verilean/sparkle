/-
  JIT co-sim of the generated hardware for `IP.Net.ICMP`: `icmpRxParser`,
  `icmpEchoResponder`, `icmpEchoRequester`, cycle by cycle (the existing ICMPTest
  runs the Signal interpreter on one exchange).

  Ports after `#sim`:
    icmpRxTop    in  byte, valid, sopIcmp         out typ, ident, seq, done
    icmpRespTop  in  byte, valid, sopIcmp         out txByte, txValid, txLast, txStart, fireReply
    icmpReqTop   in  trigger, identIn, seqIn, byte, valid, sopIcmp
                                                  out txByte, txValid, txLast, txStart, replyOk

  Reference.  The pure `icmpEchoChecksum` of ICMP.lean plus an independent
  check that every packet built from it sums to 0xFFFF (RFC 1071); the cycle
  models `rxModel` / `respModel` / `reqModel` are written here from the
  documented contract (no pure model of the parsers exists).  Checked:
   (1) packet level: one `done` per 8-byte packet exactly one cycle after the
       last byte, typ / ident / seq = pure parse, stable until the next packet;
       an 8-cycle reply burst (`txStart` = `fireReply` at done, `txValid` for 8
       cycles from txStart+1, `txLast` on the 8th, bytes = type 0, code 0,
       checksum, ident, seq) only for echo requests (type 8), nothing for
       replies / other types; the requester's 8-byte request burst with the
       identifier / sequence sampled at the trigger cycle (inputs then change),
       `replyOk` raised only by a type-0 packet with the same ident and seq,
       cleared one cycle after the next trigger;
   (2) every output of every cycle against the cycle model over directed
       scenarios and 3 x 4000 random cycles.
  Controls (no JIT) for the packet and burst checkers, live controls (wrong
  reference / done one cycle late on the real trace).

  NOT checked: the RX side never verifies the checksum field (by design, so
  a request with a bad checksum is answered too: asserted as such); payload
  bytes (header-only design).
-/
import IP.Net.ICMP
import Sparkle.Compiler.Elab
import Tests.IP.Net.NetHWJITHarness

open Sparkle.Core.Domain
open Sparkle.Core.Signal
open Sparkle.Core.JIT
open Sparkle.IP.Net.ICMP
open Sparkle.Tests.IP.Net.NetHW

namespace Sparkle.Tests.IP.Net.IcmpHWJITTest

set_option maxRecDepth 100000
set_option maxHeartbeats 40000000

abbrev D := defaultDomain

def icmpRxTop (byte : Signal D (BitVec 8)) (valid sop : Signal D Bool) : IcmpRxOut D :=
  icmpRxParser byte valid sop

def icmpRespTop (byte : Signal D (BitVec 8)) (valid sop : Signal D Bool) : IcmpResponderOut D :=
  icmpEchoResponder byte valid sop

def icmpReqTop (trigger : Signal D Bool) (identIn seqIn : Signal D (BitVec 16))
    (byte : Signal D (BitVec 8)) (valid sop : Signal D Bool) : IcmpRequesterOut D :=
  icmpEchoRequester trigger identIn seqIn byte valid sop

#sim icmpRxTop
#sim icmpRespTop
#sim icmpReqTop

/-! ## Pure reference -/

def onesAdd (a b : Nat) : Nat := let s := a + b; if s ≥ 65536 then s - 65535 else s

/-- RFC 792 echo header with the pure checksum from ICMP.lean. -/
def icmpBytes (typ ident seq : Nat) : List Nat :=
  let chk := (icmpEchoChecksum (BitVec.ofNat 8 typ) (BitVec.ofNat 16 ident) (BitVec.ofNat 16 seq)).toNat
  [typ, 0] ++ beBytes 2 chk ++ beBytes 2 ident ++ beBytes 2 seq

/-- Independent RFC 1071 check: the 16-bit words of a valid packet sum to 0xFFFF. -/
def sumsToFFFF (bs : List Nat) : Bool :=
  (List.range 4).foldl (fun a k => onesAdd a (bs[2 * k]! * 256 + bs[2 * k + 1]!)) 0 == 0xFFFF

def parseIcmp (bs : List Nat) : Array Nat := #[bs[0]!, beVal (bs.drop 4 |>.take 2), beVal (bs.drop 6 |>.take 2)]

/-! ## Cycle models -/

/-- state: cnt, typ, ident, seq, done -/
def rxStep (st : Array Nat) (byte : Nat) (valid sop : Bool) : Array Nat :=
  let cnt := st[0]!
  #[if sop then 1 else if valid then (cnt + 1) % 16 else cnt,
    if sop then byte else st[1]!,
    if valid && (cnt == 4 || cnt == 5) then (st[2]! * 256 + byte) % 65536 else st[2]!,
    if valid && (cnt == 6 || cnt == 7) then (st[3]! * 256 + byte) % 65536 else st[3]!,
    if valid && cnt == 7 then 1 else 0]

def rxModel : Model where
  init := #[0, 0, 0, 0, 0]
  step := fun st i => (#[st[1]!, st[2]!, st[3]!, st[4]!], rxStep st i[0]! (i[1]! != 0) (i[2]! != 0))

/-- state: rx (5), txCnt, typL, idL, seqL -/
def respModel : Model where
  init := #[0, 0, 0, 0, 0, 0, 0, 0, 0]
  step := fun st i =>
    let rx := st.extract 0 5
    let tx := st[5]!
    let isMatch := rx[4]! == 1 && rx[1]! == 8
    let pkt := icmpBytes 0 st[7]! st[8]!
    let byte := if 1 ≤ tx && tx ≤ 8 then pkt[tx - 1]! else 0
    let m : Nat := if isMatch then 1 else 0
    let outs := #[byte, if tx != 0 then 1 else 0, if tx == 8 then 1 else 0, m, m]
    let tx' := if isMatch then 1 else if tx == 8 then 0 else if tx != 0 then tx + 1 else tx
    (outs, (rxStep rx i[0]! (i[1]! != 0) (i[2]! != 0)).push tx'
      |>.push (if isMatch then rx[1]! else st[6]!) |>.push (if isMatch then rx[2]! else st[7]!)
      |>.push (if isMatch then rx[3]! else st[8]!))

/-- state: rx (5), txCnt, idReg, seqReg, ok -/
def reqModel : Model where
  init := #[0, 0, 0, 0, 0, 0, 0, 0, 0]
  step := fun st i =>
    let rx := st.extract 0 5
    let tx := st[5]!
    let trig := i[0]! != 0
    let idNow := if trig then i[1]! else st[6]!
    let seqNow := if trig then i[2]! else st[7]!
    let pkt := icmpBytes 8 idNow seqNow
    let byte := if 1 ≤ tx && tx ≤ 8 then pkt[tx - 1]! else 0
    let outs := #[byte, if tx != 0 then 1 else 0, if tx == 8 then 1 else 0, if trig then 1 else 0, st[8]!]
    let cap := rx[4]! == 1 && rx[1]! == 0 && rx[2]! == st[6]! && rx[3]! == st[7]!
    let tx' := if trig then 1 else if tx == 8 then 0 else if tx != 0 then tx + 1 else tx
    (outs, (rxStep rx i[3]! (i[4]! != 0) (i[5]! != 0)).push tx' |>.push idNow |>.push seqNow
      |>.push (if trig then 0 else if cap then 1 else st[8]!))

/-! ## Stimulus -/

def mkRx (b : Nat) (v s : Bool) : Row := #[b, if v then 1 else 0, if s then 1 else 0]
def mkReq (b : Nat) (v s : Bool) : Row := #[0, 0, 0, b, if v then 1 else 0, if s then 1 else 0]

def randPacket (seed : Nat) : List Nat :=
  let ids := [0, 1, 0x1234, 0xFFFF, 0x8000]
  let id := ids[rnd seed 5]!
  let sq := ids[rnd (lcg seed) 5]!
  match rnd (lcg (lcg seed)) 7 with
  | 0 | 1 | 2 => icmpBytes 8 id sq
  | 3 | 4 => icmpBytes 0 id sq
  | 5 => icmpBytes (rnd (lcg seed) 256) id sq
  | _ => (List.range 8).map fun k => rnd (lcg (seed + k * 977)) 256

/-! ## Controls (no JIT) -/

def controls : IO Bool := do
  let mut ok := true
  let pk := [icmpBytes 8 0x1234 7, icmpBytes 0 0x1234 7]
  ok := (← check "pure reference: every built packet sums to 0xFFFF (RFC 1071)"
    ((pk ++ [icmpBytes 8 0xFFFF 0xFFFF, icmpBytes 0 0 0, icmpBytes 8 0x8000 0x8000]).all sumsToFFFF)) && ok
  let mut s : Stream := {}
  s := s.idle mkRx 3
  for p in pk do s := (s.packet mkRx p 1).idle mkRx 4
  let tr := runModel rxModel s.rows
  let chk := fun (t : Array Row) => parserPacketErrors "ctl" t s.pkts 3 #[0, 1, 2] parseIcmp
  ok := (← check "parser checker accepts the model trace" (chk tr).isEmpty) && ok
  let d0 := s.pkts[0]!.2.1 + 1
  ok := (← check "parser checker rejects a late done" (!(chk (tr.set! d0 (tr[d0]!.set! 3 0) |>.set! (d0 + 1) (tr[d0 + 1]!.set! 3 1))).isEmpty)) && ok
  ok := (← check "parser checker rejects a missing done" (!(chk (tr.set! d0 (tr[d0]!.set! 3 0))).isEmpty)) && ok
  ok := (← check "parser checker rejects a second done" (!(chk (tr.set! (d0 + 3) (tr[d0 + 3]!.set! 3 1))).isEmpty)) && ok
  ok := (← check "parser checker rejects a wrong ident" (!(chk ((List.range tr.size).foldl (fun (t : Array Row) c => if c ≥ d0 then t.set! c (t[c]!.set! 1 0x1235) else t) tr)).isEmpty)) && ok
  let rs := s.pkts[0]!.2.1 + 1
  let rp := icmpBytes 0 0x1234 7
  let rrows := Array.replicate (rs + 20) (#[0, 0, 0, 0, 0] : Row)
  let mut btr := rrows.set! rs (rrows[rs]!.set! 3 1)
  for k in [0:8] do btr := btr.set! (rs + 1 + k) #[rp[k]!, 1, if k == 7 then 1 else 0, 0, 0]
  let be := fun (t : Array Row) => burstErrors "ctl" t 1 0 (some 2) (some 3) #[(rs, rp)]
  ok := (← check "burst checker accepts an ideal reply burst" (be btr).isEmpty) && ok
  ok := (← check "burst checker rejects a wrong byte" (!(be (btr.set! (rs + 4) (btr[rs + 4]!.set! 0 0x55))).isEmpty)) && ok
  ok := (← check "burst checker rejects a 9th valid cycle" (!(be (btr.set! (rs + 9) (btr[rs + 9]!.set! 1 1))).isEmpty)) && ok
  ok := (← check "burst checker rejects an early last" (!(be (btr.set! (rs + 6) (btr[rs + 6]!.set! 2 1))).isEmpty)) && ok
  ok := (← check "burst checker rejects a missing burst" (!(be rrows).isEmpty)) && ok
  pure ok

/-! ## JIT runs -/

def rxCase (h : JITHandle) (label : String) (gap : Nat) (pkts : List (List Nat)) : IO Bool := do
  let mut s : Stream := {}
  s := s.idle mkRx 4
  for p in pkts do s := (s.packet mkRx p gap).idle mkRx 3
  s := s.idle mkRx 6
  let tr ← runJit h 4 s.rows
  let mut ok ← report s!"rx {label}: packet level ({pkts.length} packets, {tr.size} cycles)"
    (parserPacketErrors "rx" tr s.pkts 3 #[0, 1, 2] parseIcmp)
  ok := (← report s!"rx {label}: every output of every cycle = model"
    (diffRows #["typ", "ident", "seq", "done"] (runModel rxModel s.rows) tr)) && ok
  pure ok

def respCase (h : JITHandle) (label : String) (idle gap : Nat) (pkts : List (List Nat)) : IO Bool := do
  let mut s : Stream := {}
  s := s.idle mkRx 4
  for p in pkts do s := (s.packet mkRx p gap).idle mkRx idle
  s := s.idle mkRx 16   -- tail: the last reply burst must lie inside the observed trace
  let tr ← runJit h 5 s.rows
  let mut bursts : Array (Nat × List Nat) := #[]
  for p in s.pkts do
    if p.2.2[0]! == 8 then
      let f := parseIcmp p.2.2
      bursts := bursts.push (p.2.1 + 1, icmpBytes 0 f[1]! f[2]!)
  let mut errs := burstErrors "resp" tr 1 0 (some 2) (some 3) bursts
  for c in [0:tr.size] do
    if tr[c]![3]! != tr[c]![4]! then errs := errs.push s!"fireReply ≠ txStart at cycle {c}"; break
  let mut ok ← report s!"resp {label}: {bursts.size} echo replies for {pkts.length} packets, {tr.size} cycles" errs
  ok := (← report s!"resp {label}: every output of every cycle = model"
    (diffRows #["byte", "valid", "last", "txStart", "fire"] (runModel respModel s.rows) tr (normBurst 1 0))) && ok
  pure ok

def reqCase (h : JITHandle) : IO Bool := do
  let idle := fun (k : Nat) => #[0, k * 31 % 65536, k * 17 % 65536, k % 256, 0, 0]
  let trig := fun (id sq : Nat) => #[1, id, sq, 0, 0, 0]
  let mut s : Stream := {}
  for k in [0:3] do s := { s with rows := s.rows.push (idle k) }
  let t0 := s.rows.size
  s := { s with rows := s.rows.push (trig 0x1234 0x0007) }
  for k in [0:14] do s := { s with rows := s.rows.push (idle (k + 5)) }
  -- replies: wrong ident, wrong seq, an echo *request* with the right ids, then the right reply
  let mk := fun b v sp => (mkReq b v sp)
  let cand := [icmpBytes 0 0x1235 7, icmpBytes 0 0x1234 8, icmpBytes 8 0x1234 7, icmpBytes 0 0x1234 7]
  for p in cand do s := (s.packet mk p 0).idle mk 5
  let t1 := s.rows.size
  s := { s with rows := s.rows.push (trig 0xFFFF 0x8000) }
  for k in [0:14] do s := { s with rows := s.rows.push (idle (k + 9)) }
  let tr ← runJit h 5 s.rows
  let mut errs := burstErrors "req" tr 1 0 (some 2) (some 3) #[(t0, icmpBytes 8 0x1234 7), (t1, icmpBytes 8 0xFFFF 0x8000)]
  let lastRep := s.pkts[3]!.2.1
  for c in [0:lastRep + 1] do
    if tr[c]![4]! != 0 then errs := errs.push s!"replyOk at {c} before the matching reply was parsed"; break
  if tr[lastRep + 2]![4]! != 1 then errs := errs.push s!"replyOk not high at {lastRep + 2}"
  if tr[t1]![4]! != 1 then errs := errs.push "replyOk dropped in the trigger cycle itself"
  if tr[t1 + 1]![4]! != 0 then errs := errs.push "replyOk not cleared one cycle after the next trigger"
  let mut ok ← report s!"req directed: request bursts, ident/seq latched, replyOk only for the matching reply ({tr.size} cycles)" errs
  ok := (← report "req directed: every output of every cycle = model"
    (diffRows #["byte", "valid", "last", "txStart", "replyOk"] (runModel reqModel s.rows) tr (normBurst 1 0))) && ok
  pure ok

def main : IO Unit := do
  IO.println "=== ICMP parser / echo responder / echo requester — JIT co-sim ==="
  (← IO.getStdout).flush
  let mut ok ← controls
  let rx ← icmpRxTop.Sim.load
  let resp ← icmpRespTop.Sim.load
  let req ← icmpReqTop.Sim.load
  let all := [icmpBytes 8 0x1234 7, icmpBytes 0 0x1234 7, icmpBytes 8 0xFFFF 0xFFFF, icmpBytes 8 0 0,
              icmpBytes 8 0x8000 0x8000, icmpBytes 3 1 2, (List.range 8).map fun k => k * 29 % 256]
  for gap in [0, 1, 3] do
    ok := (← rxCase rx.handle s!"gap={gap}" gap all) && ok
  let badChk := (icmpBytes 8 0x4321 5).set 2 0xDE
  for (label, idle, gap) in [("spaced", 20, 0), ("spaced, gaps in the byte stream", 20, 2), ("back to back (idle 3)", 3, 0)] do
    ok := (← respCase resp.handle label idle gap (all ++ [badChk, icmpBytes 8 0xAAAA 0x5555])) && ok
  ok := (← reqCase req.handle) && ok
  let mut s : Stream := {}
  s := s.idle mkRx 3
  s := (s.packet mkRx (icmpBytes 8 0x1234 7) 0).idle mkRx 5
  let tr ← runJit rx.handle 4 s.rows
  ok := (← check "live control: wrong reference ident flagged on the real trace"
    (!(parserPacketErrors "ctl" tr s.pkts 3 #[0, 1, 2] (fun _ => #[8, 0x1235, 7])).isEmpty)) && ok
  ok := (← check "live control: done expected one cycle late flagged on the real trace"
    (!(parserPacketErrors "ctl" tr (s.pkts.map fun p => (p.1, p.2.1 + 1, p.2.2)) 3 #[0, 1, 2] parseIcmp).isEmpty)) && ok
  for sd in [21, 22, 23] do
    ok := (← randCase s!"rx seed {sd}" rx.handle 4 rxModel #["typ", "ident", "seq", "done"] id #[("done", 3)]
      (randRows mkRx randPacket 4000 sd)) && ok
    ok := (← randCase s!"resp seed {sd}" resp.handle 5 respModel #["byte", "valid", "last", "txStart", "fire"] (normBurst 1 0)
      #[("txStart", 3), ("valid", 1)] (randRows mkRx randPacket 4000 sd)) && ok
    let base := randRows mkReq randPacket 4000 sd
    let mut seed := sd * 5
    let mut rows : Array Row := #[]
    for r in base do
      seed := lcg seed
      let ids := [0, 1, 0x1234, 0xFFFF, 0x8000]
      rows := rows.push ((((r.set! 0 (if rnd seed 40 == 0 then 1 else 0)).set! 1 ids[rnd (lcg seed) 5]!).set! 2 ids[rnd (lcg (lcg seed)) 5]!))
    ok := (← randCase s!"req seed {sd}" req.handle 5 reqModel #["byte", "valid", "last", "txStart", "replyOk"] (normBurst 1 0)
      #[("txStart", 3), ("valid", 1), ("replyOk", 4)] rows) && ok
  JIT.destroy rx.handle
  JIT.destroy resp.handle
  JIT.destroy req.handle
  if !ok then
    IO.println "\nFAIL"
    IO.Process.exit 1
  IO.println "\nALL PASS"

end Sparkle.Tests.IP.Net.IcmpHWJITTest
