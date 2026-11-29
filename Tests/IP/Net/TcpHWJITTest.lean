/-
  JIT co-sim of the generated hardware for `IP.Net.TCP`: `tcpHeaderChecksumSig`,
  `tcpHeaderByte` and `tcpRxParser`, cycle by cycle (TCPHeaderTest only checks
  pure data and Signal-level values).

  Ports after `#sim`:
    tcpChkTop   in  srcIP, dstIP, tcpLen, srcPort, dstPort, seqNum, ackNum, dataOffFlags, window, urgent
                out checksum
    tcpByteTop  in  srcPort, dstPort, seqNum, ackNum, dataOffFlags, window, chksum, urgent, cnt
                out byte
    tcpRxTop    in  byte, valid, sopTcp
                out srcPort, dstPort, seqNum, ackNum, dataOffFlags, window, chksum, urgent, done

  There is NO TX burst wrapper in TCP.lean (only the combinational byte mux
  `tcpHeaderByte`, driven by an external 1..20 counter), so there is no
  valid / last handshake to check on the TX side; the mux is checked for every
  counter value 1..20 against the pure header layout for 150 field sets.

  Reference.  The pure `tcpHeaderChecksum` of TCP.lean (and an independent
  RFC 793 / 1071 check: pseudo-header + header words incl. the checksum sum to
  0xFFFF) and `tcpBytes` (RFC 793 layout built here); `rxModel` is the cycle
  model written from the documented contract.  Checked:
   * checksum: 350 inputs (corner values + random) = pure function;
   * byte mux: all counters 1..20 = `tcpBytes`;
   * RX packet level: one `done` one cycle after byte 19 per segment, the eight
     fields = the pure parse of the bytes at `done` and unchanged until the next
     segment (byte gaps, junk on `byte` while `valid` low);
   * every output of every cycle against the cycle model over directed cases and
     3 x 4000 random cycles (aborted segments, valid without sop, sop mid-segment).
  Controls (no JIT) for the checker, live controls on the real trace.

  NOT checked: options (data offset > 5), payload, TCP state machine (TCPStateTest).
-/
import IP.Net.TCP
import Sparkle.Compiler.Elab
import Tests.IP.Net.NetHWJITHarness

open Sparkle.Core.Domain
open Sparkle.Core.Signal
open Sparkle.Core.JIT
open Sparkle.IP.Net.TCP
open Sparkle.Tests.IP.Net.NetHW

namespace Sparkle.Tests.IP.Net.TcpHWJITTest

set_option maxRecDepth 100000
set_option maxHeartbeats 40000000

abbrev D := defaultDomain

def tcpChkTop (srcIP dstIP : Signal D (BitVec 32)) (tcpLen srcPort dstPort : Signal D (BitVec 16))
    (seqNum ackNum : Signal D (BitVec 32)) (dataOffFlags window urgent : Signal D (BitVec 16)) :
    Signal D (BitVec 16) :=
  tcpHeaderChecksumSig srcIP dstIP tcpLen srcPort dstPort seqNum ackNum dataOffFlags window urgent

def tcpByteTop (srcPort dstPort : Signal D (BitVec 16)) (seqNum ackNum : Signal D (BitVec 32))
    (dataOffFlags window chksum urgent : Signal D (BitVec 16)) (cnt : Signal D (BitVec 5)) :
    Signal D (BitVec 8) :=
  tcpHeaderByte srcPort dstPort seqNum ackNum dataOffFlags window chksum urgent cnt

def tcpRxTop (byte : Signal D (BitVec 8)) (valid sop : Signal D Bool) : TcpRxOut D :=
  tcpRxParser byte valid sop

#sim tcpChkTop
#sim tcpByteTop
#sim tcpRxTop

/-! ## Pure reference -/

structure Seg where
  src : Nat
  dst : Nat
  sp : Nat
  dp : Nat
  seq : Nat
  ack : Nat
  flags : Nat   -- data offset / flags word
  wnd : Nat
  urg : Nat

def Seg.chk (s : Seg) : Nat :=
  (tcpHeaderChecksum (BitVec.ofNat 32 s.src) (BitVec.ofNat 32 s.dst) 20 (BitVec.ofNat 16 s.sp) (BitVec.ofNat 16 s.dp)
    (BitVec.ofNat 32 s.seq) (BitVec.ofNat 32 s.ack) (BitVec.ofNat 16 s.flags) (BitVec.ofNat 16 s.wnd) (BitVec.ofNat 16 s.urg)).toNat

def Seg.bytes (s : Seg) : List Nat :=
  beBytes 2 s.sp ++ beBytes 2 s.dp ++ beBytes 4 s.seq ++ beBytes 4 s.ack ++ beBytes 2 s.flags ++ beBytes 2 s.wnd
    ++ beBytes 2 s.chk ++ beBytes 2 s.urg

def onesAdd (a b : Nat) : Nat := let s := a + b; if s ≥ 65536 then s - 65535 else s

/-- RFC 793 §3.1: pseudo-header + header words (checksum included) sum to 0xFFFF. -/
def sumsToFFFF (s : Seg) : Bool :=
  let ws := [s.src / 65536, s.src % 65536, s.dst / 65536, s.dst % 65536, 6, 20] ++
            ((List.range 10).map fun k => s.bytes[2 * k]! * 256 + s.bytes[2 * k + 1]!)
  ws.foldl onesAdd 0 == 0xFFFF

def parseTcp (bs : List Nat) : Array Nat :=
  #[beVal (bs.take 2), beVal (bs.drop 2 |>.take 2), beVal (bs.drop 4 |>.take 4), beVal (bs.drop 8 |>.take 4),
    beVal (bs.drop 12 |>.take 2), beVal (bs.drop 14 |>.take 2), beVal (bs.drop 16 |>.take 2), beVal (bs.drop 18 |>.take 2)]

def rndSeg (seed : Nat) : Seg :=
  { src := rnd seed (2 ^ 32), dst := rnd (lcg seed) (2 ^ 32), sp := rnd (lcg (lcg seed)) 65536,
    dp := rnd (lcg (lcg (lcg seed))) 65536, seq := rnd (lcg (seed + 1)) (2 ^ 32), ack := rnd (lcg (seed + 2)) (2 ^ 32),
    flags := 0x5000 + rnd (lcg (seed + 3)) 256, wnd := rnd (lcg (seed + 4)) 65536, urg := rnd (lcg (seed + 5)) 65536 }

/-! ## Cycle model -/

/-- state: cnt, sp, dp, seq, ack, flags, wnd, chk, urg, done -/
def rxModel : Model where
  init := #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  step := fun st i =>
    let cnt := st[0]!
    let byte := i[0]!
    let valid := i[1]! != 0
    let sop := i[2]! != 0
    let sh16 := fun (v : Nat) => (v * 256 + byte) % 65536
    let sh32 := fun (v : Nat) => (v * 256 + byte) % 2 ^ 32
    (#[st[1]!, st[2]!, st[3]!, st[4]!, st[5]!, st[6]!, st[7]!, st[8]!, st[9]!],
     #[if sop then 1 else if valid then (cnt + 1) % 32 else cnt,
       if valid && (sop || cnt == 1) then sh16 st[1]! else st[1]!,
       if valid && (cnt == 2 || cnt == 3) then sh16 st[2]! else st[2]!,
       if valid && 4 ≤ cnt && cnt ≤ 7 then sh32 st[3]! else st[3]!,
       if valid && 8 ≤ cnt && cnt ≤ 11 then sh32 st[4]! else st[4]!,
       if valid && (cnt == 12 || cnt == 13) then sh16 st[5]! else st[5]!,
       if valid && (cnt == 14 || cnt == 15) then sh16 st[6]! else st[6]!,
       if valid && (cnt == 16 || cnt == 17) then sh16 st[7]! else st[7]!,
       if valid && (cnt == 18 || cnt == 19) then sh16 st[8]! else st[8]!,
       if valid && cnt == 19 then 1 else 0])

def mkRx (b : Nat) (v s : Bool) : Row := #[b, if v then 1 else 0, if s then 1 else 0]

def randPacket (seed : Nat) : List Nat :=
  match rnd seed 5 with
  | 0 => (List.range 20).map fun k => rnd (lcg (seed + k * 977)) 256
  | _ => (rndSeg (lcg seed)).bytes

/-! ## Controls (no JIT) -/

def controls : IO Bool := do
  let mut ok := true
  let a : Seg := { src := 0x0A00000A, dst := 0x0A000014, sp := 40000, dp := 80, seq := 0x12345678, ack := 0, flags := 0x5002, wnd := 8192, urg := 0 }
  let b : Seg := { src := 0xFFFFFFFF, dst := 0xFFFFFFFF, sp := 0xFFFF, dp := 0xFFFF, seq := 0xFFFFFFFF, ack := 0xFFFFFFFF, flags := 0x50FF, wnd := 0xFFFF, urg := 0xFFFF }
  ok := (← check "pure reference: segments with their checksum sum to 0xFFFF (RFC 793/1071)" ([a, b, rndSeg 5, rndSeg 6].all sumsToFFFF)) && ok
  let mut s : Stream := {}
  s := s.idle mkRx 3
  for p in [a.bytes, b.bytes] do s := (s.packet mkRx p 1).idle mkRx 4
  let tr := runModel rxModel s.rows
  let chk := fun (t : Array Row) => parserPacketErrors "ctl" t s.pkts 8 #[0, 1, 2, 3, 4, 5, 6, 7] parseTcp
  ok := (← check "parser checker accepts the model trace" (chk tr).isEmpty) && ok
  let d0 := s.pkts[0]!.2.1 + 1
  ok := (← check "parser checker rejects a late done" (!(chk (tr.set! d0 (tr[d0]!.set! 8 0) |>.set! (d0 + 1) (tr[d0 + 1]!.set! 8 1))).isEmpty)) && ok
  ok := (← check "parser checker rejects a missing done" (!(chk (tr.set! d0 (tr[d0]!.set! 8 0))).isEmpty)) && ok
  ok := (← check "parser checker rejects a doubled done" (!(chk (tr.set! (d0 + 4) (tr[d0 + 4]!.set! 8 1))).isEmpty)) && ok
  for col in [0, 3, 5, 7] do
    ok := (← check s!"parser checker rejects a wrong field (column {col})"
      (!(chk ((List.range tr.size).foldl (fun (t : Array Row) c => if c ≥ d0 then t.set! c (t[c]!.set! col 0x1234567) else t) tr)).isEmpty)) && ok
  pure ok

/-! ## JIT runs -/

def chkCase (h : JITHandle) : IO Bool := do
  let corner : Seg := { src := 0, dst := 0, sp := 0, dp := 0, seq := 0, ack := 0, flags := 0, wnd := 0, urg := 0 }
  let mut segs : List Seg := [corner, { corner with src := 0xFFFFFFFF, dst := 0xFFFFFFFF, sp := 0xFFFF, dp := 0xFFFF, seq := 0xFFFFFFFF, ack := 0xFFFFFFFF, flags := 0xFFFF, wnd := 0xFFFF, urg := 0xFFFF },
    { src := 0x0A00000A, dst := 0x0A000014, sp := 40000, dp := 80, seq := 0x12345678, ack := 0, flags := 0x5002, wnd := 8192, urg := 0 },
    { corner with wnd := 0x8000, urg := 0x8000, sp := 0x8000, dp := 0x8000 }]
  let mut seed := 31
  for _ in [0:346] do
    seed := lcg seed
    segs := segs ++ [rndSeg seed]
  let mut errs : Array String := #[]
  JIT.reset h
  for s in segs do
    let vals := [s.src, s.dst, 20, s.sp, s.dp, s.seq, s.ack, s.flags, s.wnd, s.urg]
    for (k, v) in (List.range 10).zip vals do JIT.setInput h k.toUInt32 (UInt64.ofNat v)
    JIT.eval h
    let got := (← JIT.getOutput h 0).toNat
    JIT.tick h
    if got != s.chk && errs.size < 4 then errs := errs.push s!"seg sp {s.sp} dp {s.dp}: checksum {hex got}, pure {hex s.chk}"
  report s!"checksum: {segs.length} inputs = pure tcpHeaderChecksum" errs

def byteCase (h : JITHandle) : IO Bool := do
  let mut errs : Array String := #[]
  let mut seed := 5
  let mut n := 0
  JIT.reset h
  for _ in [0:150] do
    seed := lcg seed
    let s := rndSeg seed
    for cnt in [1:21] do
      let vals := [s.sp, s.dp, s.seq, s.ack, s.flags, s.wnd, s.chk, s.urg, cnt]
      for (k, v) in (List.range 9).zip vals do JIT.setInput h k.toUInt32 (UInt64.ofNat v)
      JIT.eval h
      let got := (← JIT.getOutput h 0).toNat
      JIT.tick h
      n := n + 1
      if got != s.bytes[cnt - 1]! && errs.size < 4 then errs := errs.push s!"cnt {cnt}: byte {hex got}, expected {hex s.bytes[cnt - 1]!}"
  report s!"tcpHeaderByte: {n} (field set, counter) pairs = tcpBytes" errs

def rxCase (h : JITHandle) (label : String) (gap : Nat) (pkts : List (List Nat)) : IO Bool := do
  let mut s : Stream := {}
  s := s.idle mkRx 4
  for p in pkts do s := (s.packet mkRx p gap).idle mkRx 3
  s := s.idle mkRx 6
  let tr ← runJit h 9 s.rows
  let mut ok ← report s!"rx {label}: segment level ({pkts.length} segments, {tr.size} cycles)"
    (parserPacketErrors "rx" tr s.pkts 8 #[0, 1, 2, 3, 4, 5, 6, 7] parseTcp)
  ok := (← report s!"rx {label}: every output of every cycle = model"
    (diffRows #["srcPort", "dstPort", "seq", "ack", "dataOffFlags", "window", "chksum", "urgent", "done"] (runModel rxModel s.rows) tr)) && ok
  pure ok

def main : IO Unit := do
  IO.println "=== TCP checksum / header byte mux / RX parser — JIT co-sim ==="
  (← IO.getStdout).flush
  let mut ok ← controls
  let ck ← tcpChkTop.Sim.load
  let bm ← tcpByteTop.Sim.load
  let rx ← tcpRxTop.Sim.load
  ok := (← chkCase ck.handle) && ok
  ok := (← byteCase bm.handle) && ok
  let a : Seg := { src := 0x0A00000A, dst := 0x0A000014, sp := 40000, dp := 80, seq := 0x12345678, ack := 0, flags := 0x5002, wnd := 8192, urg := 0 }
  let b : Seg := { src := 0, dst := 0, sp := 0xFFFF, dp := 0xFFFF, seq := 0xFFFFFFFF, ack := 0xFFFFFFFF, flags := 0x50FF, wnd := 0xFFFF, urg := 0xFFFF }
  let pk := [a.bytes, b.bytes, { a with flags := 0x5012, ack := 0x12345679 }.bytes, (List.range 20).map (fun k => (k * 41 + 7) % 256),
             (rndSeg 9).bytes, (rndSeg 10).bytes, a.bytes]
  for gap in [0, 1, 3] do
    ok := (← rxCase rx.handle s!"gap={gap}" gap pk) && ok
  let mut s : Stream := {}
  s := s.idle mkRx 3
  s := (s.packet mkRx a.bytes 0).idle mkRx 5
  let tr ← runJit rx.handle 9 s.rows
  ok := (← check "live control: wrong reference field flagged on the real trace"
    (!(parserPacketErrors "ctl" tr s.pkts 8 #[0, 1, 2, 3, 4, 5, 6, 7] (fun _ => #[40000, 80, 0x12345678, 1, 0x5002, 8192, a.chk, 0])).isEmpty)) && ok
  ok := (← check "live control: done expected one cycle late flagged on the real trace"
    (!(parserPacketErrors "ctl" tr (s.pkts.map fun p => (p.1, p.2.1 + 1, p.2.2)) 8 #[0, 1, 2, 3, 4, 5, 6, 7] parseTcp).isEmpty)) && ok
  for sd in [51, 52, 53] do
    ok := (← randCase s!"rx seed {sd}" rx.handle 9 rxModel #["srcPort", "dstPort", "seq", "ack", "dataOffFlags", "window", "chksum", "urgent", "done"] id
      #[("done", 8)] (randRows mkRx randPacket 4000 sd)) && ok
  JIT.destroy ck.handle
  JIT.destroy bm.handle
  JIT.destroy rx.handle
  if !ok then
    IO.println "\nFAIL"
    IO.Process.exit 1
  IO.println "\nALL PASS"

end Sparkle.Tests.IP.Net.TcpHWJITTest
