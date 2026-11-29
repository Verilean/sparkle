/-
  PROBE — NOT IN CI.  Expected to FAIL (rc=1) until the design is changed or the
  contract is documented and enforced upstream.

  Two contract hazards that the per-IP tests (`*-hw-jit-test`) reproduce with
  their cycle models but cannot call "pass":

  A. Parsers have no end of packet.  Every byte-stream parser's counter keeps
     counting while `valid` is high and wraps (4 bits ICMP, 5 bits IPv4 / TCP /
     HTTP status, 6 bits ARP), so a packet followed by its own payload with
     `valid` still high yields a SECOND `done` when the counter wraps onto the
     last-field value, with the fields overwritten by payload bytes (the ICMP
     responder then sends the echo reply again, once per wrap).
       ICMP  8-byte header + 56 payload bytes: done at bytes 7, 23, 39, 55 (4 pulses)
       IPv4  20-byte header + 40 payload bytes: done at bytes 19 and 51
       TCP   20-byte header + 40 payload bytes: done at bytes 19 and 51
       HTTP  status line parser, 45-byte response: done at bytes 11 and 43
     Expected: exactly one done (resp. txStart) per packet.
     (ARP has a 6-bit counter and is not exercised here; whether a valid run long enough to
      wrap it can reach the parser depends on an upstream limit that is not established.)
  B. A new start / trigger while a burst is in flight.  The builders reload their
     counter unconditionally (`cnt <~ mux start 1 ...`), so the in-flight burst is
     cut at that cycle (the byte of that cycle already mixes the new fields for the
     IPv4 header), `valid` never drops and no `last` is emitted for the cut burst.
       arpRequester, icmpEchoRequester, ipv4TxBuilder, httpGetEmitter: second
       trigger 7 cycles after the first.  Expected (like the memcached busy-start
       fix): second trigger ignored, `valid` high for exactly one burst.
       txSequencer (UsbWebServer): second trigger 10 cycles in: expected 74 valid cycles.
       txFramer: second `start` 5 cycles into the frame loses DMAC byte 0 of the
       new frame and cuts the old one.  Expected: only the first frame on the wire.
  Suspected sources: the `cnt <~ mux trigger/start p1 ...` lines in IP/Net/{ARP,
  ICMP, IPv4, HTTP, Ethernet}.lean (and the counter widths for A).
-/
import Tests.IP.Net.ArpHWJITTest
import Tests.IP.Net.IcmpHWJITTest
import Tests.IP.Net.Ipv4HWJITTest
import Tests.IP.Net.TcpHWJITTest
import Tests.IP.Net.HttpHWJITTest
import Tests.IP.Net.EthernetHWJITTest
import Tests.IP.Net.UsbWebServerHWJITTest

open Sparkle.Core.JIT
open Sparkle.Tests.IP.Net.NetHW

namespace Sparkle.Tests.IP.Net.NetHazardsHWJITProbe

def count (tr : Array Row) (col : Nat) : Nat := (tr.filter (·[col]! != 0)).size

def trailing (bytes : Nat → Nat) (n : Nat) : Array Row :=
  (Array.replicate 3 #[0, 0, 0]) ++ ((List.range n).toArray.map fun k => #[bytes k, 1, if k == 0 then 1 else 0]) ++ Array.replicate 8 #[0, 0, 0]

def main : IO Unit := do
  let mut fails : Nat := 0
  let verdict := fun (name : String) (got want : Nat) (what : String) => do
    if got == want then IO.println s!"  ✓ {name}: {what} = {got}"; pure 0
    else IO.println s!"  ✗ {name}: {what} = {got}, expected {want}"; pure 1
  -- A: trailing payload bytes with valid high
  let icmpPkt := Sparkle.Tests.IP.Net.IcmpHWJITTest.icmpBytes 8 0x1234 7
  let icmpStream := fun k => if k < 8 then icmpPkt[k]! else 0xA0 + k % 16
  let ir ← Sparkle.Tests.IP.Net.IcmpHWJITTest.icmpRxTop.Sim.load
  fails := fails + (← verdict "ICMP rx, 8 + 56 bytes" (count (← runJit ir.handle 4 (trailing icmpStream 64)) 3) 1 "done pulses")
  JIT.destroy ir.handle
  let ip ← Sparkle.Tests.IP.Net.IcmpHWJITTest.icmpRespTop.Sim.load
  fails := fails + (← verdict "ICMP echo responder, 8 + 56 bytes" (count (← runJit ip.handle 5 (trailing icmpStream 64)) 3) 1 "echo replies (txStart pulses)")
  JIT.destroy ip.handle
  let ipv4Pkt := Sparkle.Tests.IP.Net.Ipv4HWJITTest.ipv4Bytes 60 6 0x0A00000A 0x0A000014
  let v4 ← Sparkle.Tests.IP.Net.Ipv4HWJITTest.ipv4RxTop.Sim.load
  fails := fails + (← verdict "IPv4 rx, 20 + 40 bytes" (count (← runJit v4.handle 6 (trailing (fun k => if k < 20 then ipv4Pkt[k]! else 0x30 + k % 10) 60)) 4) 1 "done pulses")
  JIT.destroy v4.handle
  let seg : Sparkle.Tests.IP.Net.TcpHWJITTest.Seg := { src := 1, dst := 2, sp := 40000, dp := 80, seq := 5, ack := 6, flags := 0x5018, wnd := 100, urg := 0 }
  let tcpBytes := seg.bytes
  let tc ← Sparkle.Tests.IP.Net.TcpHWJITTest.tcpRxTop.Sim.load
  fails := fails + (← verdict "TCP rx, 20 + 40 bytes" (count (← runJit tc.handle 9 (trailing (fun k => if k < 20 then tcpBytes[k]! else 0x61 + k % 26) 60)) 8) 1 "done pulses")
  JIT.destroy tc.handle
  let resp := Sparkle.Tests.IP.Net.HttpHWJITTest.ascii "HTTP/1.0 404 Not Found\r\nContent-Length: 0\r\n\r\n"
  let hs ← Sparkle.Tests.IP.Net.HttpHWJITTest.httpStatusTop.Sim.load
  fails := fails + (← verdict s!"HTTP status parser, {resp.length}-byte response" (count (← runJit hs.handle 2 (trailing (fun k => resp[k]!) resp.length)) 1) 1 "done pulses")
  JIT.destroy hs.handle
  -- B: retrigger while busy
  let ar ← Sparkle.Tests.IP.Net.ArpHWJITTest.arpReqTop.Sim.load
  let arpRows : Array Row := (Array.replicate 20 #[0, 0, 0xAABBCCDDEEFF, 0x0A000014, 0, 0, 0]).set! 2 #[1, 0x0A00000A, 0xAABBCCDDEEFF, 0x0A000014, 0, 0, 0]
    |>.set! 9 #[1, 0x0A00000B, 0xAABBCCDDEEFF, 0x0A000014, 0, 0, 0]
  let arpRows := arpRows ++ Array.replicate 40 #[0, 0, 0xAABBCCDDEEFF, 0x0A000014, 0, 0, 0]
  fails := fails + (← verdict "ARP requester, 2nd trigger 7 cycles in" (count (← runJit ar.handle 8 arpRows) 3) 28 "payloadValid cycles")
  JIT.destroy ar.handle
  let ic ← Sparkle.Tests.IP.Net.IcmpHWJITTest.icmpReqTop.Sim.load
  let icRows : Array Row := (Array.replicate 30 #[0, 0, 0, 0, 0, 0]).set! 2 #[1, 0x1111, 0x2222, 0, 0, 0] |>.set! 5 #[1, 0x3333, 0x4444, 0, 0, 0]
  fails := fails + (← verdict "ICMP requester, 2nd trigger 3 cycles in" (count (← runJit ic.handle 5 icRows) 1) 8 "txValid cycles")
  JIT.destroy ic.handle
  let v4t ← Sparkle.Tests.IP.Net.Ipv4HWJITTest.ipv4TxTop.Sim.load
  let v4Rows : Array Row := (Array.replicate 50 #[0, 0, 0, 0, 0]).set! 2 #[84, 1, 0x0A00000A, 0x0A000014, 1] |>.set! 9 #[1500, 6, 0xC0A80001, 0xC0A800FE, 1]
  fails := fails + (← verdict "IPv4 TX builder, 2nd start 7 cycles in" (count (← runJit v4t.handle 3 v4Rows) 1) 20 "headerValid cycles")
  JIT.destroy v4t.handle
  let hg ← Sparkle.Tests.IP.Net.HttpHWJITTest.httpGetTop.Sim.load
  let hgRows : Array Row := (Array.replicate 50 #[0]).set! 2 #[1] |>.set! 9 #[1]
  fails := fails + (← verdict "HTTP GET emitter, 2nd trigger 7 cycles in" (count (← runJit hg.handle 4 hgRows) 1) 18 "valid cycles")
  JIT.destroy hg.handle
  let us ← Sparkle.Tests.IP.Net.UsbWebServerHWJITTest.txSeqTop.Sim.load
  let usRows : Array Row := (Array.replicate 120 #[0]).set! 2 #[1] |>.set! 12 #[1]
  fails := fails + (← verdict "UsbWebServer txSequencer, 2nd trigger 10 cycles in" (count (← runJit us.handle 3 usRows) 1) 74 "valid cycles")
  JIT.destroy us.handle
  let et ← Sparkle.Tests.IP.Net.EthernetHWJITTest.ethTxTop.Sim.load
  let (r1, f) := Sparkle.Tests.IP.Net.EthernetHWJITTest.txFrame (Sparkle.Tests.IP.Net.EthernetHWJITTest.txIdle #[] 3 1) 0x0102030405FF 0xAABBCCDDEE01 0x0806 [1, 2, 3, 4, 5, 6] 0 9
  let r2 := r1.set! (f.1 + 5) #[0x1112131415FF, 0x2122232425FF, 0x0800, 0x42, 1, 0, 1]
  let tr ← runJit et.handle 4 (Sparkle.Tests.IP.Net.EthernetHWJITTest.txIdle r2 30 4)
  let errs := Sparkle.Tests.IP.Net.EthernetHWJITTest.txErrors tr #[f]
  JIT.destroy et.handle
  if errs.isEmpty then IO.println "  ✓ Ethernet txFramer, 2nd start 5 cycles into the frame: only the first frame on the wire"
  else
    IO.println s!"  ✗ Ethernet txFramer, 2nd start 5 cycles into the frame: {errs.toList.take 2}"
    fails := fails + 1
  if fails == 0 then IO.println "PASS"
  else
    IO.println s!"FAIL ({fails} hazards reproduced, see header)"
    IO.Process.exit 1

end Sparkle.Tests.IP.Net.NetHazardsHWJITProbe
