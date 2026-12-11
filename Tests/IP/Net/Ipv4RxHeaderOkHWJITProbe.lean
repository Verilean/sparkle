/-
  PROBE — NOT IN CI.  Expected to FAIL (rc=1) until the design is fixed.

  Two defects of `IP.Net.IPv4.ipv4RxParser.headerOk`, both against the file's
  own documentation ("headerOk = checksum verifies AND version/IHL ... sane.
  Sampled together with `done`"):

  (1) Timing.  `okR <~ mux doneSig (verIhlOk && chkOk) okSig` registers the
      verdict from `done`, so `headerOk` is valid one cycle AFTER `done`.  At the
      `done` cycle it still holds the previous packet's verdict.
      Inputs: a good 20-byte header (TTL 64, ident 0) then a header with a wrong
      checksum, then a good one.  Cycle: the `done` cycle of the second header.
      Expected: headerOk = 0.  Observed: headerOk = 1 (verdict of the first header).
      Same for the first header after reset (expected 1, observed 0).
  (2) Header shape.  The checksum is recomputed from totalLen / proto / src / dst
      only, with ident 0, flags 0x4000 and TTL 0x40 hard-wired, so a valid RFC
      791 header with TTL 63 (checksum correct per RFC 1071) gets `headerOk = 0`.
      Inputs: header 45 00 00 54 00 00 40 00 3F 01 <chk> 0A 00 00 0A 0A 00 00 14.
      Expected: headerOk = 1 one cycle after done.  Observed: 0.
  Suspected source: IP/Net/IPv4.lean `ipv4RxParser`
  (`okR <~ ...` and `ipv4HeaderChecksumSig totLenSig protoSig srcSig dstSig`).
-/
import Tests.IP.Net.Ipv4HWJITTest

open Sparkle.Core.JIT
open Sparkle.Tests.IP.Net.NetHW
open Sparkle.Tests.IP.Net.Ipv4HWJITTest

namespace Sparkle.Tests.IP.Net.Ipv4RxHeaderOkHWJITProbe

/-- RFC 1071 checksum field for a header whose bytes 10/11 are ignored. -/
def rfcFix (bs : List Nat) : List Nat :=
  let z := bs.set 10 0 |>.set 11 0
  let s := (List.range 10).foldl (fun a k => onesAdd a (z[2 * k]! * 256 + z[2 * k + 1]!)) 0
  let c := 0xFFFF - s
  z.set 10 (c / 256) |>.set 11 (c % 256)

def main : IO Unit := do
  let rx ← ipv4RxTop.Sim.load
  let good := ipv4Bytes 84 1 0x0A00000A 0x0A000014
  let badChk := good.set 11 ((good[11]! + 1) % 256)
  let ttl63 := rfcFix (good.set 8 0x3F)
  let mut s : Stream := {}
  s := s.idle mkRx 3
  let pkts := [good, badChk, good, ttl63]
  for p in pkts do s := (s.packet mkRx p 0).idle mkRx 4
  let tr ← runJit rx.handle 6 s.rows
  JIT.destroy rx.handle
  let mut errs : Array String := #[]
  for k in [0:s.pkts.size] do
    let (_, last, bs) := s.pkts[k]!
    let verdict := if bs[0]! == 0x45 && sumsToFFFF bs then 1 else 0
    if tr[last + 1]![5]! != verdict then
      errs := errs.push s!"packet {k}: headerOk = {tr[last + 1]![5]!} at the done cycle {last + 1}, expected {verdict} (documented: sampled together with done)"
    if tr[last + 2]![5]! != verdict then
      errs := errs.push s!"packet {k}: headerOk = {tr[last + 2]![5]!} one cycle after done, expected {verdict}{if k == 3 then " (valid header with TTL 63 rejected)" else ""}"
  if errs.isEmpty then
    IO.println "PASS"
  else
    for e in errs do IO.println s!"  ✗ {e}"
    IO.println "FAIL (known defects: headerOk lags done by one cycle; checksum assumes TTL 64 / ident 0)"
    IO.Process.exit 1

end Sparkle.Tests.IP.Net.Ipv4RxHeaderOkHWJITProbe
