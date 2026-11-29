/-
  JIT co-sim of the generated hardware for `IP.Net.IPv4`: `ipv4HeaderChecksumSig`,
  `ipv4TxBuilder`, `ipv4RxParser`, cycle by cycle.  (The old IPv4JITTest only
  reads `srcIp` once, to guard the > 64-bit output path.)

  Ports after `#sim`:
    ipv4ChkTop  in  totalLen, proto, srcIp, dstIp         out checksum
    ipv4TxTop   in  totalLen, proto, srcIp, dstIp, start  out headerByte, headerValid, headerLast
    ipv4RxTop   in  byte, valid, sopIp                    out srcIp, dstIp, proto, totalLen, done, headerOk

  Reference.  The pure `ipv4HeaderChecksum` of IPv4.lean (checked independently:
  every header it protects sums to 0xFFFF) and `ipv4Bytes`, the 20-byte header
  built here from RFC 791; the cycle models `txModel` / `rxModel` are written
  from the documented contract.  Checked:
   * checksum: 400 inputs (corner values + random) = pure function;
   * TX packet level: 20-cycle burst, `headerValid` from start+1 to start+20,
     `headerLast` on start+20, bytes = `ipv4Bytes`, fields latched at `start`
     (inputs change right after), back to back with one idle cycle (start the
     cycle after `headerLast`);
   * RX packet level: one `done` one cycle after byte 19, src / dst / proto /
     totalLen = the pure parse, stable until the next packet; `headerOk` one
     cycle after `done` (see below) = (version/IHL 0x45 and checksum field =
     checksum of the builder's header shape: ident 0, DF, TTL 64);
   * every output of every cycle against the cycle model over directed cases and
     3 x 4000 random cycles per DUT (TX: random `start` including mid-burst).
  Controls (no JIT) for both checkers, live controls on the real traces.

  FINDINGS (see `ipv4-rx-headerok-hw-jit-probe`, NOT in CI, expected rc=1):
   1. `headerOk` is registered from `done` (`okR <~ mux doneSig ...`), so it is
      valid ONE CYCLE AFTER `done`, not "sampled together with done" as the
      header comment says; at the `done` cycle it still shows the previous
      packet's verdict.  The main test asserts the observed timing (done + 1).
   2. The RX checksum is computed from the received totalLen/proto/src/dst
      with ident 0, flags 0x4000 and TTL 0x40 hard-wired, so a valid RFC 791
      header with another TTL / ident is reported `headerOk = 0`.  The main test
      only uses the builder's header shape for the positive cases.
   3. `start` while a TX burst is in flight corrupts it (mixed byte, burst cut,
      no `headerLast`): the model reproduces this, the contract-violation case
      below compares with the model only.

  NOT checked: payload after the header, options (IHL > 5), fragmentation.
-/
import IP.Net.IPv4
import Sparkle.Compiler.Elab
import Tests.IP.Net.NetHWJITHarness

open Sparkle.Core.Domain
open Sparkle.Core.Signal
open Sparkle.Core.JIT
open Sparkle.IP.Net.IPv4
open Sparkle.Tests.IP.Net.NetHW

namespace Sparkle.Tests.IP.Net.Ipv4HWJITTest

set_option maxRecDepth 100000
set_option maxHeartbeats 40000000

abbrev D := defaultDomain

def ipv4ChkTop (totalLen : Signal D (BitVec 16)) (proto : Signal D (BitVec 8))
    (srcIp dstIp : Signal D (BitVec 32)) : Signal D (BitVec 16) :=
  ipv4HeaderChecksumSig totalLen proto srcIp dstIp

def ipv4TxTop (totalLen : Signal D (BitVec 16)) (proto : Signal D (BitVec 8))
    (srcIp dstIp : Signal D (BitVec 32)) (start : Signal D Bool) : Ipv4TxOut D :=
  ipv4TxBuilder totalLen proto srcIp dstIp start

def ipv4RxTop (byte : Signal D (BitVec 8)) (valid sop : Signal D Bool) : Ipv4RxOut D :=
  ipv4RxParser byte valid sop

#sim ipv4ChkTop
#sim ipv4TxTop
#sim ipv4RxTop

/-! ## Pure reference -/

def refChk (tl proto src dst : Nat) : Nat :=
  (ipv4HeaderChecksum (BitVec.ofNat 16 tl) 0 0x4000#16 (BitVec.ofNat 16 (0x4000 + proto))
    (BitVec.ofNat 32 src) (BitVec.ofNat 32 dst)).toNat

def onesAdd (a b : Nat) : Nat := let s := a + b; if s ≥ 65536 then s - 65535 else s

/-- RFC 1071: the ten 16-bit words of a valid header sum to 0xFFFF. -/
def sumsToFFFF (bs : List Nat) : Bool :=
  (List.range 10).foldl (fun a k => onesAdd a (bs[2 * k]! * 256 + bs[2 * k + 1]!)) 0 == 0xFFFF

def ipv4Bytes (tl proto src dst : Nat) : List Nat :=
  [0x45, 0] ++ beBytes 2 tl ++ [0, 0, 0x40, 0, 0x40, proto] ++ beBytes 2 (refChk tl proto src dst) ++ beBytes 4 src ++ beBytes 4 dst

def parseIp (bs : List Nat) : Array Nat :=
  #[beVal (bs.drop 12 |>.take 4), beVal (bs.drop 16 |>.take 4), bs[9]!, beVal (bs.drop 2 |>.take 2)]

/-- Expected headerOk for the builder's header shape. -/
def okShape (bs : List Nat) : Bool :=
  bs[0]! == 0x45 && beVal (bs.drop 10 |>.take 2) == refChk (beVal (bs.drop 2 |>.take 2)) bs[9]! (beVal (bs.drop 12 |>.take 4)) (beVal (bs.drop 16 |>.take 4))

/-! ## Cycle models -/

/-- state: cnt, verIhl, totLen, proto, chk, src, dst, done, ok -/
def rxModel : Model where
  init := #[0, 0, 0, 0, 0, 0, 0, 0, 0]
  step := fun st i =>
    let cnt := st[0]!
    let byte := i[0]!
    let valid := i[1]! != 0
    let sop := i[2]! != 0
    let outs := #[st[5]!, st[6]!, st[3]!, st[2]!, st[7]!, st[8]!]
    let ok := if st[7]! == 1 then (if st[1]! == 0x45 && st[4]! == refChk st[2]! st[3]! st[5]! st[6]! then 1 else 0) else st[8]!
    (outs, #[if sop then 1 else if valid then (cnt + 1) % 32 else cnt,
             if valid && sop then byte else st[1]!,
             if valid && (cnt == 2 || cnt == 3) then (st[2]! * 256 + byte) % 65536 else st[2]!,
             if valid && cnt == 9 then byte else st[3]!,
             if valid && (cnt == 10 || cnt == 11) then (st[4]! * 256 + byte) % 65536 else st[4]!,
             if valid && 12 ≤ cnt && cnt ≤ 15 then (st[5]! * 256 + byte) % 2 ^ 32 else st[5]!,
             if valid && 16 ≤ cnt && cnt ≤ 19 then (st[6]! * 256 + byte) % 2 ^ 32 else st[6]!,
             if valid && cnt == 19 then 1 else 0, ok])

/-- state: cnt, totLen, proto, src, dst -/
def txModel : Model where
  init := #[0, 0, 0, 0, 0]
  step := fun st i =>
    let cnt := st[0]!
    let start := i[4]! != 0
    let tl := if start then i[0]! else st[1]!
    let pr := if start then i[1]! else st[2]!
    let sr := if start then i[2]! else st[3]!
    let ds := if start then i[3]! else st[4]!
    let pkt := ipv4Bytes tl pr sr ds
    let byte := if 1 ≤ cnt && cnt ≤ 20 then pkt[cnt - 1]! else 0
    (#[byte, if cnt != 0 then 1 else 0, if cnt == 20 then 1 else 0],
     #[if start then 1 else if cnt == 20 then 0 else if cnt != 0 then cnt + 1 else cnt, tl, pr, sr, ds])

/-! ## Stimulus -/

def mkRx (b : Nat) (v s : Bool) : Row := #[b, if v then 1 else 0, if s then 1 else 0]

def txJunk (seed : Nat) : Row :=
  #[rnd seed 65536, rnd (lcg seed) 256, rnd (lcg (lcg seed)) (2 ^ 32), rnd (lcg (lcg (lcg seed))) (2 ^ 32), 0]

def txIdle (rows : Array Row) (n seed0 : Nat) : Array Row := Id.run do
  let mut rows := rows
  let mut seed := seed0
  for _ in [0:n] do
    seed := lcg seed
    rows := rows.push (txJunk seed)
  return rows

/-- start pulse with the given fields; the 20 following cycles carry junk. -/
def txBurst (rows : Array Row) (tl proto src dst : Nat) (seed0 : Nat) : Array Row × Nat := Id.run do
  let t := rows.size
  let mut rows := rows.push #[tl, proto, src, dst, 1]
  let mut seed := seed0
  for _ in [0:20] do
    seed := lcg seed
    rows := rows.push (txJunk seed)
  return (rows, t)

def randPacket (seed : Nat) : List Nat :=
  let tl := rnd seed 65536
  let pr := [1, 6, 17, rnd (lcg seed) 256][rnd (lcg (lcg seed)) 4]!
  let base := ipv4Bytes tl pr (rnd (lcg (lcg (lcg seed))) (2 ^ 32)) (rnd (lcg (lcg (lcg (lcg seed)))) (2 ^ 32))
  match rnd (lcg (seed + 5)) 8 with
  | 0 => base.set 11 ((base[11]! + 1) % 256)         -- bad checksum
  | 1 => base.set 0 0x46                             -- bad IHL
  | 2 => base.set 8 0x3F                             -- other TTL (design restriction, see header)
  | _ => base

/-! ## Controls (no JIT) -/

def controls : IO Bool := do
  let mut ok := true
  ok := (← check "pure reference: ipv4Bytes headers sum to 0xFFFF (RFC 1071)"
    (([ipv4Bytes 84 1 0x0A00000A 0x0A000014, ipv4Bytes 0 0 0 0, ipv4Bytes 0xFFFF 0xFF 0xFFFFFFFF 0xFFFFFFFF,
       ipv4Bytes 1500 6 0xC0A80001 0xC0A800FE]).all sumsToFFFF)) && ok
  -- tx
  let (r1, t1) := txBurst (txIdle #[] 3 1) 84 1 0x0A00000A 0x0A000014 5
  let (r2, t2) := txBurst (txIdle r1 1 2) 1500 6 0xC0A80001 0xC0A800FE 6
  let rows := txIdle r2 4 3
  let tr := runModel txModel rows
  let bursts := #[(t1, ipv4Bytes 84 1 0x0A00000A 0x0A000014), (t2, ipv4Bytes 1500 6 0xC0A80001 0xC0A800FE)]
  let be := fun (t : Array Row) => burstErrors "ctl" t 1 0 (some 2) none bursts
  ok := (← check "burst checker accepts the model trace" (be tr).isEmpty) && ok
  ok := (← check "burst checker rejects a wrong byte" (!(be (tr.set! (t1 + 10) (tr[t1 + 10]!.set! 0 0))).isEmpty)) && ok
  ok := (← check "burst checker rejects a short burst (valid ends at 19)" (!(be (tr.set! (t1 + 20) (tr[t1 + 20]!.set! 1 0))).isEmpty)) && ok
  ok := (← check "burst checker rejects a missing headerLast" (!(be (tr.set! (t1 + 20) (tr[t1 + 20]!.set! 2 0))).isEmpty)) && ok
  ok := (← check "burst checker rejects an extra valid cycle" (!(be (tr.set! (t1 + 21) (tr[t1 + 21]!.set! 1 1))).isEmpty)) && ok
  -- rx
  let good := ipv4Bytes 84 1 0x0A00000A 0x0A000014
  let mut s : Stream := {}
  s := s.idle mkRx 3
  for p in [good, ipv4Bytes 40 6 1 2] do s := (s.packet mkRx p 1).idle mkRx 4
  let rtr := runModel rxModel s.rows
  let chk := fun (t : Array Row) => parserPacketErrors "ctl" t s.pkts 4 #[0, 1, 2, 3] parseIp
  ok := (← check "parser checker accepts the model trace" (chk rtr).isEmpty) && ok
  let d0 := s.pkts[0]!.2.1 + 1
  ok := (← check "parser checker rejects a late done" (!(chk (rtr.set! d0 (rtr[d0]!.set! 4 0) |>.set! (d0 + 1) (rtr[d0 + 1]!.set! 4 1))).isEmpty)) && ok
  ok := (← check "parser checker rejects a missing done" (!(chk (rtr.set! d0 (rtr[d0]!.set! 4 0))).isEmpty)) && ok
  ok := (← check "parser checker rejects a wrong proto"
    (!(chk ((List.range rtr.size).foldl (fun (t : Array Row) c => if c ≥ d0 then t.set! c (t[c]!.set! 2 17) else t) rtr)).isEmpty)) && ok
  ok := (← check "parser checker rejects a doubled done" (!(chk (rtr.set! (d0 + 5) (rtr[d0 + 5]!.set! 4 1))).isEmpty)) && ok
  pure ok

/-! ## JIT runs -/

def chkCase (h : JITHandle) : IO Bool := do
  let mut ins : List (Nat × Nat × Nat × Nat) :=
    [(0, 0, 0, 0), (0xFFFF, 0xFF, 0xFFFFFFFF, 0xFFFFFFFF), (84, 1, 0x0A00000A, 0x0A000014), (1500, 6, 0xC0A80001, 0xC0A800FE),
     (0xFFFF, 0, 0, 0), (0, 0xFF, 0, 0), (0x8000, 0x80, 0x80008000, 0x80008000), (0xBEEF, 0x11, 0xFFFF0000, 0x0000FFFF)]
  let mut seed := 77
  for _ in [0:392] do
    seed := lcg seed
    ins := ins ++ [(rnd seed 65536, rnd (lcg seed) 256, rnd (lcg (lcg seed)) (2 ^ 32), rnd (lcg (lcg (lcg seed))) (2 ^ 32))]
  let mut errs : Array String := #[]
  JIT.reset h
  for (tl, pr, sr, ds) in ins do
    for (k, v) in [(0, tl), (1, pr), (2, sr), (3, ds)] do JIT.setInput h k.toUInt32 (UInt64.ofNat v)
    JIT.eval h
    let got := (← JIT.getOutput h 0).toNat
    JIT.tick h
    if got != refChk tl pr sr ds && errs.size < 4 then
      errs := errs.push s!"len {tl} proto {pr} src {hex sr} dst {hex ds}: checksum {hex got}, pure {hex (refChk tl pr sr ds)}"
    if !sumsToFFFF (ipv4Bytes tl pr sr ds |>.set 10 (got / 256) |>.set 11 (got % 256)) && errs.size < 4 then
      errs := errs.push s!"checksum {hex got} does not complete the header sum to 0xFFFF (len {tl} proto {pr})"
  report s!"checksum: {ins.length} inputs = pure ipv4HeaderChecksum, header sums to 0xFFFF" errs

def txCase (h : JITHandle) (label : String) (spacing : Nat) (pkts : List (Nat × Nat × Nat × Nat)) : IO Bool := do
  let mut rows := txIdle #[] 4 1
  let mut bursts : Array (Nat × List Nat) := #[]
  let mut seed := 9
  for (tl, pr, sr, ds) in pkts do
    seed := lcg seed
    let (r, t) := txBurst rows tl pr sr ds seed
    bursts := bursts.push (t, ipv4Bytes tl pr sr ds)
    -- spacing counts cycles from start to next start (21 = the cycle after headerLast)
    rows := txIdle r (spacing - 21) seed
  rows := txIdle rows 8 5
  let tr ← runJit h 3 rows
  let mut ok ← report s!"tx {label}: {pkts.length} headers, {tr.size} cycles"
    (burstErrors "tx" tr 1 0 (some 2) none bursts)
  ok := (← report s!"tx {label}: every output of every cycle = model"
    (diffRows #["headerByte", "headerValid", "headerLast"] (runModel txModel rows) tr (normBurst 1 0))) && ok
  pure ok

def rxCase (h : JITHandle) (label : String) (gap : Nat) (pkts : List (List Nat)) : IO Bool := do
  let mut s : Stream := {}
  s := s.idle mkRx 4
  for p in pkts do s := (s.packet mkRx p gap).idle mkRx 3
  s := s.idle mkRx 6
  let tr ← runJit h 6 s.rows
  let mut errs := parserPacketErrors "rx" tr s.pkts 4 #[0, 1, 2, 3] parseIp
  -- headerOk: one cycle after done, then stable until the next packet's done + 1
  for k in [0:s.pkts.size] do
    let (_, last, bs) := s.pkts[k]!
    let hi := if k + 1 < s.pkts.size then s.pkts[k + 1]!.2.1 + 2 else tr.size
    let want := if okShape bs then 1 else 0
    for c in [last + 2:hi] do
      if tr[c]![5]! != want && errs.size < 6 then
        errs := errs.push s!"rx headerOk = {tr[c]![5]!} at cycle {c} (done + {c - last - 1}), expected {want}"
  let mut ok ← report s!"rx {label}: packet level ({pkts.length} headers, {tr.size} cycles; headerOk at done + 1)" errs
  ok := (← report s!"rx {label}: every output of every cycle = model"
    (diffRows #["srcIp", "dstIp", "proto", "totalLen", "done", "headerOk"] (runModel rxModel s.rows) tr)) && ok
  pure ok

def main : IO Unit := do
  IO.println "=== IPv4 checksum / TX builder / RX parser — JIT co-sim ==="
  (← IO.getStdout).flush
  let mut ok ← controls
  let ck ← ipv4ChkTop.Sim.load
  let tx ← ipv4TxTop.Sim.load
  let rx ← ipv4RxTop.Sim.load
  ok := (← chkCase ck.handle) && ok
  let pk := [(84, 1, 0x0A00000A, 0x0A000014), (40, 6, 0xC0A80001, 0xC0A800FE), (0xFFFF, 0xFF, 0xFFFFFFFF, 0xFFFFFFFF),
             (0, 0, 0, 0), (1500, 17, 0x7F000001, 0x7F000001), (20, 6, 0x80008000, 0x00010001)]
  ok := (← txCase tx.handle "spaced (start every 30 cycles)" 30 pk) && ok
  ok := (← txCase tx.handle "back to back (start the cycle after headerLast)" 21 pk) && ok
  -- contract violation: start while busy / on the headerLast cycle, compared with the model only
  for (off, label) in [(20, "start on the headerLast cycle"), (7, "start mid burst")] do
    let (r1, t1) := txBurst (txIdle #[] 3 1) 84 1 0x0A00000A 0x0A000014 5
    let r2 := r1.set! (t1 + off) #[1500, 6, 0xC0A80001, 0xC0A800FE, 1]
    let rows := txIdle r2 30 7
    let tr ← runJit tx.handle 3 rows
    ok := (← report s!"tx contract violation ({label}): outputs = model"
      (diffRows #["headerByte", "headerValid", "headerLast"] (runModel txModel rows) tr (normBurst 1 0))) && ok
  let good := ipv4Bytes 84 1 0x0A00000A 0x0A000014
  let badChk := good.set 11 ((good[11]! + 1) % 256)
  let badVer := good.set 0 0x46
  let allp := [good, ipv4Bytes 40 6 1 2, badChk, good, badVer, ipv4Bytes 0xFFFF 0xFF 0xFFFFFFFF 0xFFFFFFFF, badChk, badChk, good]
  for gap in [0, 1, 3] do
    ok := (← rxCase rx.handle s!"gap={gap}" gap allp) && ok
  -- live controls
  let mut s : Stream := {}
  s := (s.idle mkRx 3)
  s := (s.packet mkRx good 0).idle mkRx 5
  let tr ← runJit rx.handle 6 s.rows
  ok := (← check "live control: wrong reference proto flagged on the real RX trace"
    (!(parserPacketErrors "ctl" tr s.pkts 4 #[0, 1, 2, 3] (fun _ => #[0x0A00000A, 0x0A000014, 6, 84])).isEmpty)) && ok
  ok := (← check "live control: done expected one cycle late flagged on the real RX trace"
    (!(parserPacketErrors "ctl" tr (s.pkts.map fun p => (p.1, p.2.1 + 1, p.2.2)) 4 #[0, 1, 2, 3] parseIp).isEmpty)) && ok
  let (tr1, t1) := txBurst (txIdle #[] 3 1) 84 1 0x0A00000A 0x0A000014 5
  let ttr ← runJit tx.handle 3 (txIdle tr1 5 2)
  ok := (← check "live control: wrong header reference flagged on the real TX trace"
    (!(burstErrors "ctl" ttr 1 0 (some 2) none #[(t1, ipv4Bytes 84 6 0x0A00000A 0x0A000014)]).isEmpty)) && ok
  ok := (← check "live control: burst expected one cycle late flagged on the real TX trace"
    (!(burstErrors "ctl" ttr 1 0 (some 2) none #[(t1 + 1, ipv4Bytes 84 1 0x0A00000A 0x0A000014)]).isEmpty)) && ok
  for sd in [41, 42, 43] do
    ok := (← randCase s!"rx seed {sd}" rx.handle 6 rxModel #["srcIp", "dstIp", "proto", "totalLen", "done", "headerOk"] id
      #[("done", 4), ("headerOk", 5)] (randRows mkRx randPacket 4000 sd)) && ok
    let mut sq := sd * 11
    let mut trows : Array Row := #[]
    for _ in [0:4000] do
      sq := lcg sq
      trows := trows.push #[rnd sq 65536, rnd (lcg sq) 256, rnd (lcg (lcg sq)) (2 ^ 32), rnd (lcg (lcg (lcg sq))) (2 ^ 32),
                            if rnd (lcg (lcg (lcg (lcg sq)))) 40 == 0 then 1 else 0]
    ok := (← randCase s!"tx seed {sd}" tx.handle 3 txModel #["headerByte", "headerValid", "headerLast"] (normBurst 1 0)
      #[("valid", 1), ("last", 2)] trows) && ok
  JIT.destroy ck.handle
  JIT.destroy tx.handle
  JIT.destroy rx.handle
  if !ok then
    IO.println "\nFAIL"
    IO.Process.exit 1
  IO.println "\nALL PASS"

end Sparkle.Tests.IP.Net.Ipv4HWJITTest
