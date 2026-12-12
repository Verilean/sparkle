/-
  Cycle-level JIT co-sim of the generated hardware for `IP.Net.UsbWebServer`:
  the TX sequencer (`txSequencer`, whose `valid` was only ever seen through the
  old composed-top test), the SOP generator (`sopPulse`), and the REAL top
  `usbWebServer` end to end on its serial pins.

  Ports after `#sim`:
    txSeqTop      in  trigger                        out byte, valid, frameEnd
    sopTop        in  validIn, reset                 out sop
    usbWebServerHWTop in uartRxLine, bitDiv          out uartTx

  Reference: the pure packet `respPacketBytes` of UsbWebServer.lean (74 bytes:
  IPv4 header + TCP header + "HTTP/1.0 200 OK\r\n\r\nHello, Sparkle!"), the SLIP
  escape rules of `encodeFrame` (the hardware framer emits no leading END), and
  the cycle models `seqModel` / `sopModel` written from the documented FSM.
  Checked:
   * txSequencer: for every trigger at cycle t (spacing >= 75): `valid` high on
     exactly t+1 .. t+74 with byte = respPacketBytes[i], `frameEnd` exactly at
     t+75, nothing else; every cycle against the model over directed spacings
     (90 / 81 / 76 / 75 clean, 40 / 74 cut: a trigger while running restarts the
     response and a trigger at t+74 loses frameEnd, compared with the model only)
     and 3 x 4000 random cycles;
   * sopPulse: one pulse on the first valid beat after every reset pulse (frames of
     different lengths with byte gaps), none for further beats, every cycle vs
     the model incl. random valid / reset;
   * usbWebServer end to end, serial pins only (8-N-1 at bitDiv 7): a SLIP-framed
     IPv4 + TCP + "GET / HTTP/1.0" request over `uartRx` makes the server start
     exactly one reply on `uartTx` per GET window (4 GETs incl. back to back after
     the reply drained, one without leading END, one `/index.html`), every bit slot
     held for all its cycles, no frame before the first request / after the last
     reply; non-GET frames, END-only noise and a header-only frame get no reply.
     The reply is checked only up to its FIRST byte (0x45): see the defect below.
  Guarantee, stated narrowly: the sequencer alone (valid / bytes / frameEnd) and,
  on the real top, the FIRST UART byte and the number of reply starts; this is
  NOT a passing complete HTTP response.
  Controls (no JIT) for the sequencer checker; live controls (wrong reference)
  on the real traces.

  DEFECT (probe `usb-webserver-e2e-hw-jit-probe`, NOT in CI, rc=1): the response
  is truncated to its first byte.  `txSequencer` streams one byte per cycle
  (`valid` high for 74 cycles) through `slipFramerHW` into `uartTxHW` without any
  flow control (`framer.txReady` and the UART busy flag are unused in `usbWebServer`),
  and the UART takes one byte per 10 * (bitDiv + 1) cycles, so bytes 1..76 of every
  response are dropped and the SLIP frame is never closed.
  FINDING (in `net-hazards-hw-jit-probe`): a second GET while the response is being
  emitted restarts the sequencer (`trigger` has priority).
  NOT checked: IPv4 / TCP header validation (the top ignores `headerOk` and the
  TCP result: any frame containing "GET " is answered), baud 1 Mbps / 100 MHz
  timing (bitDiv 99), the response checksums (constants 0 in the packet).
-/
import IP.Net.UsbWebServer
import IP.Net.SLIP
import Sparkle.Compiler.Elab
import Tests.IP.Crypto.UartHWJITHarness
import Tests.IP.Net.NetHWJITHarness

open Sparkle.Core.Domain
open Sparkle.Core.Signal
open Sparkle.Core.JIT
open Sparkle.IP.Net.UsbWebServer
open Sparkle.Tests.IP.Net.NetHW
open Sparkle.Tests.IP.Crypto.UartHWJIT (Bench decodeFrames replyVerdicts)

namespace Sparkle.Tests.IP.Net.UsbWebServerHWJITTest

set_option maxRecDepth 100000
set_option maxHeartbeats 40000000

abbrev D := defaultDomain

def txSeqTop (trigger : Signal D Bool) : TxSeqOut D := txSequencer trigger
def sopTop (validIn reset : Signal D Bool) : Signal D Bool := sopPulse validIn reset
def usbWebServerHWTop (uartRxLine : Signal D Bool) (bitDiv : Signal D (BitVec 16)) : Signal D Bool :=
  (usbWebServer uartRxLine bitDiv).uartTx

#sim txSeqTop
#sim sopTop
#sim usbWebServerHWTop

/-! ## Pure reference -/

def tbl : List Nat := respPacketBytes.map (·.toNat)

/-- SLIP encoding of the response as the hardware framer emits it (no leading END). -/
def slipOut (bs : List Nat) : List Nat :=
  bs.flatMap (fun x => if x == 0xC0 then [0xDB, 0xDC] else if x == 0xDB then [0xDB, 0xDD] else [x]) ++ [0xC0]

/-! ## Cycle models -/

/-- state: running, phase -/
def seqModel : Model where
  init := #[0, 0]
  step := fun st i =>
    let run := st[0]! != 0
    let ph := st[1]!
    let trig := i[0]! != 0
    let valid := run && ph ≤ 73
    (#[if valid then tbl[ph]! else 0, if valid then 1 else 0, if run && ph == 74 then 1 else 0],
     #[if trig then 1 else if ph == 79 then 0 else st[0]!,
       if trig then 0 else if run then (if ph == 79 then 0 else ph + 1) else ph])

/-- state: armed -/
def sopModel : Model where
  init := #[1]
  step := fun st i =>
    let armed := st[0]! != 0
    let valid := i[0]! != 0
    let reset := i[1]! != 0
    (#[if armed && valid then 1 else 0], #[if reset || (armed && !valid) then 1 else 0])

/-! ## Sequencer checks -/

def seqErrors (tr : Array Row) (trigs : Array Nat) : Array String := Id.run do
  let mut errs := burstErrors "seq" tr 1 0 none none (trigs.map fun t => (t, tbl))
  let mut expEnd : Array Bool := Array.replicate tr.size false
  errs := errs ++ eventsInRange "seq" tr.size (trigs.toList.map fun t => ("frameEnd", t + 75))
  for t in trigs do if t + 75 < tr.size then expEnd := expEnd.set! (t + 75) true
  for c in [0:tr.size] do
    if (tr[c]![2]! != 0) != expEnd[c]! && errs.size < 6 then
      errs := errs.push s!"seq: frameEnd = {tr[c]![2]!} at cycle {c}, expected {if expEnd[c]! then 1 else 0}"
  return errs

def seqRows (spacings : List Nat) : Array Row × Array Nat := Id.run do
  let mut rows : Array Row := Array.replicate 5 #[0]
  let mut trigs : Array Nat := #[]
  for sp in spacings do
    trigs := trigs.push rows.size
    rows := rows.push #[1]
    rows := rows.append (Array.replicate (sp - 1) #[0])
  rows := rows.append (Array.replicate 90 #[0])
  return (rows, trigs)

def controls : IO Bool := do
  let mut ok := true
  ok := (← check "pure packet has 74 bytes and two 0xC0 (escaped on the wire: 74 + 2 + END)"
    (tbl.length == 74 && (tbl.filter (· == 0xC0)).length == 2 && (slipOut tbl).length == 77)) && ok
  let (rows, trigs) := seqRows [90, 90]
  let tr := runModel seqModel rows
  ok := (← check "sequencer checker accepts the model trace" (seqErrors tr trigs).isEmpty) && ok
  let t := trigs[0]!
  ok := (← check "sequencer checker rejects a wrong byte" (!(seqErrors (tr.set! (t + 30) (tr[t + 30]!.set! 0 0x11)) trigs).isEmpty)) && ok
  ok := (← check "sequencer checker rejects a missing frameEnd" (!(seqErrors (tr.set! (t + 75) (tr[t + 75]!.set! 2 0)) trigs).isEmpty)) && ok
  ok := (← check "sequencer checker rejects a 75th valid cycle" (!(seqErrors (tr.set! (t + 75) (tr[t + 75]!.set! 1 1)) trigs).isEmpty)) && ok
  ok := (← check "sequencer checker rejects a response cut at byte 40" (!(seqErrors (tr.set! (t + 41) (tr[t + 41]!.set! 1 0)) trigs).isEmpty)) && ok
  ok := (← check "sequencer checker rejects a frameEnd one cycle early" (!(seqErrors (tr.set! (t + 74) (tr[t + 74]!.set! 2 1)) trigs).isEmpty)) && ok
  ok := (← check "sequencer checker rejects a trace cut just before frameEnd (t+75)" (!(seqErrors (tr.extract 0 (trigs[1]! + 75)) trigs).isEmpty)) && ok
  ok := (← check "sequencer checker rejects an empty trace" (!(seqErrors #[] trigs).isEmpty)) && ok
  ok := (← rangeControls) && ok
  pure ok

def seqCase (h : JITHandle) (label : String) (spacings : List Nat) (clean : Bool) : IO Bool := do
  let (rows, trigs) := seqRows spacings
  let tr ← runJit h 3 rows
  let mut ok := true
  if clean then
    ok ← report s!"txSequencer {label}: {trigs.size} responses, {tr.size} cycles (valid t+1..t+74, frameEnd t+75)" (seqErrors tr trigs)
  ok := (← report s!"txSequencer {label}: every output of every cycle = model"
    (diffRows #["byte", "valid", "frameEnd"] (runModel seqModel rows) tr (normBurst 1 0))) && ok
  pure ok

/-! ## sopPulse -/

def sopCase (h : JITHandle) (label : String) (gap : Nat) : IO Bool := do
  -- frames of 3 / 1 / 20 / 2 beats; reset pulse the cycle after the last beat, next frame
  -- starts the cycle after the reset
  let mut rows : Array Row := Array.replicate 3 #[0, 0]
  let mut firsts : List Nat := []
  for len in [3, 1, 20, 2] do
    firsts := firsts ++ [rows.size]
    for k in [0:len] do
      if k > 0 then rows := rows.append (Array.replicate gap #[0, 0])
      rows := rows.push #[1, 0]
    rows := rows.push #[0, 1]
    rows := rows.append (Array.replicate gap #[0, 0])
  rows := rows.append (Array.replicate 4 #[0, 0])
  let tr ← runJit h 1 rows
  let pulses := (List.range tr.size).filter fun c => tr[c]![0]! != 0
  let mut errs : Array String := #[]
  if pulses != firsts then errs := errs.push s!"sop pulses at {pulses}, expected the first beat of every frame {firsts}"
  let mut ok ← report s!"sopPulse {label}: exactly one pulse on the first valid beat after each reset ({tr.size} cycles)" errs
  ok := (← report s!"sopPulse {label}: every cycle = model" (diffRows #["sop"] (runModel sopModel rows) tr)) && ok
  pure ok

/-! ## End to end -/

def ipHdr (totalLen : Nat) : List Nat :=
  [0x45, 0, totalLen / 256, totalLen % 256, 0, 1, 0x40, 0, 0x40, 6, 0, 0, 0xC0, 0xA8, 7, 1, 0xC0, 0xA8, 7, 2]

def tcpHdr : List Nat := [0x30, 0x39, 0, 0x50, 0, 0, 0, 0, 0, 0, 0, 0, 0x50, 0x18, 0xFF, 0xFF, 0, 0, 0, 0]

def ascii (s : String) : List Nat := s.toUTF8.toList.map (·.toNat)

/-- SLIP frame (leading and closing END) of an IPv4 + TCP + payload packet. -/
def request (payload : List Nat) : List Nat :=
  let pkt := ipHdr (40 + payload.length) ++ tcpHdr ++ payload
  [0xC0] ++ slipOut pkt

/-- `strict`: expect the whole SLIP-encoded response per GET (the probe); otherwise only
    its first byte (what the hardware sends today, see the header) so that the trigger
    handshake -- exactly one reply frame per GET window, none otherwise -- is still checked. -/
def e2e (h : JITHandle) (strict : Bool) : IO Bool := do
  let bitDiv := 7
  let b ← Bench.create h bitDiv #[]
  let get := request (ascii "GET / HTTP/1.0\r\n\r\n")
  let reply := if strict then (slipOut tbl).toArray else #[(slipOut tbl).head!]
  let steps : Array (String × List Nat × Array Nat) := #[
    ("GET /", get, reply),
    ("POST / (no GET prefix)", request (ascii "POST / HTTP/1.0\r\n\r\n"), #[]),
    ("GET /index.html", request (ascii "GET /index.html HTTP/1.0\r\n\r\n"), reply),
    ("END bytes only (line noise)", [0xC0, 0xC0, 0xC0], #[]),
    ("header-only frame (no HTTP bytes)", request [], #[]),
    ("GET / without leading END", (request (ascii "GET / HTTP/1.0\r\n\r\n")).drop 1, reply),
    ("GET / back to back", get, reply)]
  b.idle 40
  let mut bounds : Array Nat := #[]
  for (_, wire, rep) in steps do
    bounds := bounds.push (← b.samples.get).size
    b.sendBytes (wire.toArray)
    b.idle ((if strict then rep.size else 77) * 10 * b.cpb + 3000)
  b.idle 4000
  let s ← b.samples.get
  let f := decodeFrames s b.cpb
  let mut ok := true
  IO.println s!"  · e2e: decoded uartTx frames {f.bytes.toList.map hex} starting at cycles {f.starts.toList}; request windows start at {bounds.toList}"
  if f.errors.isEmpty then IO.println s!"  ✓ e2e: every uartTx frame holds start / data / stop for all {b.cpb} cycles of its slot; line idle-high at reset ({f.bytes.size} frames, {s.size} cycles)"
  else
    IO.println s!"  ✗ e2e: serial framing errors {f.errors.toList.take 4}"
    ok := false
  for (good, line) in replyVerdicts f (steps.map fun (n, _, r) => (n, r)) bounds s.size do
    IO.println s!"  {if good then "✓" else "✗"} e2e/{line}"
    ok := ok && good
  -- live control: a wrong reference must be flagged on the real trace
  let wrong := replyVerdicts f #[("wrong reference", (reply.set! 0 0x00))] #[bounds[0]!] bounds[1]!
  ok := (← check "live control: a reply reference with one wrong byte is flagged on the real trace" (wrong.all (!·.1))) && ok
  let early := replyVerdicts f #[("reference from a later window", reply)] #[bounds[1]!] bounds[2]!
  ok := (← check "live control: the reply is absent from the POST window (reference expects one)" (early.all (!·.1))) && ok
  pure ok

def main : IO Unit := do
  IO.println "=== UsbWebServer: txSequencer / sopPulse / usbWebServer end to end — JIT co-sim ==="
  (← IO.getStdout).flush
  let mut ok ← controls
  let sq ← txSeqTop.Sim.load
  for (label, sp) in [("spacing 90", [90, 90, 90]), ("spacing 81 / 80 / 76 / 75", [81, 80, 76, 75, 90])] do
    ok := (← seqCase sq.handle label sp true) && ok
  for (label, sp) in [("trigger mid-response (spacing 40)", [40, 40, 90]), ("trigger on the last byte (spacing 74: frameEnd lost)", [74, 90]),
                      ("triggers every cycle for 5 cycles", [1, 1, 1, 1, 90])] do
    ok := (← seqCase sq.handle label sp false) && ok
  for sd in [81, 82, 83] do
    let rows := (List.range 4000).toArray.map fun k => #[if rnd (lcg (sd + k * 7919)) 60 == 0 then 1 else 0]
    ok := (← randCase s!"txSequencer seed {sd}" sq.handle 3 seqModel #["byte", "valid", "frameEnd"] (normBurst 1 0)
      #[("valid", 1), ("frameEnd", 2)] rows) && ok
  JIT.destroy sq.handle
  let sp ← sopTop.Sim.load
  for gap in [0, 1, 3] do
    ok := (← sopCase sp.handle s!"gap={gap}" gap) && ok
  for sd in [91, 92, 93] do
    let rows := (List.range 4000).toArray.map fun k =>
      #[if rnd (lcg (sd + k * 7919)) 3 == 0 then 1 else 0, if rnd (lcg (sd * 3 + k * 104729)) 12 == 0 then 1 else 0]
    ok := (← randCase s!"sopPulse seed {sd}" sp.handle 1 sopModel #["sop"] id #[("sop", 0)] rows) && ok
  JIT.destroy sp.handle
  let top ← usbWebServerHWTop.Sim.load
  ok := (← e2e top.handle false) && ok
  JIT.destroy top.handle
  if !ok then
    IO.println "\nFAIL"
    IO.Process.exit 1
  IO.println "\nALL PASS"

end Sparkle.Tests.IP.Net.UsbWebServerHWJITTest
