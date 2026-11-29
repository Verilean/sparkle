/-
  JIT co-sim of the generated hardware for `IP.Net.HTTP`: the two burst emitters
  `httpGetEmitter` / `httpRespEmitter`, `httpRequestParser` and `httpStatusParser`,
  cycle by cycle (HTTPTest runs the Signal interpreter on one exchange).

  Ports after `#sim`:
    httpGetTop / httpRespTop  in  trigger            out byte, valid, last, start
    httpReqTop                in  byte, valid        out gotRequest
    httpStatusTop             in  byte, valid, sop   out status, done

  Reference.  The wire strings of HTTP.lean ("GET / HTTP/1.0\r\n\r\n", 18 bytes;
  "HTTP/1.0 200 OK\r\n\r\nHello, Sparkle!", 34 bytes), a pure decimal parse of
  the three status digits, and for the request parser the plain substring
  occurrences of "GET " in the byte stream; cycle models `reqModel` / `statusModel`
  written from the documented contract.  Checked:
   * emitters: `start` = `trigger`, `valid` for exactly 18 / 34 cycles from
     trigger+1, `last` on the final one, bytes = the string, nothing without a
     trigger, trigger spacing = burst length + 1 (back to back) and longer;
   * request parser: `gotRequest` exactly one cycle after each "GET " (the cycle
     after the space beat) for requests, junk, near misses ("GE T", "get ",
     "POST /", "GGET ", "GEGET "), "GET " preceded by anything, byte gaps with
     `valid` low and junk on `byte`, and none for streams without "GET ";
   * status parser: one `done` one cycle after byte 11 of each response, status =
     the decimal digits (200 / 404 / 500 / 000 / 999 / 301) at done and unchanged
     until the next response, followed by the rest of the response (34 bytes);
   * every output of every cycle against the cycle models over directed cases and
     3 x 4000 random cycles.
  Controls (no JIT) for the burst checker and the pulse / parser checker, live
  controls on the real traces.

  FINDINGS (probe `http-request-parser-hw-jit-probe`, NOT in CI, rc=1): the byte
  right after a recognised "GET " is skipped (state 4 clears the counter without
  looking at the byte), so "GET GET /" yields one pulse, not two.
  Contract hazards shared with the other parsers (retrigger while busy, parser
  counters that wrap) are in `net-hazards-hw-jit-probe`.

  NOT checked: path / method beyond "GET ", reason phrase, headers.
-/
import IP.Net.HTTP
import Sparkle.Compiler.Elab
import Tests.IP.Net.NetHWJITHarness

open Sparkle.Core.Domain
open Sparkle.Core.Signal
open Sparkle.Core.JIT
open Sparkle.IP.Net.HTTP
open Sparkle.Tests.IP.Net.NetHW

namespace Sparkle.Tests.IP.Net.HttpHWJITTest

set_option maxRecDepth 100000
set_option maxHeartbeats 40000000

abbrev D := defaultDomain

def httpGetTop (trigger : Signal D Bool) : HttpEmitOut D := httpGetEmitter trigger
def httpRespTop (trigger : Signal D Bool) : HttpEmitOut D := httpRespEmitter trigger
def httpReqTop (byte : Signal D (BitVec 8)) (valid : Signal D Bool) : HttpRequestParserOut D :=
  httpRequestParser byte valid
def httpStatusTop (byte : Signal D (BitVec 8)) (valid sop : Signal D Bool) : HttpStatusParserOut D :=
  httpStatusParser byte valid sop

#sim httpGetTop
#sim httpRespTop
#sim httpReqTop
#sim httpStatusTop

/-! ## Pure reference -/

def ascii (s : String) : List Nat := s.toUTF8.toList.map (·.toNat)

def getReq : List Nat := ascii "GET / HTTP/1.0\r\n\r\n"
def okResp : List Nat := ascii "HTTP/1.0 200 OK\r\n\r\nHello, Sparkle!"

def resp (code : String) : List Nat := ascii s!"HTTP/1.0 {code} OK\r\n\r\nHello, Sparkle!"

/-- Pure status parse: the three decimal digits at offsets 9..11. -/
def statusOf (bs : List Nat) : Nat := (bs[9]! - 48) * 100 + (bs[10]! - 48) * 10 + (bs[11]! - 48)

/-- Start indices of "GET " in a byte list. -/
def occurrences (bs : List Nat) : List Nat :=
  (List.range bs.length).filter fun i => (bs.drop i).take 4 == ascii "GET "

/-! ## Cycle models -/

def emitModel (n : Nat) (str : List Nat) : Model where
  init := #[0]
  step := fun st i =>
    let cnt := st[0]!
    let trig := i[0]! != 0
    (#[if 1 ≤ cnt && cnt ≤ n then str[cnt - 1]! else 0, if cnt != 0 then 1 else 0, if cnt == n then 1 else 0, if trig then 1 else 0],
     #[if trig then 1 else if cnt == n then 0 else if cnt != 0 then cnt + 1 else cnt])

/-- state: cnt (0..4), got -/
def reqModel : Model where
  init := #[0, 0]
  step := fun st i =>
    let cnt := st[0]!
    let b := i[0]!
    let valid := i[1]! != 0
    let matchHere := (cnt == 0 && b == 0x47) || (cnt == 1 && b == 0x45) || (cnt == 2 && b == 0x54) || (cnt == 3 && b == 0x20)
    let next := if valid && matchHere then cnt + 1 else if valid && b == 0x47 then 1 else if valid then 0 else cnt
    (#[st[1]!], #[if cnt == 4 then 0 else next, if valid && cnt == 3 && b == 0x20 then 1 else 0])

/-- state: cnt, d0, d1, d2, done -/
def statusModel : Model where
  init := #[0, 0, 0, 0, 0]
  step := fun st i =>
    let cnt := st[0]!
    let b := i[0]!
    let valid := i[1]! != 0
    let sop := i[2]! != 0
    let n := fun (d : Nat) => (d + 256 - 48) % 256
    (#[(n st[1]! * 100 + n st[2]! * 10 + n st[3]!) % 65536, st[4]!],
     #[if sop then 1 else if valid then (cnt + 1) % 32 else cnt,
       if valid && cnt == 9 then b else st[1]!, if valid && cnt == 10 then b else st[2]!, if valid && cnt == 11 then b else st[3]!,
       if valid && cnt == 11 then 1 else 0])

def mkB (b : Nat) (v : Bool) : Row := #[b, if v then 1 else 0]
def mkS (b : Nat) (v s : Bool) : Row := #[b, if v then 1 else 0, if s then 1 else 0]

/-! ## Controls (no JIT) -/

def controls : IO Bool := do
  let mut ok := true
  ok := (← check "pure strings have the documented lengths 18 / 34" (getReq.length == 18 && okResp.length == 34)) && ok
  ok := (← check "pure status parse of 200 / 404" (statusOf okResp == 200 && statusOf (resp "404") == 404)) && ok
  ok := (← check "occurrences finds 'GET ' twice in 'GET GET /' and never in 'GE T'"
    (occurrences (ascii "GET GET /") == [0, 4] && (occurrences (ascii "GE T")).isEmpty)) && ok
  let em := emitModel 18 getReq
  let rows : Array Row := (Array.replicate 30 #[0]).set! 3 #[1]
  let tr := runModel em rows
  let be := fun (t : Array Row) => burstErrors "ctl" t 1 0 (some 2) (some 3) #[(3, getReq)]
  ok := (← check "burst checker accepts the model trace" (be tr).isEmpty) && ok
  ok := (← check "burst checker rejects a wrong byte" (!(be (tr.set! 9 (tr[9]!.set! 0 0x58))).isEmpty)) && ok
  ok := (← check "burst checker rejects a 19th valid cycle" (!(be (tr.set! 22 (tr[22]!.set! 1 1))).isEmpty)) && ok
  ok := (← check "burst checker rejects a missing last" (!(be (tr.set! 21 (tr[21]!.set! 2 0))).isEmpty)) && ok
  ok := (← check "burst checker rejects a start pulse one cycle late" (!(be (tr.set! 3 (tr[3]!.set! 3 0) |>.set! 4 (tr[4]!.set! 3 1))).isEmpty)) && ok
  ok := (← check "burst checker rejects a missing burst" (!(burstErrors "ctl" (Array.replicate 30 #[0, 0, 0, 0]) 1 0 (some 2) (some 3) #[(3, getReq)]).isEmpty)) && ok
  pure ok

/-! ## JIT runs -/

def pulseErrors (tr : Array Row) (col : Nat) (cycles : List Nat) : Array String := Id.run do
  let mut errs : Array String := #[]
  for c in [0:tr.size] do
    if (tr[c]![col]! != 0) != cycles.contains c && errs.size < 5 then
      errs := errs.push s!"cycle {c}: {if tr[c]![col]! != 0 then "unexpected pulse" else "missing pulse"}"
  return errs

def emitCase (h : JITHandle) (name : String) (n : Nat) (str : List Nat) (spacing : Nat) (count : Nat) : IO Bool := do
  let mut rows : Array Row := Array.replicate 4 #[0]
  let mut trigs : Array Nat := #[]
  for _ in [0:count] do
    trigs := trigs.push rows.size
    rows := rows.push #[1]
    rows := rows.append (Array.replicate (spacing - 1) #[0])
  rows := rows.append (Array.replicate (n + 6) #[0])
  let tr ← runJit h 4 rows
  let mut ok ← report s!"{name} spacing {spacing}: {count} bursts of {n}, {tr.size} cycles"
    (burstErrors name tr 1 0 (some 2) (some 3) (trigs.map fun t => (t, str)))
  ok := (← report s!"{name} spacing {spacing}: every output of every cycle = model"
    (diffRows #["byte", "valid", "last", "start"] (runModel (emitModel n str) rows) tr (normBurst 1 0))) && ok
  pure ok

def reqCase (h : JITHandle) (label : String) (gap : Nat) (streams : List (List Nat)) : IO Bool := do
  let mut rows : Array Row := Array.replicate 4 (mkB 0 false)
  let mut exp : List Nat := []
  let mut seed := 13
  for bs in streams do
    let base := rows.size
    let mut c := 0
    let mut idxCycles : List Nat := []
    for (b, k) in bs.zip (List.range bs.length) do
      if k > 0 then
        for _ in [0:gap] do
          seed := lcg seed
          rows := rows.push (mkB (rnd seed 256) false); c := c + 1
      idxCycles := idxCycles ++ [base + c]
      rows := rows.push (mkB b true); c := c + 1
    -- pulse one cycle after the space beat of every occurrence
    exp := exp ++ ((occurrences bs).map fun i => idxCycles[i + 3]! + 1)
    rows := rows.append (Array.replicate 4 (mkB 0x41 false))
  rows := rows.append (Array.replicate 6 (mkB 0 false))
  let tr ← runJit h 1 rows
  let mut ok ← report s!"req {label}: {exp.length} pulses for {streams.length} streams, {tr.size} cycles" (pulseErrors tr 0 exp)
  ok := (← report s!"req {label}: every output of every cycle = model" (diffRows #["gotRequest"] (runModel reqModel rows) tr)) && ok
  pure ok

def statusCase (h : JITHandle) (label : String) (gap : Nat) (resps : List (List Nat)) : IO Bool := do
  let mut s : Stream := {}
  s := s.idle mkS 4
  for p in resps do s := (s.packet mkS p gap).idle mkS 3
  s := s.idle mkS 6
  let tr ← runJit h 2 s.rows
  let pk := s.pkts.map fun p => (p.1, p.1 + 11 * (gap + 1), p.2.2)
  let mut ok ← report s!"status {label}: response level ({resps.length} responses, {tr.size} cycles)"
    (parserPacketErrors "status" tr pk 1 #[0] (fun bs => #[statusOf bs]))
  ok := (← report s!"status {label}: every output of every cycle = model"
    (diffRows #["status", "done"] (runModel statusModel s.rows) tr)) && ok
  pure ok

def randReq (seed : Nat) : List Nat :=
  match rnd seed 6 with
  | 0 | 1 => getReq
  | 2 => ascii "GET GET /"
  | 3 => ascii "GEGET GGET xGET GET "
  | 4 => (List.range 14).map fun k => [0x47, 0x45, 0x54, 0x20, 0x2F][rnd (lcg (seed + k)) 5]!
  | _ => (List.range 20).map fun k => rnd (lcg (seed + k * 977)) 256

def randResp (seed : Nat) : List Nat :=
  match rnd seed 4 with
  | 0 => okResp
  | 1 => resp "404"
  | 2 => (List.range 20).map fun k => rnd (lcg (seed + k * 977)) 256
  | _ => ascii "HTTP/1.0 " ++ [0x30 + rnd seed 10, 0x30 + rnd (lcg seed) 10, 0x30 + rnd (lcg (lcg seed)) 10] ++ ascii " OK\r\n\r\n"

def main : IO Unit := do
  IO.println "=== HTTP emitters / request parser / status parser — JIT co-sim ==="
  (← IO.getStdout).flush
  let mut ok ← controls
  let ge ← httpGetTop.Sim.load
  let re ← httpRespTop.Sim.load
  let rq ← httpReqTop.Sim.load
  let st ← httpStatusTop.Sim.load
  for sp in [19, 20, 40] do
    ok := (← emitCase ge.handle "get" 18 getReq sp 4) && ok
  for sp in [35, 36, 60] do
    ok := (← emitCase re.handle "resp" 34 okResp sp 4) && ok
  let streams := [getReq, ascii "POST / HTTP/1.0\r\n\r\n", ascii "GE T / HTTP/1.0", ascii "get / HTTP/1.0", ascii "GGET / HTTP/1.0",
                  ascii "GEGET / HTTP/1.0", ascii "xxGET / HTTP/1.0", ascii "GET", ascii "GET /index.html HTTP/1.0\r\n\r\n", ascii "ETGET ",
                  ascii "GET  / body GET z"]
  for gap in [0, 1, 3] do
    ok := (← reqCase rq.handle s!"gap={gap}" gap streams) && ok
  let resps := [okResp, resp "404", resp "500", resp "000", resp "999", resp "301", okResp]
  for gap in [0, 1, 3] do
    ok := (← statusCase st.handle s!"gap={gap}" gap resps) && ok
  -- live controls
  let (tr, _) := (← runJit ge.handle 4 ((Array.replicate 3 #[0]).push #[1] |>.append (Array.replicate 24 #[0])), 0)
  ok := (← check "live control: wrong string reference flagged on the real emitter trace"
    (!(burstErrors "ctl" tr 1 0 (some 2) (some 3) #[(3, ascii "GET / HTTP/1.1\r\n\r\n")]).isEmpty)) && ok
  ok := (← check "live control: burst expected one cycle late flagged on the real emitter trace"
    (!(burstErrors "ctl" tr 1 0 (some 2) (some 3) #[(4, getReq)]).isEmpty)) && ok
  let rrows : Array Row := (Array.replicate 3 (mkB 0 false)) ++ (getReq.toArray.map fun b => mkB b true) ++ Array.replicate 5 (mkB 0 false)
  let rtr ← runJit rq.handle 1 rrows
  ok := (← check "live control: pulse expected one cycle early flagged on the real parser trace"
    (!(pulseErrors rtr 0 [3 + 3]).isEmpty && (pulseErrors rtr 0 [3 + 4]).isEmpty)) && ok
  for sd in [61, 62, 63] do
    let mut sq := sd
    ok := (← randCase s!"get seed {sd}" ge.handle 4 (emitModel 18 getReq) #["byte", "valid", "last", "start"] (normBurst 1 0) #[("start", 3), ("valid", 1)]
      ((List.range 4000).toArray.map fun k => #[if rnd (lcg (sd + k * 7919)) 30 == 0 then 1 else 0])) && ok
    ok := (← randCase s!"resp seed {sd}" re.handle 4 (emitModel 34 okResp) #["byte", "valid", "last", "start"] (normBurst 1 0) #[("start", 3), ("valid", 1)]
      ((List.range 4000).toArray.map fun k => #[if rnd (lcg (sd * 3 + k * 7919)) 50 == 0 then 1 else 0])) && ok
    ok := (← randCase s!"req seed {sd}" rq.handle 1 reqModel #["gotRequest"] id #[("gotRequest", 0)]
      ((randRows (fun b v _ => mkB b v) randReq 4000 sd))) && ok
    ok := (← randCase s!"status seed {sd}" st.handle 2 statusModel #["status", "done"] id #[("done", 1)]
      (randRows mkS randResp 4000 sd)) && ok
    sq := sq + 1
  JIT.destroy ge.handle
  JIT.destroy re.handle
  JIT.destroy rq.handle
  JIT.destroy st.handle
  if !ok then
    IO.println "\nFAIL"
    IO.Process.exit 1
  IO.println "\nALL PASS"

end Sparkle.Tests.IP.Net.HttpHWJITTest
