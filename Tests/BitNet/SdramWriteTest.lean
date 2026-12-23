import Tests.BitNet.SdramBench

/-!
  SDRAM controller WRITE stream (write FIFO mode, `SdramParams.wFifo`): JIT controller `sdramTopW` against the violation-flagging model.
  Synthetic seeded data only.  What is shown (all simulated):
    1. a write request moves exactly the pushed words, in order, to the right addresses (column / bank / row boundaries, top of memory);
       the source may push with any pattern (always, 1/3, seeded 50 %, long pauses) because a WRITE burst is only issued when a whole burst is
       in the FIFO: no data underrun on the pins, zero SDRAM protocol violations;
    2. back-pressure: a source that pushes before the request is serviced is stopped by `wReady` at 16 words, nothing is lost;
    3. a burst is never started with fewer than 8 words in the FIFO (first WRITE command after the 8th word); a request with too few words
       is never partially written (no WRITE command, memory untouched);
    4. acceptance predicate + meta-controls; negative controls: the legacy controller (no FIFO) with a stalling source corrupts the data
       (detected), a model stricter by one cycle on tWR flags the controller's write-to-precharge spacing.
-/

open Sparkle.IP.BitNet.SDRAM
namespace Tests.BitNet.SdramW

open Tests.BitNet.Sdram

def mkDutFifo : IO Dut := do
  let sim ← sdramTopW.Sim.load
  return { step := fun rv rw ra rl wv wd sr dq => do
             Sparkle.Core.Sim.Sim.step sim
               ({ _gen_reqValid := bit rv, _gen_reqWriteIn := bit rw,
                  _gen_reqAddrIn := BitVec.ofNat 21 ra, _gen_reqLenIn := BitVec.ofNat 22 rl,
                  _gen_wValid := bit wv, _gen_wData := BitVec.ofNat 32 wd,
                  _gen_sReady := bit sr, _gen_dqIn := BitVec.ofNat 32 dq } : sdramTopW.Sim.SimInput)
             let o ← Sparkle.Core.Sim.Sim.read sim
             return o.out.toNat
         , destroy := sim.destroy }

def lcgNext (s : Nat) : Nat := (s * 1664525 + 1013904223) % 4294967296
def genWords (seed n : Nat) : Array UInt32 := Id.run do
  let mut s := seed
  let mut a := Array.mkEmpty n
  for _ in [0:n] do
    s := lcgNext s
    a := a.push (UInt32.ofNat s)
  return a

structure WRun where
  words : Array UInt32 := #[]
  viols : Array (Nat × Viol) := #[]
  cycles : Nat := 0
  timeout : Bool := false
  pushed : Nat := 0
  /-- cycle on which the k-th pushed word was accepted -/
  pushCyc : Array Nat := #[]
  /-- cycles in which the source wanted to push and `wReady` was low -/
  blocked : Nat := 0
  nWr : Nat := 0
  firstWr : Option Nat := none
  initDone : Nat := 0

/-- Run `reqs` in order (a read request waits until every earlier request is accepted).  The source pushes the words of all write requests,
    in order, in the cycles where `pushOk t` holds and the controller shows `wReady`; the request itself is offered right away. -/
def runW (dut : Dut) (m : Model) (reqs : Array Req) (pushOk : Nat → Bool) (ready : Nat → Bool) (maxCycles : Nat) : IO WRun := do
  let src : Array UInt32 := reqs.foldl (fun a r => if r.write then a ++ r.data else a) #[]
  let mut res : WRun := {}
  let mut ri := 0
  let mut wIdx := 0
  let mut t := 0
  let mut sawInit := false
  let mut quiet := 0
  let mut finished := false
  while t < maxCycles do
    let hasReq := ri < reqs.size
    let rq : Req := if hasReq then reqs[ri]! else { write := false, addr := 0, len := 0 }
    let wv := pushOk t && wIdx < src.size
    let wd : Nat := if wIdx < src.size then (src[wIdx]!).toNat else 0
    let dqv := (← m.dq).toNat
    let sr := ready t
    let o ← dut.step hasReq rq.write rq.addr rq.len wv wd sr dqv
    if wv && oWReady o then
      wIdx := wIdx + 1
      res := { res with pushCyc := res.pushCyc.push t }
    if wv && !oWReady o then res := { res with blocked := res.blocked + 1 }
    if hasReq && oReqReady o then ri := ri + 1
    if oSValid o && sr then res := { res with words := res.words.push (UInt32.ofNat (oSData o)) }
    if oInit o && !sawInit then
      sawInit := true
      res := { res with initDone := t }
    if oCmd o == 4 && res.firstWr.isNone then res := { res with firstWr := some t }
    m.step { cmd := oCmd o, ba := oBa o, addr := oAddr o, oe := oOe o, dq := oDqOut o }
    t := t + 1
    if ri ≥ reqs.size && oDone o && wIdx == src.size then
      quiet := quiet + 1
      if quiet ≥ 24 then
        finished := true
        break
    else quiet := 0
  let st ← m.st.get
  return { res with cycles := t, timeout := !finished, viols := st.viols, nWr := st.nWr, pushed := wIdx }

def fail (ok : IO.Ref Bool) (msg : String) : IO Unit := do IO.println s!"    FAIL: {msg}"; ok.set false
def check (ok : IO.Ref Bool) (c : Bool) (msg : String) : IO Unit := if c then IO.println s!"    ok: {msg}" else fail ok msg

/-- Acceptance: exact read-back, zero violations, no timeout, every pushed word accepted, the expected number of WRITE bursts. -/
def accept (r : WRun) (expected : Array UInt32) (nPushed nWrBursts : Nat) : Bool :=
  !r.timeout && r.viols.isEmpty && r.words == expected && r.pushed == nPushed && r.nWr == nWrBursts

/-- The read-back of what the writes should have stored (memory image of the model compared too). -/
def memEq (m : Model) (writes : Array (Nat × Array UInt32)) : IO Bool := do
  let mem ← m.mem.get
  return writes.all fun (a, d) => (List.range d.size).all fun i => mem[a + i]! == d[i]!

def writesA : Array (Nat × Array UInt32) :=
  #[(248, genWords 11 40), (1016, genWords 12 64), (2097120, genWords 13 32), (5000, genWords 14 8)]

def reqsFor (ws : Array (Nat × Array UInt32)) : Array Req :=
  (ws.map fun (a, d) => ({ write := true, addr := a, len := d.size, data := d } : Req)) ++
  (ws.map fun (a, d) => ({ write := false, addr := a, len := d.size } : Req))

def expectedRead (ws : Array (Nat × Array UInt32)) : Array UInt32 := ws.foldl (fun a (_, d) => a ++ d) #[]
def nBursts (ws : Array (Nat × Array UInt32)) : Nat := ws.foldl (fun a (_, d) => a + d.size / 8) 0

def lcgBit (seed t : Nat) : Bool := (lcgNext (seed + t * 7919)) / 65536 % 2 == 0

def main' : IO UInt32 := do
  let ok ← IO.mkRef true
  let p := defaultParams
  IO.println "=== SDRAM write stream (write FIFO) ==="
  -- 1. round trip with several source patterns
  IO.println "(1) write then read back, source push patterns; writes at 248 (column edge), 1016 (row/bank edge), top of memory, 5000"
  let pats : List (String × (Nat → Bool)) :=
    [ ("always", fun _ => true), ("1 of 3", fun t => t % 3 == 0), ("seeded 50%", lcgBit 5), ("bursts: 20 on / 150 off", fun t => t % 170 < 20) ]
  for (nm, pf) in pats do
    let m ← Model.new p
    let dut ← mkDutFifo
    let r ← runW dut m (reqsFor writesA) pf (fun _ => true) 400000
    dut.destroy
    let exp := expectedRead writesA
    check ok (accept r exp exp.size (nBursts writesA)) s!"pattern {nm}: read-back exact ({r.words.size} words), {r.nWr} WRITE bursts, {r.viols.size} violations, {r.cycles} cycles"
    check ok (← memEq m writesA) s!"pattern {nm}: model memory holds every written word"
  -- 2. back-pressure
  IO.println "(2) back-pressure: the source pushes from cycle 0, long before the controller is initialised"
  do
    let m ← Model.new p
    let dut ← mkDutFifo
    let ws := #[(0, genWords 21 64)]
    let r ← runW dut m (reqsFor ws) (fun _ => true) (fun _ => true) 400000
    dut.destroy
    let before := r.pushCyc.filter (· < r.initDone)
    check ok (before.size == 16) s!"{before.size} words accepted during the {r.initDone}-cycle initialisation = the FIFO depth 16; the source was blocked in {r.blocked} cycles"
    check ok (accept r (expectedRead ws) 64 8) "all 64 words arrived in order after the controller started, 0 violations"
  -- 3. a burst only with a whole burst in the FIFO
  IO.println "(3) a WRITE burst needs 8 words in the FIFO; a short request is never partially written"
  do
    let m ← Model.new p
    let dut ← mkDutFifo
    let ws := #[(64, genWords 31 16)]
    -- push 4 words, pause 400 cycles (past the initialisation), push the rest
    let pf := fun t => t < 4 || t ≥ 22000
    let r ← runW dut m (reqsFor ws) pf (fun _ => true) 400000
    dut.destroy
    let w8 := r.pushCyc[7]?.getD 0
    check ok (r.firstWr.getD 0 > w8) s!"first WRITE command at cycle {r.firstWr.getD 0}, after the 8th word was accepted (cycle {w8})"
    check ok (accept r (expectedRead ws) 16 2) "data exact, 0 violations"
  do
    let m ← Model.new p
    let dut ← mkDutFifo
    let ws := #[(64, genWords 32 16)]
    let pf := fun t => t < 4
    let r ← runW dut m #[{ write := true, addr := 64, len := 16, data := ws[0]!.2 }] pf (fun _ => true) 60000
    dut.destroy
    let mem ← m.mem.get
    check ok (r.timeout && r.nWr == 0 && r.firstWr.isNone) s!"only 4 of 16 words pushed: no WRITE command issued ({r.nWr}), request stays pending (timeout expected)"
    check ok ((List.range 16).all fun i => mem[64 + i]! == 0) "memory untouched"
    check ok r.viols.isEmpty "no protocol violation while waiting"
  -- 4. meta-controls on the acceptance predicate
  IO.println "(4) acceptance predicate: meta-controls (each mutated record must be rejected)"
  let m0 ← Model.new p
  let dut0 ← mkDutFifo
  let base ← runW dut0 m0 (reqsFor writesA) (fun _ => true) (fun _ => true) 400000
  dut0.destroy
  let exp := expectedRead writesA
  let nb := nBursts writesA
  check ok (accept base exp exp.size nb) "good record accepted"
  let metas : List (String × WRun) :=
    [ ("dropped word", { base with words := base.words.eraseIdx! 5 }), ("duplicated word", { base with words := base.words.insertIdx! 5 base.words[5]! })
    , ("swapped neighbours", { base with words := (base.words.set! 7 base.words[8]!).set! 8 base.words[7]! })
    , ("flipped bit", { base with words := base.words.set! 9 (base.words[9]! ^^^ 1) }), ("extra word", { base with words := base.words.push 0 })
    , ("one violation", { base with viols := #[(1, Viol.tWR)] }), ("timeout", { base with timeout := true })
    , ("a pushed word lost", { base with pushed := base.pushed - 1 }), ("one WRITE burst too many", { base with nWr := base.nWr + 1 }) ]
  for (nm, r) in metas do
    check ok (!(accept r exp exp.size nb)) s!"meta-control rejected: {nm}"
  -- 5. negative controls
  IO.println "(5) negative controls"
  do
    -- legacy controller (the source must supply data in every wReady cycle) with a stalling source: data corrupted
    let m ← Model.new p
    let dut ← mkDutGood
    let wsA := #[(248, genWords 41 40)]
    let r ← runW dut m (reqsFor wsA) (fun t => t % 3 == 0) (fun _ => true) 400000
    dut.destroy
    check ok (!(accept r (expectedRead wsA) 40 5)) s!"legacy (no FIFO) controller + stalling source is detected (read-back differs or violations: words equal={r.words == expectedRead wsA}, violations {r.viols.size})"
  do
    -- a model stricter than the controller by one cycle on tWR
    let m ← Model.new { p with tWR := p.tWR + 1 }
    let dut ← mkDutFifo
    let r ← runW dut m (reqsFor writesA) (fun _ => true) (fun _ => true) 400000
    dut.destroy
    check ok (r.viols.any (fun (_, v) => v == Viol.tWR)) s!"model with tWR+1 flags the write-to-precharge spacing ({r.viols.size} violations)"
    check ok (!(accept r exp exp.size nb)) "and the acceptance predicate rejects that run"
  let good ← ok.get
  IO.println s!"\nbitnet-sdram-write-test: {if good then "ALL PASS" else "FAILURES"}"
  return (if good then 0 else 1)

end Tests.BitNet.SdramW

def main : IO UInt32 := Tests.BitNet.SdramW.main'
