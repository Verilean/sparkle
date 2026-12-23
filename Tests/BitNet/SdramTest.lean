import Tests.BitNet.SdramBench

/-!
  SDRAM controller + stream reader tests (JIT controller against the violation-flagging model).
  Everything is synthetic and seeded; nothing is read from disk.
-/

open Sparkle.IP.BitNet.SDRAM
namespace Tests.BitNet.Sdram

def lcgNext (s : Nat) : Nat := (s * 1664525 + 1013904223) % 4294967296

/-- Seeded synthetic words. -/
def genWords (seed n : Nat) : Array UInt32 := Id.run do
  let mut s := seed
  let mut a := Array.mkEmpty n
  for _ in [0:n] do
    s := lcgNext s
    a := a.push (UInt32.ofNat s)
  return a

/-- Test reporting: a failure flips the flag and prints the reason. -/
def fail (ok : IO.Ref Bool) (msg : String) : IO Unit := do
  IO.println s!"    FAIL: {msg}"
  ok.set false

def check (ok : IO.Ref Bool) (c : Bool) (msg : String) : IO Unit := do
  if c then IO.println s!"    ok: {msg}" else fail ok msg

/-! ### Acceptance predicate -/

/-- Exact data, order and count; no protocol violation; no timeout. -/
def accept (r : RunResult) (expected : Array UInt32) : Bool :=
  !r.timeout && r.viols.isEmpty && r.words.size == expected.size && r.words == expected

/-- Run on a fresh DUT and model. -/
def runFresh (mk : IO Dut) (p : SdramParams) (reqs : Array Req) (ready : Nat → Bool)
    (maxCycles : Nat) (minCycles : Nat := 0) : IO (RunResult × Model) := do
  let m ← Model.new p
  let dut ← mk
  let r ← run dut m reqs ready maxCycles minCycles
  dut.destroy
  return (r, m)

def always (_ : Nat) : Bool := true

/-! ### (1) power-up sequence -/

def testInit (ok : IO.Ref Bool) : IO Unit := do
  IO.println "(1) init sequence"
  let p := defaultParams
  let (r, m) ← runFresh mkDutGood p #[] always 30000 (minCycles := p.initWait + 400)
  let cl ← m.cmds
  IO.println s!"    commands: {cl.size}, first {(cl.extract 0 3).toList}, init done at cycle {r.initDoneCyc}"
  -- the window after the init sequence is `refInterval`-dependent: at a short refresh interval (40.5 MHz profile: 283 cycles) periodic refreshes may already follow; they must be AUTO REFRESH only
  check ok (cl.size ≥ 1 + p.initRefreshes + 1 && (cl.extract (1 + p.initRefreshes + 1) cl.size).all (·.2 == 1)) s!"{cl.size} commands: the init sequence (1 PRE + {p.initRefreshes} REF + 1 MRS), then only periodic AUTO REFRESH"
  check ok (cl[0]!.2 == 2 && cl[0]!.1 ≥ p.initWait) s!"first command is PRECHARGE after the {p.initWait}-cycle wait (cycle {cl[0]!.1})"
  let refs := cl.extract 1 (1 + p.initRefreshes)
  check ok (refs.all (·.2 == 1)) "AUTO REFRESH x N follows"
  let spaced := (List.range (refs.size - 1)).all fun i => refs[i+1]!.1 - refs[i]!.1 ≥ p.tRFC
  check ok spaced s!"refreshes spaced by at least tRFC={p.tRFC}"
  check ok (cl[1 + p.initRefreshes]!.2 == 0) "MODE REGISTER SET last"
  check ok (r.initDoneCyc ≥ cl[1 + p.initRefreshes]!.1 && r.initDoneCyc < cl[1 + p.initRefreshes]!.1 + 5) s!"initDone with the MRS cycle (cycle {r.initDoneCyc})"
  check ok r.viols.isEmpty s!"no protocol violation ({← m.summary})"
  check ok (!r.timeout) "no timeout"

/-! ### (2) write then read, row / bank boundaries -/

/-- Reference memory image of a set of (addr, data) writes (later writes win). -/
def refImage (writes : Array (Nat × Array UInt32)) : Std.HashMap Nat UInt32 := Id.run do
  let mut h : Std.HashMap Nat UInt32 := {}
  for (a, d) in writes do
    for i in [0:d.size] do h := h.insert (a + i) d[i]!
  return h

def testRoundTrip (ok : IO.Ref Bool) : IO Unit := do
  IO.println "(2) write-then-read, seeded random data across column / bank / row boundaries"
  let p := defaultParams
  -- region starts: unaligned to a row (248 = 256 - 8), top of memory, a deep row
  let regions : Array (Nat × Nat × Nat) := #[(248, 3000 / 8 * 8, 101), (2 ^ 21 - 1024, 1024, 202), (1000 * 1024 + 512, 1536, 303), (4096 + 8, 8, 404)]
  let writes := regions.map fun (a, n, sd) => (a, genWords sd n)
  let img := refImage writes
  let mut reqs : Array Req := writes.map fun (a, d) => { write := true, addr := a, len := d.size, data := d }
  -- read each region back, then odd sub-ranges (aligned to the burst, crossing a bank boundary)
  for (a, n, _) in regions do reqs := reqs.push { write := false, addr := a, len := n }
  reqs := reqs.push { write := false, addr := 256 - 16, len := 40 }
  reqs := reqs.push { write := false, addr := 1024 * 3 + 256 * 3 + 240, len := 32 }
  let (r, m) ← runFresh mkDutGood p reqs always 120000
  -- expected read stream: the concatenation of the read requests
  let mut exp : Array UInt32 := #[]
  for q in reqs do
    if !q.write then
      for i in [0:q.len] do exp := exp.push (img.getD (q.addr + i) 0)
  IO.println s!"    {writes.size} writes, {reqs.size - writes.size} reads, {exp.size} words streamed in {r.cycles} cycles"
  check ok (accept r exp) "stream equals the written data (exact data, order, count; no violation; no timeout)"
  check ok (r.words.size == exp.size) s!"word count {r.words.size} = {exp.size}"
  -- the write path on its own: model memory holds the written words
  let mut bad := 0
  for (a, d) in writes do
    for i in [0:d.size] do
      if (← m.peek (a + i)) != d[i]! then bad := bad + 1
  check ok (bad == 0) s!"model memory holds every written word ({bad} mismatches)"
  -- all four banks and several rows were activated
  check ok (r.nAct ≥ 8 + 8) s!"{r.nAct} ACTIVATE, {r.nPre} PRECHARGE (row changes across the regions)"
  check ok (r.rdLastSeen == r.acceptCyc.size - writes.size) s!"rdLast seen once per read request ({r.rdLastSeen})"
  check ok r.viols.isEmpty s!"no violation ({← m.summary})"

/-! ### (3) consumer back-pressure -/

def testBackpressure (ok : IO.Ref Bool) : IO Unit := do
  IO.println "(3) back-pressure"
  let p := defaultParams
  let n := 4096
  let d := genWords 55 n
  let reqs : Array Req := #[{ write := true, addr := 16384, len := n, data := d }, { write := false, addr := 16384, len := n }]
  let randRdy : Nat → Bool := fun t => (lcgNext (t * 7919 + 13) / 65536) % 2 == 0
  let pats : Array (String × (Nat → Bool)) :=
    #[("ready 1 of 3 cycles", fun t => t % 3 == 0), ("seeded random 50%", randRdy),
      ("ready 1 of 16 cycles", fun t => t % 16 == 0)]
  for (name, rdy) in pats do
    let (r, m) ← runFresh mkDutGood p reqs rdy 400000
    check ok (accept r d) s!"{name}: exact data / order / count, no violation, no timeout ({r.cycles} cycles)"
    let _ := m
  -- a long full stall, started relative to the first READ command: the buffer fills, READ issue stops,
  -- refresh continues, nothing is lost. A calibration run (consumer always ready) finds the first READ.
  let (r0, _) ← runFresh mkDutGood p reqs always 400000
  let c0 := r0.rdCmdCyc[0]!
  let stallLo := c0 + 40
  let stallHi := stallLo + 1500
  let stall : Nat → Bool := fun t => !(t ≥ stallLo && t < stallHi)
  let (r, m) ← runFresh mkDutGood p reqs stall 400000
  check ok (accept r d) s!"1500-cycle stall: exact data ({r.cycles} cycles)"
  check ok (r.rdCmdCyc[0]! == c0) s!"stall run is identical to the calibration run up to the stall (first READ at cycle {c0}, stall [{stallLo}, {stallHi}))"
  let rdBefore := r.rdCmdCyc.filter (· < stallLo)
  check ok (rdBefore.size ≥ 2) s!"READs happened before the stall began: {rdBefore.size} bursts in the 40 cycles after the first READ"
  let consumedBefore := (r.wordCyc.filter (· < stallLo)).size
  let consumedIn := (r.wordCyc.filter fun c => c ≥ stallLo && c < stallHi).size
  check ok (consumedIn == 0) s!"no word consumed during the stall ({consumedIn})"
  let rdIn := r.rdCmdCyc.filter fun c => c ≥ stallLo && c < stallHi
  let wordsIn := (r.rdValidCyc.filter (· < stallHi)).size
  -- full-buffer evidence: words that entered the buffer by the end of the stall = consumed + 32 (capacity)
  IO.println s!"    evidence: consumed before stall {consumedBefore}; words entered buffer by stall end {wordsIn}; READ bursts issued in the stall {rdIn.size}; last READ at cycle {rdIn.back?.getD 0}"
  let occFull := wordsIn - consumedBefore
  check ok (occFull ≤ 32 && occFull + p.burstLen > 32) s!"buffer full at the stall end: occupancy {occFull} words (= {wordsIn} in - {consumedBefore} consumed), free {32 - occFull} < one burst ({p.burstLen}): READ credit exhausted"
  check ok ((r.rdCmdCyc.filter (· < stallHi)).size * p.burstLen == wordsIn) s!"every READ issued by the stall end has delivered its data (nothing in flight, so the buffer content equals the reservation)"
  check ok (rdIn.size ≤ 4) s!"at most 4 bursts issued after the stall began: {rdIn.size}"
  let lastRd := rdIn.back?.getD stallLo
  check ok (lastRd < stallLo + 100) s!"READ issue stopped early in the stall (last READ at +{lastRd - stallLo}, none in the remaining {stallHi - lastRd} cycles)"
  let refIn := ((← m.cmds).filter fun (c, k) => k == 1 && c ≥ stallLo && c < stallHi).size
  check ok (refIn ≥ 1500 / 700) s!"refresh continued during the stall: {refIn} REF commands (>= {1500 / 700})"
  let after := r.rdCmdCyc.filter (· ≥ stallHi)
  check ok (after.size > 0 && after[0]! ≥ stallHi) s!"READ issue resumed after release (first at cycle {after[0]!})"

/-! ### (3b) `done` is never high before the work is finished (checked on every cycle) -/

def testDone (ok : IO.Ref Bool) : IO Unit := do
  IO.println "(3b) done: no early completion on any cycle (read word consumed / last DQ beat driven)"
  let p := defaultParams
  let d8 := genWords 5 8
  let d64 := genWords 6 64
  let cases : Array (String × Array Req × (Nat → Bool) × Bool × Bool) := #[
    ("1-burst READ", #[{ write := false, addr := 0, len := 8 }], always, true, false),
    ("1-burst READ, consumer ready 1 of 5", #[{ write := false, addr := 0, len := 8 }], (fun t => t % 5 == 0), true, false),
    ("1-burst WRITE", #[{ write := true, addr := 0, len := 8, data := d8 }], always, false, true),
    ("8-burst READ", #[{ write := false, addr := 256, len := 64 }], always, true, false),
    ("8-burst WRITE", #[{ write := true, addr := 256, len := 64, data := d64 }], always, false, true),
    ("WRITE 64 then READ 64 back", #[{ write := true, addr := 512, len := 64, data := d64 }, { write := false, addr := 512, len := 64 }], (fun t => t % 3 == 0), true, true)]
  for (name, reqs, rdy, hasRd, hasWr) in cases do
    let (r, m) ← runFresh mkDutGood p reqs rdy 60000
    check ok (!r.timeout && r.viols.isEmpty) s!"{name}: completes, no violation ({← m.summary})"
    check ok r.earlyDone.isEmpty s!"{name}: done never high with work outstanding ({r.earlyDone.size} early cycles)"
    if hasRd then check ok (r.firstDoneAfter > r.lastWordCyc) s!"{name}: first done (cycle {r.firstDoneAfter}) after the last stream word (cycle {r.lastWordCyc})"
    if hasWr then check ok (r.firstDoneAfter > r.lastBeatCyc) s!"{name}: first done (cycle {r.firstDoneAfter}) after the last DQ beat (cycle {r.lastBeatCyc})"
    -- negative control: the superseded done condition must be caught on the same stimulus
    let m2 ← Model.new p
    let old ← mkDutOldDone
    let ro ← run old m2 reqs rdy 60000
    old.destroy
    -- (a multi-burst READ masks the old glitch: earlier bursts keep `rsv` non-zero; not a required detection)
    if name == "8-burst READ" then
      IO.println s!"    note: {name}: old done early cycles {ro.earlyDone.size} (glitch masked by earlier bursts, not required)"
    else
      check ok (!ro.earlyDone.isEmpty) s!"{name}: control with the old done condition detected ({ro.earlyDone.size} early cycles, first at {ro.earlyDone[0]?.getD 0})"
  -- the control is meaningful for each of the 1-burst cases specifically
  let m3 ← Model.new p
  let old ← mkDutOldDone
  let r1 ← run old m3 #[{ write := false, addr := 0, len := 8 }] always 60000
  old.destroy
  check ok (r1.earlyDone.size ≥ 1 && r1.earlyDone[0]! < r1.lastWordCyc) s!"old done, 1-burst READ: high at cycle {r1.earlyDone[0]?.getD 0}, before the last word (cycle {r1.lastWordCyc})"
  let m4 ← Model.new p
  let old2 ← mkDutOldDone
  let r2 ← run old2 m4 #[{ write := true, addr := 0, len := 8, data := d8 }] always 60000
  old2.destroy
  check ok (r2.earlyDone.size ≥ 1 && r2.earlyDone[0]! < r2.lastBeatCyc) s!"old done, 1-burst WRITE: high at cycle {r2.earlyDone[0]?.getD 0}, before the last DQ beat (cycle {r2.lastBeatCyc})"

/-! ### (4) acceptance predicate and its meta-controls -/

def testAcceptance (ok : IO.Ref Bool) : IO Unit := do
  IO.println "(4) acceptance predicate: the good run is accepted, every mutated run must be rejected"
  let p := defaultParams
  let n := 512
  let d := genWords 77 n
  let reqs : Array Req := #[{ write := true, addr := 0, len := n, data := d }, { write := false, addr := 0, len := n }]
  let (r, _) ← runFresh mkDutGood p reqs always 60000
  check ok (accept r d) "unmodified run accepted"
  let w := r.words
  let mutants : Array (String × RunResult) := #[
    ("dropped word", { r with words := w.eraseIdx! 100 }),
    ("duplicated word", { r with words := (w.extract 0 100).push w[99]! ++ w.extract 100 w.size }),
    ("swapped neighbours", { r with words := (w.set! 40 w[41]!).set! 41 w[40]! }),
    ("one extra word", { r with words := w.push 0 }),
    ("one missing word at the end", { r with words := w.pop }),
    ("flipped bit", { r with words := w.set! 7 (w[7]! ^^^ 1) }),
    ("no words at all", { r with words := #[] }),
    ("timeout flag", { r with timeout := true }),
    ("one injected violation", { r with viols := #[(1, .tRCD)] }),
    ("rotated order", { r with words := w.extract 1 w.size ++ w.extract 0 1 })]
  for (name, mu) in mutants do
    check ok (!accept mu d) s!"meta-control rejected: {name}"

/-! ### (5) crafted command traces: every violation class is caught -/

/-- Drive the model directly: `nops` idle cycles, then one command. -/
def nops (m : Model) (n : Nat) : IO Unit := do
  for _ in [0:n] do m.step { cmd := 7, ba := 0, addr := 0, oe := false, dq := 0 }

def issue (m : Model) (cmd ba addr : Nat) (oe : Bool := false) (dq : Nat := 0) : IO Unit :=
  m.step { cmd, ba, addr, oe, dq }

/-- Command after `gap - 1` idle cycles (gap = distance in cycles to the previous command). -/
def after (m : Model) (gap : Nat) (cmd ba addr : Nat) (oe : Bool := false) : IO Unit := do
  nops m (gap - 1)
  issue m cmd ba addr oe

/-- A legal power-up: wait, PRECHARGE ALL, N refreshes, MODE REGISTER SET. -/
def legalInit (m : Model) (settle : Bool := true) : IO Unit := do
  let p := m.p
  nops m p.initWait
  issue m 2 0 1024
  after m p.tRP 1 0 0
  for _ in [0:p.initRefreshes - 1] do after m p.tRFC 1 0 0
  after m p.tRFC 0 0 p.modeWord
  if settle then nops m p.tMRD

structure Craft where
  name : String
  cls : Viol
  params : SdramParams → SdramParams := id
  /-- the trace; `bad` shortens the critical gap by one cycle (or breaks the rule) -/
  trace : Model → Bool → IO Unit

def crafts : Array Craft := #[
  { name := "RD before tRCD", cls := .tRCD, trace := fun m bad => do
      let p := m.p
      issue m 3 0 5; after m (if bad then p.tRCD - 1 else p.tRCD) 5 0 0 },
  { name := "ACT before tRP", cls := .tRP, trace := fun m bad => do
      let p := m.p
      issue m 3 0 5; after m p.tRAS 2 0 0; after m (if bad then p.tRP - 1 else p.tRP) 3 0 6 },
  { name := "ACT before tRC", cls := .tRC, params := fun p => { p with tRC := 12 }, trace := fun m bad => do
      let p := m.p
      issue m 3 0 5; after m p.tRAS 2 0 0; after m (if bad then 12 - p.tRAS - 1 else 12 - p.tRAS) 3 0 6 },
  { name := "PRE before tRAS", cls := .tRAS, trace := fun m bad => do
      let p := m.p
      issue m 3 0 5; after m (if bad then p.tRAS - 1 else p.tRAS) 2 0 0 },
  { name := "PRE before tWR", cls := .tWR, params := fun p => { p with tWR := 4 }, trace := fun m bad => do
      let p := m.p
      issue m 3 0 5; after m p.tRCD 4 0 0 true
      for _ in [0:p.burstLen - 1] do issue m 7 0 0 true
      -- last data was one cycle ago; PRE after tWR (legal) or one cycle earlier
      nops m (if bad then p.tWR - 2 else p.tWR - 1); issue m 2 0 0 },
  { name := "command before tMRD", cls := .tMRD, trace := fun m bad => do
      let p := m.p
      -- (init without the final settle is built by the caller: see `runCraft`)
      nops m (if bad then p.tMRD - 2 else p.tMRD - 1); issue m 3 0 5 },
  { name := "ACT before tRFC", cls := .tRFC, trace := fun m bad => do
      let p := m.p
      issue m 1 0 0; after m (if bad then p.tRFC - 1 else p.tRFC) 3 0 5 },
  { name := "PRE before read burst done", cls := .readTrunc, trace := fun m bad => do
      let p := m.p
      issue m 3 0 5; after m p.tRCD 5 0 0; after m (if bad then p.burstLen - 1 else p.burstLen) 2 0 0 },
  { name := "READ to a closed row", cls := .rowClosed, trace := fun m bad => do
      if bad then issue m 5 0 0
      else do issue m 3 0 5; after m m.p.tRCD 5 0 0 },
  { name := "ACT to an open bank", cls := .rowOpen, trace := fun m bad => do
      let p := m.p
      issue m 3 0 5
      if bad then after m p.tRC 3 0 6
      else do after m p.tRAS 2 0 0; after m p.tRP 3 0 6 },
  { name := "no refresh within refMaxGap", cls := .refreshMissed, trace := fun m bad => do
      issue m 1 0 0
      nops m (if bad then m.p.refMaxGap + 10 else m.p.refMaxGap - 100) },
  { name := "REFRESH with an open bank", cls := .refBankOpen, trace := fun m bad => do
      let p := m.p
      issue m 3 0 5
      if bad then after m p.tRC 1 0 0
      else do after m p.tRAS 2 0 0; after m p.tRP 1 0 0 },
  { name := "burst overlap", cls := .burstOverlap, trace := fun m bad => do
      let p := m.p
      issue m 3 0 5; after m p.tRCD 5 0 0; after m (if bad then p.burstLen - 1 else p.burstLen) 5 0 8 },
  { name := "WRITE while read data on the bus", cls := .dqContention, trace := fun m bad => do
      let p := m.p
      issue m 3 0 5; after m p.tRCD 5 0 0
      -- read data occupies the bus until RD + CL + BL - 1
      let g := if bad then p.cl + p.burstLen - 1 else p.cl + p.burstLen
      after m g 4 0 8 true
      for _ in [0:p.burstLen - 1] do issue m 7 0 0 true },
  { name := "WRITE beat without driven data", cls := .writeData, trace := fun m bad => do
      let p := m.p
      issue m 3 0 5; after m p.tRCD 4 0 0 (!bad)
      for _ in [0:p.burstLen - 1] do issue m 7 0 0 true } ]

/-- Init-phase and mode-register violations need their own prologue. -/
def runCraftInit (name : String) (cls : Viol) (go : Model → IO Unit) : IO (Nat × String) := do
  let m ← Model.new defaultParams
  go m
  return (← m.count cls, ← m.summary)

def runCraft (c : Craft) (bad : Bool) : IO (Nat × Nat × String) := do
  let m ← Model.new (c.params defaultParams)
  legalInit m (settle := c.cls != .tMRD)
  -- tMRD: the trace itself waits tMRD-1 / tMRD-2 idle cycles after MRS
  if c.cls == .refreshMissed then pure () else pure ()
  c.trace m bad
  -- let any pending write beats / deadline settle
  nops m 3
  return (← m.count c.cls, ← m.total, ← m.summary)

def testCrafted (ok : IO.Ref Bool) : IO Unit := do
  IO.println "(5) crafted command traces (model alone): each class flagged on the bad trace, none on the legal twin"
  for c in crafts do
    let (_, totGood, sg) ← runCraft c false
    let (n, tot, sb) ← runCraft c true
    check ok (totGood == 0) s!"{c.name} [{c.cls.name}]: legal twin clean ({sg})"
    check ok (n ≥ 1) s!"{c.name} [{c.cls.name}]: bad trace flagged ({sb}; total {tot})"
  -- init violations
  let (n1, s1) ← runCraftInit "early" .initEarly fun m => do
    nops m 100; issue m 2 0 1024
  check ok (n1 ≥ 1) s!"command during the power-up wait [initEarly]: flagged ({s1})"
  let (n2, s2) ← runCraftInit "act first" .initOrder fun m => do
    nops m m.p.initWait; issue m 3 0 5
  check ok (n2 ≥ 1) s!"ACTIVATE during init [initOrder]: flagged ({s2})"
  let (n3, s3) ← runCraftInit "mrs early" .initOrder fun m => do
    nops m m.p.initWait; issue m 2 0 1024; after m m.p.tRP 1 0 0; after m m.p.tRFC 0 0 m.p.modeWord
  check ok (n3 ≥ 1) s!"MODE REGISTER SET after only one refresh [initOrder]: flagged ({s3})"
  let (n4, s4) ← runCraftInit "mode" .modeBad fun m => do
    nops m m.p.initWait; issue m 2 0 1024
    for _ in [0:m.p.initRefreshes] do after m m.p.tRFC 1 0 0
    after m m.p.tRFC 0 0 (16 * 5)
  check ok (n4 ≥ 1) s!"mode register with CAS latency 5 [modeBad]: flagged ({s4})"

/-! ### (6) negative controls on the real controller: model configs stricter than the controller,
and a controller that skips ACTIVATE -/

/-- Workload: write 1536 words, read them back, then alternate short reads between two rows of
bank 0 (so ACTIVATE / PRECHARGE spacing is exercised), long enough to cross several refreshes. -/
def workload : Array Req := Id.run do
  let d := genWords 31 1536
  let mut reqs : Array Req := #[{ write := true, addr := 0, len := 1536, data := d },
                                { write := false, addr := 0, len := 1536 }]
  for _ in [0:6] do
    reqs := reqs.push { write := false, addr := 0, len := 8 }
    reqs := reqs.push { write := false, addr := 1024 * 5, len := 8 }
  -- a second long read so the refresh deadline is crossed several times
  reqs := reqs.push { write := false, addr := 0, len := 1536 }
  return reqs

def workloadExpected : Array UInt32 := Id.run do
  let d := genWords 31 1536
  let mut e := d
  for _ in [0:6] do
    e := e ++ d.extract 0 8 ++ Array.replicate 8 (0 : UInt32)
  return e ++ d

def testControls (ok : IO.Ref Bool) : IO Unit := do
  IO.println "(6) negative controls on the real controller (workload: write, read, row ping-pong, read)"
  let p := defaultParams
  let (r0, m0) ← runFresh mkDutGood p workload always 200000
  check ok (accept r0 workloadExpected) s!"baseline (model = controller parameters) accepted ({r0.cycles} cycles, violations {← m0.summary})"
  check ok (r0.nRef ≥ p.initRefreshes + 2) s!"baseline crosses refresh deadlines ({r0.nRef} REF incl. {p.initRefreshes} init)"
  let variants : Array (String × Viol × SdramParams) := #[
    ("model tRCD+1", .tRCD, { p with tRCD := p.tRCD + 1 }),
    ("model tRP+1", .tRP, { p with tRP := p.tRP + 1 }),
    ("model tRC=15", .tRC, { p with tRC := 15 }),
    ("model tRAS=12", .tRAS, { p with tRAS := 12 }),
    ("model tWR+1", .tWR, { p with tWR := p.tWR + 1 }),
    ("model tMRD+1", .tMRD, { p with tMRD := p.tMRD + 1 }),
    ("model tRFC+1", .tRFC, { p with tRFC := p.tRFC + 1 }),
    ("model refMaxGap=refInterval/2 (< controller interval)", .refreshMissed, { p with refMaxGap := p.refInterval / 2 }),
    ("model needs 1000 more power-up cycles", .initEarly, { p with initWait := p.initWait + 1000 }),
    ("model needs 9 init refreshes", .initOrder, { p with initRefreshes := p.initRefreshes + 1 })]
  for (name, cls, mp) in variants do
    let (r, m) ← runFresh mkDutGood mp workload always 200000
    let n ← m.count cls
    check ok (n ≥ 1 && !accept r workloadExpected) s!"{name}: {cls.name} flagged ({← m.summary}); acceptance rejects"
  -- controller bug: never issues ACTIVATE
  let (rb, mb) ← runFresh mkDutNoAct p workload always 60000
  let n ← mb.count .rowClosed
  check ok (n ≥ 1 && !accept rb workloadExpected) s!"controller without ACTIVATE: rowClosed flagged ({← mb.summary}); acceptance rejects"

/-! ### (7) TiledLinear weight format -/

/-- Ternary weight in {-1,0,1} from the LCG. -/
def tern (n : Nat) : Int := Int.ofNat ((lcgNext (n * 2654435761 + 12345) / 65536) % 3) - 1

/-- Code of a ternary weight: +1 = 10, 0 = 01, -1 = 00 (`Types.lean` / TiledLinear). -/
def codeOf (w : Int) : Nat := if w == 1 then 2 else if w == 0 then 1 else 0
def weightOf (c : Nat) : Int := if c == 2 then 1 else if c == 0 then -1 else 0

/-- Pack row `n` of a K-wide matrix: word j holds weights 16j..16j+15, weight 16j+i in bits [2i+1:2i]. -/
def packMatrix (N K : Nat) (w : Nat → Nat → Int) : Array UInt32 := Id.run do
  let mut a := #[]
  for n in [0:N] do
    for j in [0:K / 16] do
      let mut word := 0
      for i in [0:16] do word := word + codeOf (w n (16 * j + i)) * 4 ^ i
      a := a.push (UInt32.ofNat word)
  return a

/-- Consumer side (what TiledLinear does): word index → (row, k-block), weight i of the word. -/
def unpackMatrix (N K : Nat) (ws : Array UInt32) : Array (Array Int) := Id.run do
  let wpr := K / 16
  let mut m := Array.replicate N (Array.replicate K (0 : Int))
  for idx in [0:ws.size] do
    let n := idx / wpr
    let j := idx % wpr
    for i in [0:16] do
      let c := ws[idx]!.toNat / 4 ^ i % 4
      m := m.modify n (·.set! (16 * j + i) (weightOf c))
  return m

def testFormat (ok : IO.Ref Bool) : IO Unit := do
  IO.println "(7) packed 2-bit weight words in TiledLinear order"
  let p := defaultParams
  for (N, K, base) in [(64, 320, 8192), (16, 1280, 100000)] do
    let w := fun n k => tern (n * 4096 + k)
    let packed := packMatrix N K w
    check ok (packed.size == N * K / 16) s!"N={N} K={K}: stream length N*K/16 = {packed.size} words"
    let reqs : Array Req := #[{ write := true, addr := base, len := packed.size, data := packed },
                              { write := false, addr := base, len := packed.size }]
    let (r, m) ← runFresh mkDutGood p reqs (fun t => t % 4 != 3) 100000
    check ok (accept r packed) s!"N={N} K={K}: words arrive exactly as packed (with consumer stalls)"
    let un := unpackMatrix N K r.words
    let mut bad := 0
    for n in [0:N] do
      for k in [0:K] do
        if un[n]![k]! != w n k then bad := bad + 1
    check ok (bad == 0) s!"N={N} K={K}: consumer-side decode recovers every ternary weight ({bad} wrong)"
    let _ := m

/-! ### (8) 1 MiB write + stream: refresh collisions and effective bandwidth -/

def testStream (ok : IO.Ref Bool) : IO Unit := do
  IO.println "(8) 1 MiB stream: refresh collisions and effective bandwidth (SIMULATED)"
  let p := defaultParams
  let words := 1024 * 1024 / 4
  let d := genWords 99 words
  let reqs : Array Req := #[{ write := true, addr := 0, len := words, data := d },
                            { write := false, addr := 0, len := words }]
  let (r, m) ← runFresh mkDutGood p reqs always 2000000
  check ok (accept r d) s!"1 MiB written, streamed back exactly ({r.words.size} words, {r.cycles} cycles, violations {← m.summary})"
  let cl ← m.cmds
  let rdStart := r.acceptCyc[1]!
  let first := r.wordCyc[0]!
  let last := r.wordCyc[r.wordCyc.size - 1]!
  let refsIn := (cl.filter fun (c, k) => k == 1 && c ≥ first && c ≤ last).size
  let window := last - first + 1
  check ok (refsIn ≥ window / p.refMaxGap) s!"{refsIn} refreshes inside the {window}-cycle stream window (>= {window / p.refMaxGap} needed)"
  -- no refresh gap above the device limit anywhere in the stream
  let refCycles := (cl.filter fun (_, k) => k == 1).map (·.1)
  let mut maxGap := 0
  for i in [1:refCycles.size] do maxGap := max maxGap (refCycles[i]! - refCycles[i-1]!)
  check ok (maxGap ≤ p.refMaxGap) s!"largest REF-to-REF gap {maxGap} <= refMaxGap {p.refMaxGap}"
  -- reads are preempted by refresh: a refresh falls between two READ bursts of the stream
  let rdCycles := cl.filter (·.2 == 5) |>.map (·.1)
  let preempted := (cl.filter fun (c, k) => k == 1 && c > first && c < last).any fun (c, _) =>
    rdCycles.any (· < c) && rdCycles.any (· > c)
  check ok preempted "AUTO REFRESH interleaved inside the stream (refresh preempts the read)"
  -- bandwidth
  let bytes := words * 4
  let cyc := window
  let wcyc := r.acceptCyc[1]! - r.acceptCyc[0]!
  IO.println s!"    SIMULATED read stream: {words} words (1 MiB) in {cyc} cycles from first to last word"
  IO.println s!"    SIMULATED cycles per MiB (read): {cyc * 1048576 / bytes}; request-to-last-word {last - rdStart + 1}"
  let mbps := bytes * p.clkMHz / cyc    -- bytes per cycle * MHz = MB/s (10^6 B/s)
  IO.println s!"    SIMULATED read bandwidth at the assumed {p.clkMHz} MHz: {mbps} MB/s ({mbps * 100 / (4 * p.clkMHz)} % of the {4 * p.clkMHz} MB/s bus peak)"
  IO.println s!"    SIMULATED write phase (request to request, incl. init wait): {wcyc} cycles; ACT {r.nAct} PRE {r.nPre} REF {r.nRef} RD {r.nRd} WR {r.nWr}"
  IO.println s!"    ESTIMATE (arithmetic, feasibility note): peak 4 B x 100 MHz = 400 MB/s; 60% => 240 MB/s; pessimistic 64 MHz x 50% = 128 MB/s"
  check ok (mbps ≥ 128) s!"simulated read bandwidth {mbps} MB/s is not below the pessimistic estimate (128 MB/s)"

def main : IO UInt32 := do
  IO.println "=== SDRAM controller + weight stream reader (JIT) vs violation-flagging model ==="
  let ok ← IO.mkRef true
  testInit ok
  testRoundTrip ok
  testBackpressure ok
  testDone ok
  testAcceptance ok
  testCrafted ok
  testControls ok
  testFormat ok
  testStream ok
  if (← ok.get) then
    IO.println "ALL SDRAM TESTS PASSED"
    return 0
  else
    IO.println "SDRAM TESTS FAILED"
    return 1

end Tests.BitNet.Sdram
