/-
  Cycle-accurate JIT co-sim of the memcached byte-stream server
  `IP.Net.MemcachedServer.memcachedServer` (top `memcachedServerHWTop`: input 0 =
  inByte, 1 = inValid; the single output packs `outValid` in bit 8 and `outByte`
  in bits 7..0).  The existing MemcachedServerJITTest only greps the output
  string of two commands.

  Reference.
   * Packet level: the pure oracle `IP.Net.Memcached.applyCommand` decides the
     reply kind and, with `lookup`, the slot the engine finds the key in; the
     T1 wire format of MemcachedServer.lean (documented simplifications: a VALUE
     reply is "VALUE k 0 16\r\n" + the 16 value bytes + "\r\nEND\r\n", the value
     right-aligned in the 16-byte register, i.e. left-padded with zero bytes;
     other replies are the plain text) gives the bytes.  For each command with
     its last byte (LF) at cycle c the reply run (`outValid`) must be one
     contiguous run of exactly the reply length starting at c + 6 + slot on a
     key hit and c + 21 on a miss (parser: LF -> dispatch c+1 -> engine reply at
     dispatch + 4 + slot / + 19 -> emit starts the cycle after), no `outValid`
     anywhere else (before the first command, between runs, after the last), and
     the run's bytes = the reply.
   * Cycle level: `srvStep` is a cycle model of the whole FSM (parser states
     0..8, the engine as an oracle with the timing above, the reply emitter),
     written from MemcachedServer.lean / MemcachedHW.lean; every cycle's
     (outValid, outByte if valid) must equal it, over directed schedules and
     random streams (valid-low junk, verb-looking junk, bare LF, commands sent
     during a reply, over-long values, 3 x 6000 cycles).
  Scenarios: set / add / get / delete hits and misses, overwrite, add on a
  present key, 20 distinct keys (FIFO wrap and eviction), values of 1 / 5 / 16
  bytes and over-long ones (truncated to 16 bytes), byte gaps (valid low with
  junk on inByte) of 0 / 1 / 3 cycles, next command at the first accepted cycle
  after a reply, junk bytes (not g/s/a/d) while idle.
  Controls (no JIT): the run checker rejects a missing / doubled / late / short /
  long run, a wrong byte, and an outValid outside any run; live controls (wrong
  reference) on the real trace.

  FINDINGS (probe `memcached-server-hw-jit-probe`, NOT in CI, rc=1):
   1. A bare "\n"-terminated line ("get foo\n", legal in real memcached) never
      terminates the key: state KEY ignores LF, the parser stays there and the
      next command's bytes are shifted into the key.
   2. There is no backpressure: bytes that arrive while the server is not idle
      (dispatch / wait / emit) are dropped silently, so a command sent during
      a reply is lost without an ERROR (the cycle model reproduces this; the
      directed case below compares with the model only).
  NOT checked: ERROR replies (the server never emits them), flags echo (always
  0), real key echo (always "k"), keys longer than 8 bytes, set values longer
  than 16 bytes beyond the truncation noted above.
-/
import IP.Net.MemcachedServer
import IP.Net.Memcached
import Sparkle.Compiler.Elab
import Tests.IP.Net.NetHWJITHarness

open Sparkle.Core.Domain
open Sparkle.Core.Signal
open Sparkle.Core.JIT
open Sparkle.IP.Net.Memcached
open Sparkle.IP.Net.MemcachedServer
open Sparkle.Tests.IP.Net.NetHW

namespace Sparkle.Tests.IP.Net.MemcachedServerHWJITTest

set_option maxRecDepth 100000
set_option maxHeartbeats 40000000

abbrev D := defaultDomain

@[hardware_module] def memcachedServerHWTop
    (inByte : Signal D (BitVec 8)) (inValid : Signal D Bool) : Signal D (BitVec 9) :=
  let out := memcachedServer inByte inValid
  let vBit : Signal D (BitVec 1) := Signal.mux out.outValid (Signal.pure 1#1) (Signal.pure 0#1)
  (· ++ ·) <$> vBit <*> out.outByte

#sim memcachedServerHWTop

/-! ## Pure reference (oracle + T1 wire format) -/

def ascii (s : String) : List Nat := s.toUTF8.toList.map (·.toNat)

inductive Cmd where
  | get (k : String) | set (k v : String) | add (k v : String) | del (k : String)
  deriving Inhabited

def Cmd.wire : Cmd → List Nat
  | .get k => ascii s!"get {k}\r\n"
  | .set k v => ascii s!"set {k} 0 0 {v.length}\r\n{v}\r\n"
  | .add k v => ascii s!"add {k} 0 0 {v.length}\r\n{v}\r\n"
  | .del k => ascii s!"delete {k}\r\n"

def u8 (xs : List Nat) : Array UInt8 := (xs.map UInt8.ofNat).toArray

/-- The oracle command; values are truncated to the server's 16-byte register. -/
def Cmd.oracle : Cmd → Command
  | .get k => .get (u8 (ascii k))
  | .set k v => .set (u8 (ascii k)) 0 0 (u8 ((ascii v).take 16))
  | .add k v => .add (u8 (ascii k)) 0 0 (u8 ((ascii v).take 16))
  | .del k => .del (u8 (ascii k))

/-- Reply bytes in the server's T1 format, reply kind and slot (none = miss). -/
def t1Reply (store : KvStore) (c : Command) : List Nat × Option Nat :=
  let slot := match c with
    | .get k | .del k | .set k .. | .add k .. => lookup store k
    | .err => none
  let (_, rs) := applyCommand store c
  let bytes := match rs[0]! with
    | .stored => ascii "STORED\r\n"
    | .notStored => ascii "NOT_STORED\r\n"
    | .deleted => ascii "DELETED\r\n"
    | .notFound => ascii "NOT_FOUND\r\n"
    | .end_ => ascii "END\r\n"
    | .error => ascii "ERROR\r\n"
    | .value _ _ v => ascii "VALUE k 0 16\r\n" ++ beBytes 16 (beVal (v.toList.map (·.toNat))) ++ ascii "\r\nEND\r\n"
  (bytes, slot)

/-! ## Cycle model of the whole server -/

structure Srv where
  pst : Nat := 0
  key : Nat := 0
  value : Nat := 0
  code : Nat := 0
  cnt : Nat := 0
  phase : Nat := 0
  rk : Nat := 0
  rv : Nat := 0
  pend : Nat := 0
  pendKind : Nat := 0
  pendVal : Nat := 0
  slots : Array (Option (Nat × Nat)) := Array.replicate 16 none
  next : Nat := 0

def replyLen (k : Nat) : Nat :=
  match k with | 0 => 8 | 1 => 12 | 2 => 37 | 3 => 5 | 4 => 9 | 5 => 11 | _ => 7

def replyByteM (k phase rv : Nat) : Nat :=
  let txt := fun (s : String) => (ascii s)[phase]!
  match k with
  | 0 => txt "STORED\r\n"
  | 1 => txt "NOT_STORED\r\n"
  | 2 => if phase < 14 then txt "VALUE k 0 16\r\n"
         else if phase < 30 then (rv >>> (8 * (29 - phase))) % 256
         else (ascii "\r\nEND\r\n")[phase - 30]!
  | 3 => txt "END\r\n"
  | 4 => txt "DELETED\r\n"
  | 5 => txt "NOT_FOUND\r\n"
  | _ => txt "ERROR\r\n"

/-- Engine: command at dispatch -> (kind, value, delay, new slots, new next). -/
def engine (s : Srv) : Nat × Nat × Nat × Array (Option (Nat × Nat)) × Nat :=
  let hit := (List.range 16).find? fun i => match s.slots[i]! with | some (k, _) => k == s.key | none => false
  match s.code, hit with
  | 0, some i => (2, (s.slots[i]!.map (·.2)).getD 0, 4 + i, s.slots, s.next)
  | 0, none => (3, 0, 19, s.slots, s.next)
  | 1, some i => (0, 0, 4 + i, s.slots.set! i (some (s.key, s.value)), s.next)
  | 1, none => (0, 0, 19, s.slots.set! (s.next % 16) (some (s.key, s.value)), s.next + 1)
  | 2, some i => (1, 0, 4 + i, s.slots, s.next)
  | 2, none => (0, 0, 19, s.slots.set! (s.next % 16) (some (s.key, s.value)), s.next + 1)
  | _, some i => (4, 0, 4 + i, s.slots.set! i none, s.next)
  | _, none => (5, 0, 19, s.slots, s.next)

/-- One cycle: (outValid, outByte) then the next state. -/
def srvStep (s : Srv) (byte : Nat) (valid : Bool) : (Nat × Nat) × Srv :=
  let isSP := byte == 0x20
  let isCR := byte == 0x0D
  let isLF := byte == 0x0A
  let verb := byte == 0x67 || byte == 0x73 || byte == 0x61 || byte == 0x64
  let idleEnter := s.pst == 0 && valid && verb
  let verbDone := s.pst == 1 && valid && isSP
  let keyShift := s.pst == 2 && valid && !isSP && !isCR && !isLF
  let keyEndSp := s.pst == 2 && valid && isSP
  let keyEndCR := s.pst == 2 && valid && isCR
  let skipDone := s.pst == 3 && valid && isLF
  let valTake := s.pst == 4 && valid && !isCR && !isLF && s.cnt != 16
  let valDone := s.pst == 4 && ((valid && isCR) || (valid && s.cnt == 16))
  let finalDone := s.pst == 5 && valid && isLF
  let needValue := s.code == 1 || s.code == 2
  let replyValid := s.pend == 1
  let waitDone := s.pst == 7 && replyValid
  let emitDone := s.pst == 8 && (s.phase + 1) % 64 == replyLen s.rk
  let pst' :=
    if idleEnter then 1 else if verbDone then 2 else if keyEndSp then 3 else if keyEndCR then 5
    else if skipDone then (if needValue then 4 else 5) else if valDone then 5 else if finalDone then 6
    else if s.pst == 6 then 7 else if waitDone then 8 else if emitDone then 0 else s.pst
  let verbCode := if byte == 0x67 then 0 else if byte == 0x73 then 1 else if byte == 0x61 then 2 else 3
  let (kind, val, delay, slots', next') := engine s
  let dispatch := s.pst == 6
  let s' : Srv :=
    { s with
      pst := pst'
      key := if idleEnter then 0 else if keyShift then (s.key * 256 + byte) % 2 ^ 64 else s.key
      value := if idleEnter then 0 else if valTake then (s.value * 256 + byte) % 2 ^ 128 else s.value
      code := if idleEnter then verbCode else s.code
      cnt := if idleEnter || skipDone then 0 else if valTake then (s.cnt + 1) % 32 else s.cnt
      phase := if waitDone then 0 else if s.pst == 8 then (s.phase + 1) % 64 else s.phase
      rk := if replyValid then s.pendKind else s.rk
      rv := if replyValid then s.pendVal else s.rv
      pend := if s.pend > 0 then s.pend - 1 else if dispatch then delay else 0
      pendKind := if dispatch then kind else s.pendKind
      pendVal := if dispatch then val else s.pendVal
      slots := if dispatch then slots' else s.slots
      next := if dispatch then next' else s.next }
  let out := if s.pst == 8 then (1, replyByteM s.rk s.phase s.rv) else (0, 0)
  (out, s')

def runSrv (rows : Array Row) : Array (Nat × Nat) := Id.run do
  let mut s : Srv := {}
  let mut tr : Array (Nat × Nat) := #[]
  for r in rows do
    let (o, s') := srvStep s r[0]! (r[1]! != 0)
    tr := tr.push o
    s := s'
  return tr

/-! ## Stimulus -/

def junkRow (seed : Nat) : Row := #[rnd seed 256, 0]

/-- Non-verb junk bytes (valid high) for the idle junk case. -/
def nonVerb (seed : Nat) : Nat := [0x78, 0x7A, 0x0D, 0x0A, 0x20, 0x31, 0x00, 0xFF][rnd seed 8]!

structure Sched where
  rows : Array Row := #[]
  /-- (last byte cycle, expected reply bytes, slot) per command -/
  cmds : Array (Nat × List Nat × Option Nat) := #[]
  store : KvStore := {}
  seed : Nat := 17

def Sched.idle (s : Sched) (n : Nat) (valid : Bool := false) : Sched := Id.run do
  let mut s := s
  for _ in [0:n] do
    s := { s with seed := lcg s.seed }
    s := { s with rows := s.rows.push (if valid then #[nonVerb s.seed, 1] else junkRow s.seed) }
  return s

/-- Send one command with `gap` valid-low junk cycles between bytes, then wait for
    its reply (expected length + `after` cycles of idle). -/
def Sched.send (s : Sched) (c : Cmd) (gap : Nat) (after : Nat) : Sched := Id.run do
  let mut s := s
  let mut last := 0
  let w := c.wire
  for k in [0:w.length] do
    if k > 0 then s := s.idle gap
    last := s.rows.size
    s := { s with rows := s.rows.push #[w[k]!, 1] }
  let oc := c.oracle
  let (bytes, slot) := t1Reply s.store oc
  let (st', _) := applyCommand s.store oc
  let emit := last + (match slot with | some i => 6 + i | none => 21)
  -- idle through the reply; the next command starts `after` cycles after the last reply cycle
  let target := emit + bytes.length + after
  while s.rows.size < target do s := s.idle 1
  return { s with cmds := s.cmds.push (last, bytes, slot), store := st' }

def runsOf (tr : Array (Nat × Nat)) : List (Nat × List Nat) := Id.run do
  let mut runs : List (Nat × List Nat) := []
  let mut cur : Option (Nat × List Nat) := none
  for c in [0:tr.size] do
    if tr[c]!.1 != 0 then
      cur := match cur with | some (st, bs) => some (st, bs ++ [tr[c]!.2]) | none => some (c, [tr[c]!.2])
    else
      match cur with
      | some r => runs := runs ++ [r]; cur := none
      | none => pure ()
  match cur with | some r => runs := runs ++ [r] | none => pure ()
  return runs

def runErrors (name : String) (tr : Array (Nat × Nat)) (exp : List (Nat × List Nat)) : Array String := Id.run do
  let got := runsOf tr
  let mut errs : Array String := #[]
  if got.length != exp.length then
    errs := errs.push s!"{name}: {got.length} reply runs, expected {exp.length} (starts {got.map (·.1)} vs {exp.map (·.1)})"
  for i in [0:min got.length exp.length] do
    let (gs, gb) := got[i]!
    let (es, eb) := exp[i]!
    if gs != es then errs := errs.push s!"{name}: run {i} starts at {gs}, expected {es}"
    if gb.length != eb.length then errs := errs.push s!"{name}: run {i} is {gb.length} cycles, expected {eb.length}"
    else if gb != eb then errs := errs.push s!"{name}: run {i} bytes {gb.take 20}… ≠ {eb.take 20}…"
  return errs

def expRuns (s : Sched) : List (Nat × List Nat) :=
  s.cmds.toList.map fun (last, bytes, slot) => (last + (match slot with | some i => 6 + i | none => 21), bytes)

/-! ## Controls (no JIT) -/

def controls : IO Bool := do
  let mut ok := true
  let mut s : Sched := {}
  s := s.idle 4
  for c in [Cmd.set "foo" "hello" , .get "foo", .get "bar", .del "foo", .add "z" "1"] do s := s.send c 0 2
  s := s.idle 6
  let tr := runSrv s.rows
  ok := (← check "model run: run checker accepts the schedule's expectations" (runErrors "ctl" tr (expRuns s)).isEmpty) && ok
  ok := (← check "model run: the get hit is a VALUE reply of 37 cycles"
    (((expRuns s)[1]!).2.length == 37 && (((expRuns s)[1]!).2.drop 14 |>.take 16) == beBytes 16 (beVal (ascii "hello")))) && ok
  let e := expRuns s
  let drop1 := tr.set! e[0]!.1 (0, 0)
  ok := (← check "run checker rejects a missing first reply cycle" (!(runErrors "ctl" drop1 e).isEmpty)) && ok
  let wb := tr.set! (e[1]!.1 + 20) (1, 0x55)
  ok := (← check "run checker rejects a wrong byte" (!(runErrors "ctl" wb e).isEmpty)) && ok
  let extra := tr.set! (e[0]!.1 + 30) (1, 0x41)
  ok := (← check "run checker rejects an outValid outside any run" (!(runErrors "ctl" extra e).isEmpty)) && ok
  let late := (List.range tr.size).foldl (fun (t : Array (Nat × Nat)) c => if c == e[2]!.1 then t.set! c (0, 0) else t) tr |>.set! (e[2]!.1 + e[2]!.2.length) (1, 0x0A)
  ok := (← check "run checker rejects a late start" (!(runErrors "ctl" late e).isEmpty)) && ok
  ok := (← check "run checker rejects a missing run" (!(runErrors "ctl" tr (e ++ [(e[4]!.1 + 100, ascii "END\r\n")])).isEmpty)) && ok
  pure ok

/-! ## JIT -/

def runHw (h : JITHandle) (rows : Array Row) : IO (Array (Nat × Nat)) := do
  let tr ← runJit h 1 rows
  pure (tr.map fun r => if (r[0]! >>> 8) % 2 == 1 then (1, r[0]! % 256) else (0, 0))

def cycleErrors (name : String) (hw : Array (Nat × Nat)) (model : Array (Nat × Nat)) : Array String := Id.run do
  let mut errs : Array String := #[]
  for c in [0:min hw.size model.size] do
    if hw[c]! != model[c]! && errs.size < 4 then
      errs := errs.push s!"{name}: cycle {c}: valid/byte {hw[c]!}, model {model[c]!}"
  if hw.size != model.size then errs := errs.push s!"{name}: length"
  return errs

def schedCase (h : JITHandle) (label : String) (gap after : Nat) (cmds : List Cmd) : IO Bool := do
  let mut s : Sched := {}
  s := s.idle 5
  for c in cmds do s := s.send c gap after
  s := s.idle 10
  let hw ← runHw h s.rows
  let mut ok ← report s!"{label}: {cmds.length} commands, {hw.size} cycles, {(runsOf hw).length} reply runs (oracle + T1 format)"
    (runErrors "srv" hw (expRuns s))
  ok := (← report s!"{label}: every cycle = FSM model" (cycleErrors "srv" hw (runSrv s.rows))) && ok
  pure ok

def script : List Cmd :=
  [.get "foo", .set "foo" "hello", .get "foo", .add "foo" "nope", .add "bar" "second", .get "bar",
   .set "foo" "0123456789abcdef", .get "foo", .del "foo", .del "foo", .get "foo", .set "z" "1", .get "z",
   .set "k1" "A", .get "k1", .set "long" "0123456789abcdefXYZ", .get "long", .get "nothere"]

def manyKeys : List Cmd :=
  ((List.range 20).map fun n => Cmd.set s!"key{n}" s!"val{n}") ++ ((List.range 20).map fun n => Cmd.get s!"key{n}")
    ++ [.add "key19" "dup", .del "key19", .get "key19", .del "key3", .get "key3", .set "key3" "back", .get "key3"]

def randStream (seed0 n : Nat) : Array Row := Id.run do
  let mut rows : Array Row := #[]
  let mut seed := seed0
  let mut cur : List Nat := []
  let cmdPool : List Cmd := [.set "foo" "hello", .get "foo", .add "foo" "x", .del "foo", .get "bar", .set "bar" "0123456789abcdefgh",
                             .del "bar", .set "k" "v", .add "k2" "w", .get "k2"]
  while rows.size < n do
    seed := lcg seed
    let r := rnd seed 100
    if !cur.isEmpty then
      if r < 85 then rows := rows.push #[cur.head!, 1]; cur := cur.tail
      else if r < 95 then rows := rows.push #[rnd (lcg seed) 256, 0]
      else cur := []                                    -- abort the command mid-way
    else if r < 8 then
      cur := (cmdPool[rnd (lcg seed) cmdPool.length]!).wire
    else if r < 10 then cur := ascii "get foo\n"        -- bare LF
    else if r < 14 then rows := rows.push #[rnd (lcg seed) 256, 1]   -- arbitrary valid junk (may start a verb)
    else rows := rows.push #[rnd (lcg seed) 256, 0]
  return rows

def main : IO Unit := do
  IO.println "=== memcachedServer — cycle-accurate JIT co-sim (outValid / outByte) ==="
  (← IO.getStdout).flush
  let mut ok ← controls
  let h ← memcachedServerHWTop.Sim.load
  for (label, gap, after) in [("script, gap 0, next command at the first accepted cycle", 0, 0), ("script, gap 1", 1, 2), ("script, gap 3", 3, 5)] do
    ok := (← schedCase h.handle label gap after script) && ok
  ok := (← schedCase h.handle "20 keys: FIFO wrap, evictions, re-add" 0 0 manyKeys) && ok
  -- junk while idle: non-verb bytes with valid high and anything with valid low must be ignored
  let mut s : Sched := {}
  s := s.idle 4
  s := s.idle 12 (valid := true)
  s := s.send (.set "foo" "hello") 0 1
  s := s.idle 8 (valid := true)
  s := s.send (.get "foo") 0 1
  s := s.idle 10
  let hw ← runHw h.handle s.rows
  ok := (← report s!"junk (non-verb bytes) while idle between commands: {(runsOf hw).length} replies"
    (runErrors "srv" hw (expRuns s) ++ cycleErrors "srv" hw (runSrv s.rows))) && ok
  -- directed contract violation: second command sent during the reply of the first is dropped (model only)
  let mut v : Sched := {}
  v := v.idle 4
  v := v.send (.set "foo" "hello") 0 0
  let t1 := v.cmds[0]!.1 + 22        -- 2nd cycle of the 8-cycle STORED reply (starts at last + 21)
  let w := (Cmd.get "foo").wire
  let mut vrows := v.rows.extract 0 t1
  for b in w do vrows := vrows.push #[b, 1]
  vrows := vrows ++ Array.replicate 80 #[0, 0]
  let hwv ← runHw h.handle vrows
  ok := (← report s!"command sent during a reply (dropped, no backpressure): every cycle = FSM model, one reply only ({(runsOf hwv).length})"
    (cycleErrors "srv" hwv (runSrv vrows) ++ (if (runsOf hwv).length == 1 then #[] else #["the get sent during the reply was not dropped"]))) && ok
  -- live controls
  let c1 := (((({} : Sched).idle 4).send (.set "a" "1") 0 2).send (.get "a") 0 2)
  let hwc ← runHw h.handle (c1.idle 8).rows
  let e := expRuns c1
  ok := (← check "live control: wrong reply length reference flagged on the real trace"
    (!(runErrors "ctl" hwc (e.map fun (s, b) => (s, b ++ [0x41]))).isEmpty)) && ok
  ok := (← check "live control: reply expected one cycle late flagged on the real trace"
    (!(runErrors "ctl" hwc (e.map fun (s, b) => (s + 1, b))).isEmpty)) && ok
  -- random streams
  for sd in [71, 72, 73] do
    let rows := randStream sd 6000
    let hwr ← runHw h.handle rows
    let n := (runsOf hwr).length
    ok := (← report s!"random seed {sd}: 6000 cycles, {n} reply runs, every cycle = FSM model" (cycleErrors "srv" hwr (runSrv rows))) && ok
  JIT.destroy h.handle
  if !ok then
    IO.println "\nFAIL"
    IO.Process.exit 1
  IO.println "\nALL PASS"

end Sparkle.Tests.IP.Net.MemcachedServerHWJITTest
