import Std.Data.HashMap
import IP.BitNet.SDRAM.Params

/-!
  Cycle-accurate behavioural model of a 64 Mbit x32 SDR SDRAM that FLAGS protocol violations.

  Usage in a JIT test, per clock cycle `t`:
    `let dq ← m.dq`                      -- data driven by the SDRAM in this cycle (reads, CL later)
    ... step the controller with `dqIn := dq`, read its pins ...
    `m.step pins`                         -- the SDRAM samples the command / write data of cycle `t`
  A command seen in cycle `t` is "issued at `t`"; every spacing rule below is a minimum number of
  cycles between the two command cycles (`gap ≥ T`), identical to the datasheet convention.

  Memory is `2^(row+bank+col)` words of `UInt32`, word address `{row, bank, col}`.
  The mode register decides burst length and CAS latency (the model uses what was programmed).
-/

namespace Sparkle.IP.BitNet.SDRAM

/-- Violation classes. -/
inductive Viol where
  | tRCD | tRP | tRC | tRAS | tWR | tMRD | tRFC
  | readTrunc       -- PRECHARGE before the read burst has completed
  | rowClosed       -- READ / WRITE to a bank with no open row
  | rowOpen         -- ACTIVATE to a bank that already has an open row
  | refreshMissed   -- more than `refMaxGap` cycles without AUTO REFRESH
  | refBankOpen     -- AUTO REFRESH / MODE REGISTER SET with an open bank
  | initEarly       -- command during the power-up wait
  | initOrder       -- command not allowed in the current init phase
  | modeBad         -- unsupported mode register value
  | burstOverlap    -- new READ / WRITE before the previous burst finished
  | dqContention    -- WRITE while read data is still on the bus
  | writeData       -- write beat without the data bus driven
  deriving BEq, Repr, Inhabited, DecidableEq

def Viol.all : List Viol :=
  [.tRCD, .tRP, .tRC, .tRAS, .tWR, .tMRD, .tRFC, .readTrunc, .rowClosed, .rowOpen,
   .refreshMissed, .refBankOpen, .initEarly, .initOrder, .modeBad, .burstOverlap,
   .dqContention, .writeData]

def Viol.name : Viol → String
  | .tRCD => "tRCD" | .tRP => "tRP" | .tRC => "tRC" | .tRAS => "tRAS" | .tWR => "tWR"
  | .tMRD => "tMRD" | .tRFC => "tRFC" | .readTrunc => "readTrunc" | .rowClosed => "rowClosed"
  | .rowOpen => "rowOpen" | .refreshMissed => "refreshMissed" | .refBankOpen => "refBankOpen"
  | .initEarly => "initEarly" | .initOrder => "initOrder" | .modeBad => "modeBad"
  | .burstOverlap => "burstOverlap" | .dqContention => "dqContention" | .writeData => "writeData"

/-- SDRAM pins sampled in one cycle. `cmd` = {RAS#, CAS#, WE#} as a 3-bit number. -/
structure Pins where
  cmd : Nat
  ba : Nat
  addr : Nat
  oe : Bool
  dq : Nat

structure BankSt where
  isOpen : Bool := false
  row : Nat := 0
  lastAct : Option Nat := none
  lastPre : Option Nat := none
  lastWrData : Option Nat := none
  lastRd : Option Nat := none
  deriving Inhabited

structure MState where
  cyc : Nat := 0
  banks : Array BankSt := Array.replicate 4 {}
  lastRef : Option Nat := none
  lastMrs : Option Nat := none
  /-- 0 power-up wait, 1 first PRECHARGE ALL seen, 2 normal operation (mode register set). -/
  phase : Nat := 0
  initRefs : Nat := 0
  bl : Nat := 1
  cl : Nat := 2
  modeSet : Bool := false
  readQ : Std.HashMap Nat UInt32 := {}
  readEnd : Nat := 0
  /-- pending write burst: (index base, column, remaining beats, burst length) -/
  wr : Option (Nat × Nat × Nat) := none
  lastRw : Option Nat := none
  refFlagged : Bool := false
  viols : Array (Nat × Viol) := #[]
  nAct : Nat := 0
  nPre : Nat := 0
  nRef : Nat := 0
  nRd : Nat := 0
  nWr : Nat := 0

structure Model where
  p : SdramParams
  st : IO.Ref MState
  mem : IO.Ref (Array UInt32)
  /-- non-NOP commands as (cycle, cmd), when `logCmds` -/
  log : IO.Ref (Array (Nat × Nat))
  logCmds : Bool

namespace Model

def new (p : SdramParams) (logCmds : Bool := true) : IO Model := do
  let st ← IO.mkRef ({} : MState)
  let mem ← IO.mkRef (Array.replicate (2 ^ p.wordAddrBits) (0 : UInt32))
  let log ← IO.mkRef (#[] : Array (Nat × Nat))
  return { p, st, mem, log, logCmds }

/-- Power cycle: reset all protocol state, keep the memory contents (test convenience). -/
def powerCycle (m : Model) : IO Unit := do m.st.set {}; m.log.set #[]

/-- Backdoor write / read (word address). -/
def poke (m : Model) (a : Nat) (v : UInt32) : IO Unit := m.mem.modify (·.set! a v)
def peek (m : Model) (a : Nat) : IO UInt32 := do return (← m.mem.get)[a]!

/-- Data the SDRAM drives in the current cycle (0 when idle). -/
def dq (m : Model) : IO UInt32 := do
  let s ← m.st.get
  return s.readQ.getD s.cyc 0

private def flag (v : Viol) (s : MState) : MState := { s with viols := s.viols.push (s.cyc, v) }

/-- `gap ≥ T` check against an optional earlier cycle. -/
private def gapOk (cyc : Nat) (prev : Option Nat) (T : Nat) : Bool :=
  match prev with
  | none => true
  | some c => cyc - c ≥ T

private def chk (ok : Bool) (v : Viol) (s : MState) : MState := if ok then s else flag v s

private def wordIdx (p : SdramParams) (row bank col : Nat) : Nat :=
  row * 2 ^ (p.bankBits + p.colBits) + bank * 2 ^ p.colBits + col

/-- One clock cycle: the SDRAM samples `pins`. -/
def step (m : Model) (pins : Pins) : IO Unit := do
  let p := m.p
  let s0 ← m.st.get
  let cyc := s0.cyc
  let mut s := s0
  -- write beats of an earlier WRITE (this cycle's data) are handled after the command below
  let cmd := pins.cmd
  let isNop := cmd == 7
  if !isNop then
    if m.logCmds then m.log.modify (·.push (cyc, cmd))
    -- init phase gating
    if s.phase == 0 && cyc < p.initWait then s := flag .initEarly s
    let ba := pins.ba % 4
    let allBanks := pins.addr / 1024 % 2 == 1
    let anyOpen := s.banks.any (·.isOpen)
    -- tMRD applies to every command
    s := chk (gapOk cyc s.lastMrs p.tMRD) .tMRD s
    if cmd == 3 then       -- ACTIVATE
      if s.phase < 2 then s := flag .initOrder s
      let b := s.banks[ba]!
      s := chk (!b.isOpen) .rowOpen s
      s := chk (gapOk cyc b.lastPre p.tRP) .tRP s
      s := chk (gapOk cyc b.lastAct p.tRC) .tRC s
      s := chk (gapOk cyc s.lastRef p.tRFC) .tRFC s
      s := { s with banks := s.banks.set! ba { b with isOpen := true, row := pins.addr % 2 ^ p.rowBits, lastAct := some cyc }, nAct := s.nAct + 1 }
    else if cmd == 5 || cmd == 4 then   -- READ / WRITE
      if s.phase < 2 then s := flag .initOrder s
      let b := s.banks[ba]!
      s := chk b.isOpen .rowClosed s
      s := chk (gapOk cyc b.lastAct p.tRCD) .tRCD s
      s := chk (gapOk cyc s.lastRw s.bl) .burstOverlap s
      let col0 := pins.addr % 2 ^ p.colBits
      let base := wordIdx p b.row ba 0
      let blk := col0 / s.bl * s.bl
      if cmd == 5 then
        let mem ← m.mem.get
        let mut q := s.readQ
        for k in [0:s.bl] do
          let c := blk + (col0 + k) % s.bl
          q := q.insert (cyc + s.cl + k) mem[base + c]!
        s := { s with readQ := q, readEnd := max s.readEnd (cyc + s.cl + s.bl - 1), nRd := s.nRd + 1,
                       banks := s.banks.set! ba { b with lastRd := some cyc }, lastRw := some cyc }
      else
        s := chk (cyc > s.readEnd || s.nRd == 0) .dqContention s
        s := { s with wr := some (base, col0, s.bl), nWr := s.nWr + 1, lastRw := some cyc }
    else if cmd == 2 then   -- PRECHARGE
      let targets := if allBanks then [0, 1, 2, 3] else [ba]
      for t in targets do
        let b := s.banks[t]!
        if b.isOpen then
          s := chk (gapOk cyc b.lastAct p.tRAS) .tRAS s
          s := chk (gapOk cyc b.lastWrData p.tWR) .tWR s
          s := chk (gapOk cyc b.lastRd s.bl) .readTrunc s
        s := { s with banks := s.banks.set! t { b with isOpen := false, lastPre := some cyc } }
      s := { s with nPre := s.nPre + 1 }
      if s.phase == 0 then
        if allBanks then s := { s with phase := 1 } else s := flag .initOrder s
    else if cmd == 1 then   -- AUTO REFRESH
      if s.phase == 0 then s := flag .initOrder s
      s := chk (!anyOpen) .refBankOpen s
      for b in s.banks do
        s := chk (gapOk cyc b.lastPre p.tRP) .tRP s
      s := chk (gapOk cyc s.lastRef p.tRFC) .tRFC s
      s := { s with lastRef := some cyc, nRef := s.nRef + 1, refFlagged := false,
                    initRefs := if s.phase < 2 then s.initRefs + 1 else s.initRefs }
    else if cmd == 0 then   -- MODE REGISTER SET
      if s.phase == 0 then s := flag .initOrder s
      if s.phase == 1 && s.initRefs < p.initRefreshes then s := flag .initOrder s
      s := chk (!anyOpen) .refBankOpen s
      for b in s.banks do
        s := chk (gapOk cyc b.lastPre p.tRP) .tRP s
      s := chk (gapOk cyc s.lastRef p.tRFC) .tRFC s
      let blc := pins.addr % 8
      let clc := pins.addr / 16 % 8
      let bl := if blc == 0 then 1 else if blc == 1 then 2 else if blc == 2 then 4 else if blc == 3 then 8 else 0
      let okMode := bl != 0 && (clc == 2 || clc == 3) && pins.addr / 8 % 2 == 0 && pins.addr / 128 == 0
      if !okMode then s := flag .modeBad s
      s := { s with lastMrs := some cyc, phase := if s.phase == 1 then 2 else s.phase, modeSet := okMode,
                    bl := if okMode then bl else s.bl, cl := if okMode then clc else s.cl }
      if s.phase == 2 then s := { s with lastRef := s.lastRef }
    else
      s := flag .initOrder s
  -- write data beat of this cycle
  match s.wr with
  | none => pure ()
  | some (base, col0, rem) =>
    if !pins.oe then s := flag .writeData s
    let k := s.bl - rem
    let blk := col0 / s.bl * s.bl
    let c := blk + (col0 + k) % s.bl
    m.mem.modify (·.set! (base + c) (UInt32.ofNat pins.dq))
    -- remember the last write-data cycle of the bank
    let bankIdx := base / 2 ^ p.colBits % 4
    let b := s.banks[bankIdx]!
    s := { s with banks := s.banks.set! bankIdx { b with lastWrData := some cyc },
                  wr := if rem ≤ 1 then none else some (base, col0, rem - 1) }
  -- refresh deadline (only once normal operation has started)
  if s.phase == 2 then
    let lastR := s.lastRef.getD 0
    if cyc - lastR > p.refMaxGap && !s.refFlagged then
      s := { flag .refreshMissed s with refFlagged := true }
  m.st.set { s with cyc := cyc + 1, readQ := s.readQ.erase cyc }

def cmds (m : Model) : IO (Array (Nat × Nat)) := m.log.get

def violations (m : Model) : IO (Array (Nat × Viol)) := do return (← m.st.get).viols
def count (m : Model) (v : Viol) : IO Nat := do
  return ((← m.st.get).viols.filter (·.2 == v)).size
def total (m : Model) : IO Nat := do return (← m.st.get).viols.size
def cycle (m : Model) : IO Nat := do return (← m.st.get).cyc

/-- Summary `name=count` of the non-empty classes. -/
def summary (m : Model) : IO String := do
  let vs ← m.violations
  let parts := Viol.all.filterMap fun v =>
    let n := (vs.filter (·.2 == v)).size
    if n == 0 then none else some s!"{v.name}={n}"
  return if parts.isEmpty then "none" else String.intercalate "," parts

end Model
end Sparkle.IP.BitNet.SDRAM
