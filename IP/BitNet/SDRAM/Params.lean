/-!
  SDRAM timing / geometry parameters — the single place every number lives.

  Target: the embedded 64 Mbit x32 SDR SDRAM of a Tang Nano 20K class board (simulation only).
  No vendor datasheet was available offline, so EVERY value below is an **assumption**: a
  conservative figure for a common 64 Mbit x32 SDR SDRAM die (4 banks, 2048 rows, 256 columns)
  run at an assumed 100 MHz.  Per-field source / assumption is recorded in
  `notes/bitnet-tang20k/sdram.md`.  All timings are in clock cycles and are plain fields: the
  controller, the behavioural model and the tests all take a `SdramParams`, so a different
  datasheet is one structure literal.
-/

namespace Sparkle.IP.BitNet.SDRAM

structure SdramParams where
  /-- Clock in MHz (assumed; only used to convert cycles to time / MB/s). -/
  clkMHz : Nat := 100
  /-- CAS latency in cycles (programmed into the mode register). -/
  cl : Nat := 3
  /-- ACTIVATE to READ/WRITE. -/
  tRCD : Nat := 3
  /-- PRECHARGE to ACTIVATE / REFRESH. -/
  tRP : Nat := 3
  /-- ACTIVATE to ACTIVATE, same bank. -/
  tRC : Nat := 9
  /-- ACTIVATE to PRECHARGE, same bank. -/
  tRAS : Nat := 6
  /-- Last write data to PRECHARGE. -/
  tWR : Nat := 2
  /-- Mode register set to any command. -/
  tMRD : Nat := 2
  /-- AUTO REFRESH to any command. -/
  tRFC : Nat := 9
  /-- Controller target: a refresh is requested every `refInterval` cycles. -/
  refInterval : Nat := 700
  /-- Device limit used by the model: more cycles than this between refreshes is a violation. -/
  refMaxGap : Nat := 780
  /-- Number of AUTO REFRESH commands in the power-up sequence. -/
  initRefreshes : Nat := 8
  /-- Idle (NOP) cycles after power-up before the first command (200 us at 100 MHz). -/
  initWait : Nat := 20000
  /-- Burst length in words (1, 2, 4 or 8 — the mode register code is derived). -/
  burstLen : Nat := 8
  /-- Address geometry: column / bank / row bits and data width. -/
  colBits : Nat := 8
  bankBits : Nat := 2
  rowBits : Nat := 11
  dataBits : Nat := 32
  /-- Write data path: `false` = legacy (the source supplies `wData` in the cycles where `wReady` is high, and must not stall); `true` = a 16-word write
      FIFO in front of the data pins: the source pushes with ready/valid (`wValid`, `wReady` = space), a WRITE burst is issued only when a whole burst
      is already in the FIFO, so the source may stall at any time (back-pressure) and never causes a data underrun on the pins. -/
  wFifo : Bool := false
  deriving Repr

def defaultParams : SdramParams := {}

namespace SdramParams

/-- Words (of `dataBits`) addressable: 2^(row+bank+col). -/
def wordAddrBits (p : SdramParams) : Nat := p.rowBits + p.bankBits + p.colBits

/-- Capacity in bytes. -/
def capacityBytes (p : SdramParams) : Nat := (2 ^ p.wordAddrBits) * (p.dataBits / 8)

/-- Mode register word: burst length code in [2:0], sequential burst, CAS latency in [6:4]. -/
def blCode (p : SdramParams) : Nat :=
  if p.burstLen == 1 then 0 else if p.burstLen == 2 then 1 else if p.burstLen == 4 then 2 else 3

def modeWord (p : SdramParams) : Nat := p.blCode + 16 * p.cl

end SdramParams

/-- The hardware generator is written for this fixed geometry (types carry the widths). -/
example : defaultParams.wordAddrBits = 21 := by decide
example : defaultParams.capacityBytes = 8 * 1024 * 1024 := by decide
example : defaultParams.modeWord = 0x33 := by decide

end Sparkle.IP.BitNet.SDRAM
