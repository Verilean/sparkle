/-
  BitNetLinuxTest — end-to-end "Linux on Sparkle SoC drives the BitNet
  MMIO peripheral via /dev/bitnet0" smoke test.

  Boots the modified Linux 6.6 image (which now contains the in-tree
  `sparkle-bitnet` driver and an initramfs `/init` that exercises 8
  golden vectors against `/dev/bitnet0`) on the Sparkle JIT runner.
  Captures UART output, asserts that:

    1. The driver bound to its DT node:
         "sparkle-bitnet 40000000.bitnet: registered as /dev/bitnet0"
    2. The userspace test passed:
         "BITNET PASS"

  Prerequisites — run once:
    cd firmware/opensbi && bash setup.sh
        (clones Linux 6.6, applies the sparkle-bitnet patch, builds
         a kernel image with CONFIG_SPARKLE_BITNET=y +
         CONFIG_INITRAMFS_SOURCE=usr/initramfs.cpio.gz)
    lake build IP.RV32.SoCVerilog
        (regenerates verilator/generated_soc_jit.c)

  Run:
    lake exe bitnet-linux-test [jit.cpp] [max_cycles]

  Returns 0 on PASS, non-zero on missing marker.
-/

import Sparkle.Core.JIT
import Sparkle.Core.JITLoop
import Sparkle.Core.Oracle
import Sparkle.Utils.HexLoader
import IP.RV32.SoC
import IP.RV32.JITDebug

open Sparkle.Core.JIT
open Sparkle.Core.JITLoop
open Sparkle.Core.Oracle
open Sparkle.Utils.HexLoader
open Sparkle.IP.RV32.SoC

private def hex32 (v : Nat) : String :=
  let s := String.ofList (Nat.toDigits 16 v)
  String.ofList (List.replicate (8 - s.length) '0') ++ s

/-- What the UART lines have shown so far.  Three sources print
    "BITNET PASS"/"BITNET FAIL": the boot ROM selftest (boot.S, before
    OpenSBI), the driver's probe selftest (after "registered"), and the
    userspace /init (after "BITNET TEST:").  Only the userspace marker ends
    the run; the earlier ones are recorded.  (The run used to stop at the
    boot ROM's line, before Linux booted.) -/
structure Markers where
  registered : Bool := false
  user       : Bool := false
  romPass    : Bool := false
  romFail    : Bool := false
  drvFail    : Bool := false
  pass       : Bool := false
  fail       : Bool := false
  deriving BEq, Repr

private def has (line pat : String) : Bool := (line.splitOn pat).length > 1

/-- Classify one complete UART line. -/
def Markers.step (m : Markers) (line : String) : Markers :=
  let m := if has line "sparkle-bitnet" && has line "registered" then { m with registered := true } else m
  let m := if has line "BITNET TEST:" then { m with user := true } else m
  let isPass := has line "BITNET PASS"
  let isFail := has line "BITNET FAIL"
  if !(isPass || isFail) then m
  else if m.user then { m with pass := m.pass || isPass, fail := m.fail || isFail }
  else if m.registered then { m with drvFail := m.drvFail || isFail }
  else { m with romPass := m.romPass || isPass, romFail := m.romFail || isFail }

/-- The run passes only on a userspace PASS with no FAIL anywhere. -/
def Markers.ok (m : Markers) : Bool :=
  m.pass && !m.fail && m.registered && m.romPass && !m.romFail && !m.drvFail

private def runLines (ls : List String) : Markers := ls.foldl Markers.step {}

-- A full successful log: ROM PASS, driver PASS, userspace PASS.
#guard (runLines ["BITNET v1a SELFTEST", "BITNET PASS", "OpenSBI v0.9",
  "sparkle-bitnet 40000000.bitnet: registered as /dev/bitnet0", "BITNET PASS",
  "BITNET TEST: 8 vectors", "BITNET PASS"]).ok
-- The ROM marker alone is not a userspace PASS (the old harness stopped here).
#guard (runLines ["BITNET PASS"]) == { romPass := true }
#guard !(runLines ["BITNET PASS"]).ok
-- A ROM FAIL or a driver FAIL fails the run even if userspace passes.
#guard !(runLines ["BITNET FAIL", "x: sparkle-bitnet registered", "BITNET TEST:", "BITNET PASS"]).ok
#guard !(runLines ["BITNET PASS", "x: sparkle-bitnet registered", "BITNET FAIL",
  "BITNET TEST:", "BITNET PASS"]).ok
-- A userspace FAIL is recorded as such, not as a ROM or driver result.
#guard (runLines ["BITNET PASS", "x: sparkle-bitnet registered", "BITNET TEST:", "BITNET FAIL"]).fail
#guard !(runLines ["BITNET PASS", "x: sparkle-bitnet registered", "BITNET TEST:", "BITNET FAIL"]).drvFail

def main (args : List String) : IO UInt32 := do
  let cppPath    := args[0]? |>.getD "verilator/generated_soc_jit.c"
  let maxCycles  := (args[1]? >>= String.toNat?).getD 60_000_000

  let bootHex     ← (·.getD "firmware/opensbi/boot.hex") <$>
                     IO.getEnv "SPARKLE_BOOT_HEX"
  let opensbiPath ← (·.getD "/tmp/opensbi/build/platform/generic/firmware/fw_jump.bin") <$>
                     IO.getEnv "SPARKLE_OPENSBI_BIN"
  let dtbPath     ← (·.getD "firmware/opensbi/sparkle-soc.dtb") <$>
                     IO.getEnv "SPARKLE_DTB"
  let kernelPath  ← (·.getD "/tmp/linux/arch/riscv/boot/Image") <$>
                     IO.getEnv "SPARKLE_KERNEL_IMAGE"

  IO.println "═════════════════════════════════════════════════════════"
  IO.println "  BitNet Linux Driver Test (sparkle,bitnet-v1a)"
  IO.println "═════════════════════════════════════════════════════════"

  for (name, path) in [("boot.hex", bootHex), ("OpenSBI", opensbiPath),
                        ("DTB", dtbPath), ("Linux Image", kernelPath)] do
    unless ← System.FilePath.pathExists path do
      IO.eprintln s!"ERROR: {name} not found at: {path}"
      IO.eprintln "Run: cd firmware/opensbi && bash setup.sh"
      return 2

  IO.println s!"\nCompiling {cppPath}..."
  let handle ← JIT.compileAndLoad cppPath
  let wireIndices ← JIT.resolveWires handle SoCOutput.wireNames

  -- Load IMEM (boot.hex)
  let firmware ← loadHex bootHex
  let imemSize := min firmware.size (1 <<< 12)
  for i in [:imemSize] do
    let word := if h : i < firmware.size then firmware[i] else 0#32
    JIT.setMem handle 0 i.toUInt32 word.toNat.toUInt32

  -- Load DRAM
  let _ ← loadBinaryToDRAM handle opensbiPath 0x000000
  let _ ← loadBinaryToDRAM handle kernelPath  0x100000
  let _ ← loadBinaryToDRAM handle dtbPath     0x7C0000

  -- Self-loop oracle (same config as the existing JITLinuxBootTest).
  let config : SelfLoopConfig := {
    threshold := 200
    skipAmount := 1000
    pcWireArrayIdx := 0
    mtimeLoRegIdx := 54
    mtimeHiRegIdx := 55
    mtimecmpLoRegIdx := 56
    mtimecmpHiRegIdx := 57
    skipToTimerCompare := true
    maxSkip := 10_000_000
    pcTolerance := 8
  }
  let (oracle, _oracleStateRef) ← mkSelfLoopOracle config

  let uartBytesRef ← IO.mkRef (#[] : Array UInt8)
  let uartLineRef  ← IO.mkRef ("" : String)
  let markersRef ← IO.mkRef ({} : Markers)
  -- Trap / SATP / PTW tracer (mirrors verilator/tb_soc.cpp visibility).
  -- Default ON; SPARKLE_TRACE=0 skips per-cycle observation entirely.
  let traceRef ← Sparkle.IP.RV32.JITDebug.mkTracer
  let traceEnabled := (← IO.getEnv "SPARKLE_TRACE").getD "1" != "0"
  let verbosePTW := (← IO.getEnv "SPARKLE_TRACE_PTW").isSome

  IO.println s!"\nRunning Linux boot for up to {maxCycles} cycles..."
  let startTime ← IO.monoNanosNow
  let _ ← JIT.runOptimized handle maxCycles wireIndices oracle
    fun cycle vals => do
      let out := SoCOutput.fromWireValues vals
      if traceEnabled then
        Sparkle.IP.RV32.JITDebug.observe traceRef cycle out (verbose := verbosePTW)
      if out.uartValid then
        let byte := (out.uartData.toNat % 256).toUInt8
        uartBytesRef.modify (·.push byte)
        let ch := Char.ofNat byte.toNat
        if ch == '\n' then
          let line ← uartLineRef.get
          IO.println line
          markersRef.modify (·.step line)
          uartLineRef.set ""
        else
          uartLineRef.modify (·.push ch)
      let m ← markersRef.get
      if m.pass || m.fail then return false
      if cycle % 1_000_000 == 0 && cycle > 0 then
        IO.println s!"  [cycle {cycle}] PC=0x{hex32 out.pc.toNat}"
      return true

  let endTime ← IO.monoNanosNow
  let elapsedMs := (endTime - startTime) / 1_000_000
  let m ← markersRef.get
  let registered := m.registered
  let pass := m.pass
  let fail := m.fail
  let romPass := m.romPass
  let romFail := m.romFail
  let drvFail := m.drvFail

  let rem ← uartLineRef.get
  if !rem.isEmpty then IO.println rem

  let yn (b : Bool) : String := if b then "YES" else "no"
  IO.println "\n─────────────────────────────────────────────────────────"
  IO.println s!"  boot ROM selftest:    {if romFail then "FAIL" else if romPass then "PASS" else "not seen"}"
  IO.println s!"  driver registered:    {yn registered}"
  IO.println s!"  driver selftest FAIL: {yn drvFail}"
  IO.println s!"  userspace BITNET PASS: {yn pass}"
  IO.println s!"  userspace BITNET FAIL: {yn fail}"
  IO.println s!"  wall-clock:           {elapsedMs} ms"
  IO.println "─────────────────────────────────────────────────────────"

  JIT.destroy handle

  if m.ok then
    IO.println "\n✅ BitNet Linux driver test: PASS"
    return 0
  else
    IO.eprintln "\n❌ BitNet Linux driver test: FAIL"
    if !romPass || romFail then
      IO.eprintln "    boot ROM selftest did not pass"
    if drvFail then
      IO.eprintln "    driver probe selftest printed 'BITNET FAIL'"
    if !registered then
      IO.eprintln "    missing  'sparkle-bitnet … registered'  marker"
    if !pass then
      IO.eprintln "    missing  'BITNET PASS'  marker"
    if fail then
      IO.eprintln "    saw      'BITNET FAIL'  marker"
    return 1
