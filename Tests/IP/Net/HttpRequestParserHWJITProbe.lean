/-
  PROBE — NOT IN CI.  Expected to FAIL (rc=1) until the design is fixed.

  Defect: `IP.Net.HTTP.httpRequestParser` state 4 (just after the recognised
  "GET ") clears the counter without looking at the byte
  (`cnt <~ mux isAt4 p0 cntNext`), so the byte that follows the prefix is never
  examined.  If that byte is the 'G' of another "GET ", the second prefix is missed.
  Inputs: "GET GET /" as 9 consecutive valid beats (no gap).
  Cycles: the first space beat is cycle 7 (gotRequest at 8), the second space beat
  is cycle 11.  Expected: two gotRequest pulses (cycles 8 and 12, the substring
  "GET " occurs at offsets 0 and 4).  Observed: one pulse (cycle 8).
  Suspected source: IP/Net/HTTP.lean httpRequestParser, the `isAt4` branch.
  With a one-cycle `valid` gap after the space the second prefix IS found (the
  counter is already 0), so the miss depends on beat spacing.
-/
import Tests.IP.Net.HttpHWJITTest

open Sparkle.Core.JIT
open Sparkle.Tests.IP.Net.NetHW
open Sparkle.Tests.IP.Net.HttpHWJITTest

namespace Sparkle.Tests.IP.Net.HttpRequestParserHWJITProbe

def main : IO Unit := do
  let rq ← httpReqTop.Sim.load
  let bs := ascii "GET GET /"
  let rows : Array Row := (Array.replicate 4 (mkB 0 false)) ++ (bs.toArray.map fun b => mkB b true) ++ Array.replicate 6 (mkB 0 false)
  let tr ← runJit rq.handle 1 rows
  JIT.destroy rq.handle
  let pulses := (List.range tr.size).filter fun c => tr[c]![0]! != 0
  let want := (occurrences bs).map fun i => 4 + i + 3 + 1
  IO.println s!"  gotRequest pulses at {pulses}, expected {want} (occurrences of \"GET \" at {occurrences bs})"
  if pulses == want then IO.println "PASS"
  else
    IO.println "FAIL (known defect: the byte after a recognised \"GET \" is skipped)"
    IO.Process.exit 1

end Sparkle.Tests.IP.Net.HttpRequestParserHWJITProbe
