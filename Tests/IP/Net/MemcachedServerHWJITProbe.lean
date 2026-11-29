/-
  PROBE — NOT IN CI.  Expected to FAIL (rc=1) until the design is fixed.

  Defect: `IP.Net.MemcachedServer.memcachedServer` never terminates a command line
  that ends in a bare LF.  In state KEY a LF is neither shifted into the key
  (`keyShift` excludes CR/LF) nor an end (`keyEndCR` tests CR only), so the parser
  stays in KEY, no `opStart` is pulsed, no reply is emitted, and the bytes of the
  next command are shifted into the key register.  Real memcached accepts "\n"
  terminated lines.
  Inputs: "get foo\n" (8 beats), then 60 idle cycles.  Cycle: last byte at 7.
  Expected: one reply run "END\r\n" (key miss) starting at 7 + 21.
  Observed: no outValid at all.
  Suspected source: IP/Net/MemcachedServer.lean, `keyEndCR` (state KEY) and the
  matching FINAL/LF handling.
-/
import Tests.IP.Net.MemcachedServerHWJITTest

open Sparkle.Core.JIT
open Sparkle.Tests.IP.Net.NetHW
open Sparkle.Tests.IP.Net.MemcachedServerHWJITTest

namespace Sparkle.Tests.IP.Net.MemcachedServerHWJITProbe

def main : IO Unit := do
  let h ← memcachedServerTop.Sim.load
  let w := ascii "get foo\n"
  let mut rows : Array Row := Array.replicate 4 #[0, 0]
  for b in w do rows := rows.push #[b, 1]
  let last := rows.size - 1
  rows := rows ++ Array.replicate 60 #[0, 0]
  let hw ← runHw h.handle rows
  JIT.destroy h.handle
  let runs := runsOf hw
  IO.println s!"  reply runs after \"get foo\\n\": {runs.map fun r => (r.1, r.2.length)}, expected one run \"END\\r\\n\" at {last + 21}"
  if runs == [(last + 21, ascii "END\r\n")] then IO.println "PASS"
  else
    IO.println "FAIL (known defect: a bare-LF terminated command is never executed)"
    IO.Process.exit 1

end Sparkle.Tests.IP.Net.MemcachedServerHWJITProbe
