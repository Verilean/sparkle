import Sparkle
import Sparkle.Compiler.Elab
import Tests.DRCTest

/-! The command-side contract of `reportDRC` and `sparkle.drc.strict`,
checked with `#guard_msgs` (message text AND severity; these run when the
file is compiled, so a broken contract fails the build):

* default: an error-class finding is logged as a warning and the command
  goes on;
* strict: an error-class finding is logged as an error and the command
  fails with `DRC failed with N error(s)`;
* strict with only warning-class findings: warnings, and the command
  succeeds. -/

namespace Sparkle.Tests.DRCEntryTest

open Sparkle.Compiler.Elab Sparkle.Compiler.DRC Sparkle.Tests.DRCTest

/--
warning: [DRC DRC002 error] module 'multi': 'q' is driven by 2 statements
    fix: merge the writes into one (e.g. a mux): conflicting drivers of a net resolve to X, and a variable written from several processes is illegal
-/
#guard_msgs in
run_meta reportDRC (checkModule multi)

set_option sparkle.drc.strict true in
/--
error: [DRC DRC002 error] module 'multi': 'q' is driven by 2 statements
    fix: merge the writes into one (e.g. a mux): conflicting drivers of a net resolve to X, and a variable written from several processes is illegal
---
error: DRC failed with 1 error(s) (sparkle.drc.strict is on)
-/
#guard_msgs in
run_meta reportDRC (checkModule multi)

set_option sparkle.drc.strict true in
/--
warning: [DRC DRC012 warning] module 'unusedIn': input 'b' is never read
    fix: remove the argument, or name it `_x` if it is unused on purpose
-/
#guard_msgs in
run_meta reportDRC (checkModule unusedIn)

-- Strict mode with a clean module: no message, no failure.
set_option sparkle.drc.strict true in
#guard_msgs in
run_meta reportDRC (checkModule clean)

end Sparkle.Tests.DRCEntryTest
