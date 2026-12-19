/-
  Thin `lean_exe` driver for `Sparkle.Tests.CircuitSeqCTest.main`
  (AllTests.lean calls the namespaced `main` directly).
-/
import Tests.CircuitSeqCTest

def main : IO Unit := Sparkle.Tests.CircuitSeqCTest.main
