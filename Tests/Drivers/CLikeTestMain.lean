/-
  Thin `lean_exe` driver for `Sparkle.Tests.CLikeTest.main`
  (AllTests.lean calls the namespaced `main` directly).
-/
import Tests.CLikeTest

def main : IO Unit := Sparkle.Tests.CLikeTest.main
