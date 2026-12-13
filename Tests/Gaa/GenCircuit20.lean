import Sparkle.Gaa.GenCmd
import Sparkle.Gaa.AxiomCheck

/-!
  GAA unit B, round 2: a 20-rule system through `gaa_circuit` itself (not `rules do`), measured.

  The same design as `Tests/Gaa/RulesDo20.lean`: five 8-bit channel registers `c0 .. c4`; inputs `go`
  (1 bit), `sel` (3 bit), `op` (2 bit), `d` (8 bit); per channel four rules `ld`, `inc`, `dec`, `clr`
  (20 rules, 190 ordered pairs in the will-fire chain); guards `go ∧ sel = k ∧ op = j`.  The core
  terms are written by hand (`E.add`, ...); the five `go ∧ sel = k` are Lean definitions `sK`, which
  `whnf` unfolds, so the generator sees a tree (as it does for `rules do`).

  Pass threshold, fixed BEFORE the measurement (this file is committed before it is first built;
  same as round 1):
  * what is measured: elaboration of this module (the `gaa_circuit` command: circuit text, the
    kernel-checked `eq_toSignal`, `T4`, and the axiom check), all dependencies already built;
    `lean Tests/Gaa/GenCircuit20.lean` alone, default options (no raised heartbeats or recursion
    depth), on this Pod = what `kjob -c 8` gives (8 CPUs, 24 GiB limit, Lean 4.36.0);
  * threshold: wall time under 120 s and peak resident set under 8 GiB (`time -v`, "Maximum resident
    set size");
  * U1 (`#ved_u1_deep`) is not run on this example (the 3-rule GCD alone took 7 min 47 s).
-/

namespace Tests.Gaa.GenCircuit20
open Sparkle.Gaa Sparkle.Gaa.Gen

abbrev Γ20 : List Nat := [8, 8, 8, 8, 8]
abbrev Δ20 : List Nat := [1, 3, 2, 8]

def goE : E Γ20 Δ20 1 := E.inp ⟨0, by decide⟩
def selE : E Γ20 Δ20 3 := E.inp ⟨1, by decide⟩
def opE : E Γ20 Δ20 2 := E.inp ⟨2, by decide⟩
def dE : E Γ20 Δ20 8 := E.inp ⟨3, by decide⟩

def c0E : E Γ20 Δ20 8 := E.reg ⟨0, by decide⟩
def c1E : E Γ20 Δ20 8 := E.reg ⟨1, by decide⟩
def c2E : E Γ20 Δ20 8 := E.reg ⟨2, by decide⟩
def c3E : E Γ20 Δ20 8 := E.reg ⟨3, by decide⟩
def c4E : E Γ20 Δ20 8 := E.reg ⟨4, by decide⟩
def s0 : E Γ20 Δ20 1 := E.and goE (E.eq selE (E.const 0))
def s1 : E Γ20 Δ20 1 := E.and goE (E.eq selE (E.const 1))
def s2 : E Γ20 Δ20 1 := E.and goE (E.eq selE (E.const 2))
def s3 : E Γ20 Δ20 1 := E.and goE (E.eq selE (E.const 3))
def s4 : E Γ20 Δ20 1 := E.and goE (E.eq selE (E.const 4))

def ld0 : Rule Γ20 Δ20 :=
  Rule.ofList (E.and s0 (E.eq opE (E.const 0)))
    [⟨⟨0, by decide⟩, dE⟩]
def inc0 : Rule Γ20 Δ20 :=
  Rule.ofList (E.and s0 (E.eq opE (E.const 1)))
    [⟨⟨0, by decide⟩, E.add c0E (E.const 1)⟩]
def dec0 : Rule Γ20 Δ20 :=
  Rule.ofList (E.and s0 (E.and (E.eq opE (E.const 2)) (E.not (E.eq c0E (E.const 0)))))
    [⟨⟨0, by decide⟩, E.sub c0E (E.const 1)⟩]
def clr0 : Rule Γ20 Δ20 :=
  Rule.ofList (E.and s0 (E.eq opE (E.const 3)))
    [⟨⟨0, by decide⟩, E.const 0⟩]
def ld1 : Rule Γ20 Δ20 :=
  Rule.ofList (E.and s1 (E.eq opE (E.const 0)))
    [⟨⟨1, by decide⟩, dE⟩]
def inc1 : Rule Γ20 Δ20 :=
  Rule.ofList (E.and s1 (E.eq opE (E.const 1)))
    [⟨⟨1, by decide⟩, E.add c1E (E.const 1)⟩]
def dec1 : Rule Γ20 Δ20 :=
  Rule.ofList (E.and s1 (E.and (E.eq opE (E.const 2)) (E.not (E.eq c1E (E.const 0)))))
    [⟨⟨1, by decide⟩, E.sub c1E (E.const 1)⟩]
def clr1 : Rule Γ20 Δ20 :=
  Rule.ofList (E.and s1 (E.eq opE (E.const 3)))
    [⟨⟨1, by decide⟩, E.const 0⟩]
def ld2 : Rule Γ20 Δ20 :=
  Rule.ofList (E.and s2 (E.eq opE (E.const 0)))
    [⟨⟨2, by decide⟩, dE⟩]
def inc2 : Rule Γ20 Δ20 :=
  Rule.ofList (E.and s2 (E.eq opE (E.const 1)))
    [⟨⟨2, by decide⟩, E.add c2E (E.const 1)⟩]
def dec2 : Rule Γ20 Δ20 :=
  Rule.ofList (E.and s2 (E.and (E.eq opE (E.const 2)) (E.not (E.eq c2E (E.const 0)))))
    [⟨⟨2, by decide⟩, E.sub c2E (E.const 1)⟩]
def clr2 : Rule Γ20 Δ20 :=
  Rule.ofList (E.and s2 (E.eq opE (E.const 3)))
    [⟨⟨2, by decide⟩, E.const 0⟩]
def ld3 : Rule Γ20 Δ20 :=
  Rule.ofList (E.and s3 (E.eq opE (E.const 0)))
    [⟨⟨3, by decide⟩, dE⟩]
def inc3 : Rule Γ20 Δ20 :=
  Rule.ofList (E.and s3 (E.eq opE (E.const 1)))
    [⟨⟨3, by decide⟩, E.add c3E (E.const 1)⟩]
def dec3 : Rule Γ20 Δ20 :=
  Rule.ofList (E.and s3 (E.and (E.eq opE (E.const 2)) (E.not (E.eq c3E (E.const 0)))))
    [⟨⟨3, by decide⟩, E.sub c3E (E.const 1)⟩]
def clr3 : Rule Γ20 Δ20 :=
  Rule.ofList (E.and s3 (E.eq opE (E.const 3)))
    [⟨⟨3, by decide⟩, E.const 0⟩]
def ld4 : Rule Γ20 Δ20 :=
  Rule.ofList (E.and s4 (E.eq opE (E.const 0)))
    [⟨⟨4, by decide⟩, dE⟩]
def inc4 : Rule Γ20 Δ20 :=
  Rule.ofList (E.and s4 (E.eq opE (E.const 1)))
    [⟨⟨4, by decide⟩, E.add c4E (E.const 1)⟩]
def dec4 : Rule Γ20 Δ20 :=
  Rule.ofList (E.and s4 (E.and (E.eq opE (E.const 2)) (E.not (E.eq c4E (E.const 0)))))
    [⟨⟨4, by decide⟩, E.sub c4E (E.const 1)⟩]
def clr4 : Rule Γ20 Δ20 :=
  Rule.ofList (E.and s4 (E.eq opE (E.const 3)))
    [⟨⟨4, by decide⟩, E.const 0⟩]

def ctl20Init : St Γ20 := fun _ => BitVec.ofNat _ 0
def ctl20Out : E Γ20 Δ20 40 := E.cat (E.cat (E.cat (E.cat c0E c1E) c2E) c3E) c4E
def ctl20Sys : Sys Γ20 Δ20 40 := ⟨ctl20Init, [ld0, inc0, dec0, clr0, ld1, inc1, dec1, clr1, ld2, inc2, dec2, clr2, ld3, inc3, dec3, clr3, ld4, inc4, dec4, clr4], ctl20Out⟩

gaa_circuit gen20 (go sel op d) := ctl20Sys

theorem gen20_rules : ctl20Sys.sched.length = 20 := rfl

#gaa_assert_axioms gen20.eq_toSignal gen20.T4

end Tests.Gaa.GenCircuit20
