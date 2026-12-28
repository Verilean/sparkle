/-
  IP.PQC.Proof.KeygenModel — the keygen unit as a pure state machine `kPhi` over the generated register function `kStep`
  (IP/PQC/Proof/KeygenStep.lean): registers, the adapter's registers, the five memories (scratch, the three kept banks,
  S) and their read latches. That `kPhi` IS the generated circuit: `k_run_eq` (IP/PQC/Proof/KeygenLink.lean). Notes
  section 15.9.
-/
import IP.PQC.Proof.KeygenStep
import IP.PQC.Proof.SpArbiterBridge

set_option linter.unusedVariables false

namespace Sparkle.IP.PQC.Proof.KeygenModel

open Sparkle.Core
open Sparkle.IP.PQC.Proof.KeygenStep
open Sparkle.IP.PQC.Proof.DigestStep (vmux)
open Sparkle.IP.PQC.Proof.SpArbiterBridge (clInits clNext CS)

/-- The keygen unit's inputs at one cycle. -/
structure KInV where
  start : Bool
  bIn : BitVec 4
  loadEn : Bool
  loadData : BitVec 8
  rdLevel : BitVec 5
  rdIdx : BitVec 10
  rdByte : BitVec 5
  rdy : Bool
  ov : Bool
  ob : BitVec 8
  dn : Bool

/-- The keygen unit's whole state. -/
structure KSt where
  L : HList kS
  C : HList CS
  Mscr : BitVec 10 → BitVec 8
  Mk0 : BitVec 14 → BitVec 8
  Mk1 : BitVec 14 → BitVec 8
  Mk2 : BitVec 14 → BitVec 8
  Mps : BitVec 7 → BitVec 8
  Dscr : BitVec 8
  Dk0 : BitVec 8
  Dk1 : BitVec 8
  Dk2 : BitVec 8
  Dps : BitVec 8

/-- One cycle of the keygen unit. -/
def kPhi (s : KSt) (x : KInV) : KSt :=
  let p := fun {α : Type} (f : HList kS → Bool → BitVec 4 → Bool → BitVec 8 → BitVec 5 → BitVec 10 → BitVec 5 →
      Bool → Bool → BitVec 8 → Bool → BitVec 8 → BitVec 8 → BitVec 8 → BitVec 8 → BitVec 8 → α) =>
    f s.L x.start x.bIn x.loadEn x.loadData x.rdLevel x.rdIdx x.rdByte x.rdy x.ov x.ob x.dn 0#8 0#8 0#8 0#8 0#8
  { L := kStep s.L x.start x.bIn x.loadEn x.loadData x.rdLevel x.rdIdx x.rdByte x.rdy x.ov x.ob x.dn
      s.Dscr s.Dk0 s.Dk1 s.Dk2 s.Dps
    C := clNext s.C (s.L.2.1 && p kLet_isHash) (p kLet_spDs) (p kLet_spOutLen) x.dn
    Mscr := fun a => if p kPort_memByte_we && a == p kPort_memByte_wa then p kPort_memByte_wd else s.Mscr a
    Mk0 := fun a => if p kPort_memK0_we && a == p kPort_memK0_wa then p kPort_memK0_wd else s.Mk0 a
    Mk1 := fun a => if p kPort_memK1_we && a == p kPort_memK1_wa then p kPort_memK1_wd else s.Mk1 a
    Mk2 := fun a => if p kPort_memK2_we && a == p kPort_memK2_wa then p kPort_memK2_wd else s.Mk2 a
    Mps := fun a => if p kPort_psMem_we && a == p kPort_psMem_wa then p kPort_psMem_wd else s.Mps a
    Dscr := s.Mscr (p kPort_memByte_ra)
    Dk0 := s.Mk0 (p kPort_memK0_ra)
    Dk1 := s.Mk1 (p kPort_memK1_ra)
    Dk2 := s.Mk2 (p kPort_memK2_ra)
    Dps := s.Mps (p kPort_psMem_ra) }

def kL0 : HList kS := (0#6, false, false, false, 0#4, 0#3, 0#3, 0#16, 0#10, 0#160, 0#160, 0#176, 0#8, 0#32, 0#4,
  0#6, 0#10, 0#10, 0#10, 0#16, 0#16, 0#16, 0#11, 0#4, 0#5, false, false, 0#8, false, 0#2, 0#2, 0#7, 0#5, ())

def kS0 : KSt := ⟨kL0, clInits, fun _ => 0#8, fun _ => 0#8, fun _ => 0#8, fun _ => 0#8, fun _ => 0#8,
  0#8, 0#8, 0#8, 0#8, 0#8⟩

end Sparkle.IP.PQC.Proof.KeygenModel
