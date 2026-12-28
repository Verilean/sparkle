/-
  IP.PQC.Proof.ForsModel — the FORS unit as a pure state machine `fPhi` over the generated register function `fStep`
  (IP/PQC/Proof/ForsStep.lean): registers, the adapter's registers, the four memories (secBuf, wk, sig, P||S) and their
  read latches. That `fPhi` IS the generated circuit: `f_run_eq` (IP/PQC/Proof/ForsLink.lean). Notes section 15.7.
-/
import IP.PQC.Proof.ForsStep
import IP.PQC.Proof.SpArbiterBridge

set_option linter.unusedVariables false

namespace Sparkle.IP.PQC.Proof.ForsModel

open Sparkle.Core
open Sparkle.IP.PQC.Proof.ForsStep
open Sparkle.IP.PQC.Proof.DigestStep (vmux)
open Sparkle.IP.PQC.Proof.SpArbiterBridge (clInits clNext CS)

/-- The FORS unit's inputs at one cycle. -/
structure FInV where
  start : Bool
  loadEn : Bool
  loadData : BitVec 8
  loadIdxEn : Bool
  loadIdx : BitVec 10
  treeIn : BitVec 64
  leafIn : BitVec 32
  nTIn : BitVec 5
  rdAddr : BitVec 12
  rdy : Bool
  ov : Bool
  ob : BitVec 8
  dn : Bool

/-- The FORS unit's whole state. -/
structure FSt where
  L : HList fS
  C : HList CS
  Msec : BitVec 13 → BitVec 8
  Mwk : BitVec 10 → BitVec 8
  Msig : BitVec 12 → BitVec 8
  Mps : BitVec 7 → BitVec 8
  Dsec : BitVec 8
  Dwk : BitVec 8
  Dsig : BitVec 8
  Dps : BitVec 8

/-- One cycle of the FORS unit. -/
def fPhi (s : FSt) (x : FInV) : FSt :=
  let p := fun {α : Type} (f : HList fS → Bool → Bool → BitVec 8 → Bool → BitVec 10 → BitVec 64 → BitVec 32 → BitVec 5 →
      BitVec 12 → Bool → Bool → BitVec 8 → Bool → BitVec 8 → BitVec 8 → BitVec 8 → BitVec 8 → α) =>
    f s.L x.start x.loadEn x.loadData x.loadIdxEn x.loadIdx x.treeIn x.leafIn x.nTIn x.rdAddr x.rdy x.ov x.ob x.dn
      0#8 0#8 0#8 0#8
  { L := fStep s.L x.start x.loadEn x.loadData x.loadIdxEn x.loadIdx x.treeIn x.leafIn x.nTIn x.rdAddr x.rdy x.ov x.ob
      x.dn s.Dsec s.Dwk s.Dsig s.Dps
    C := clNext s.C (s.L.2.1 && p fLet_isHash) (p fLet_spDs) (p fLet_spOutLen) x.dn
    Msec := fun a => if p fPort_secByte_we && a == p fPort_secByte_wa then p fPort_secByte_wd else s.Msec a
    Mwk := fun a => if p fPort_wkByte_we && a == p fPort_wkByte_wa then p fPort_wkByte_wd else s.Mwk a
    Msig := fun a => if p fPort_sigByte_we && a == p fPort_sigByte_wa then p fPort_sigByte_wd else s.Msig a
    Mps := fun a => if p fPort_psMem_we && a == p fPort_psMem_wa then p fPort_psMem_wd else s.Mps a
    Dsec := s.Msec (p fPort_secByte_ra)
    Dwk := s.Mwk (p fPort_wkByte_ra)
    Dsig := s.Msig (p fPort_sigByte_ra)
    Dps := s.Mps (p fPort_psMem_ra) }

def fL0 : HList fS := (0#6, false, false, false, 0#3, 0#3, 0#3, 0#15, 0#10, 0#160, 0#176, 0#170, 0#64, 0#32, 0#5, 0#5,
  0#4, 0#10, 0#15, 0#4, 0#10, 0#10, 0#3, 0#12, false, 0#15, 0#13, false, 0#8, false, false, 0#7, 0#5, 0#5, ())

def fS0 : FSt := ⟨fL0, clInits, fun _ => 0#8, fun _ => 0#8, fun _ => 0#8, fun _ => 0#8, 0#8, 0#8, 0#8, 0#8⟩

end Sparkle.IP.PQC.Proof.ForsModel
