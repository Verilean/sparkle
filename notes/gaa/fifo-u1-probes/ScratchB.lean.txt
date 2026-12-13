import Tools.VedU1Deep
import Sparkle.Gaa.GenPCmd
namespace Tests.Gaa.ScratchB
open Lean Elab Command Term Meta
open Sparkle.Core.Domain Sparkle.Core.Signal Sparkle.Core
open Tools.VedU1Contract Tools.VedU1Entry Tools.VedU1Deep
open Sparkle.Gaa Sparkle.Gaa.Gen
attribute [local simp] Tools.VedU1Lemmas.ult_decide Tools.VedU1Lemmas.ule_decide
abbrev G : List Nat := [2,3,8,8,8,8]
abbrev I : List Nat := [1, 8, 1]
def rd (p : Port) (i : Nat) (h : i < G.length := by decide) : EP G I (G.get ⟨i,h⟩) := .regAt p ⟨i, h⟩
def slot1 : EP G I 2 := .add (rd .p1 0) (.slice (rd .p1 1) 1 0)
def deqR : RuleP G I :=
  .ofList (.and (.inp ⟨2, by decide⟩) (.not (.eq (rd .p0 1) (.const 0))))
    [⟨⟨0,by decide⟩, .p0, .add (rd .p0 0) (.const 1)⟩, ⟨⟨1,by decide⟩, .p0, .sub (rd .p0 1) (.const 1)⟩]
def enqR : RuleP G I :=
  .ofList (.and (.inp ⟨0, by decide⟩) (.not (.eq (rd .p1 1) (.const 4))))
    [⟨⟨1,by decide⟩, .p1, .add (rd .p1 1) (.const 1)⟩,
     ⟨⟨2,by decide⟩, .p1, .mux (.eq slot1 (.const 0)) (.inp ⟨1, by decide⟩) (rd .p1 2)⟩,
     ⟨⟨3,by decide⟩, .p1, .mux (.eq slot1 (.const 1)) (.inp ⟨1, by decide⟩) (rd .p1 3)⟩,
     ⟨⟨4,by decide⟩, .p1, .mux (.eq slot1 (.const 2)) (.inp ⟨1, by decide⟩) (rd .p1 4)⟩,
     ⟨⟨5,by decide⟩, .p1, .mux (.eq slot1 (.const 3)) (.inp ⟨1, by decide⟩) (rd .p1 5)⟩]
def deqOkE : E G I 1 := .and (.inp ⟨2, by decide⟩) (.not (.eq (.reg ⟨1, by decide⟩) (.const 0)))
def enqOkE : E G I 1 := .and (.inp ⟨0, by decide⟩) (.or (.not (.eq (.reg ⟨1, by decide⟩) (.const 4))) (.inp ⟨2, by decide⟩))
def firstE : E G I 8 := .mux (.eq (.reg ⟨0,by decide⟩) (.const 0)) (.reg ⟨2,by decide⟩) (.mux (.eq (.reg ⟨0,by decide⟩) (.const 1)) (.reg ⟨3,by decide⟩) (.mux (.eq (.reg ⟨0,by decide⟩) (.const 2)) (.reg ⟨4,by decide⟩) (.reg ⟨5,by decide⟩)))
def sys : SysP G I 10 := ⟨fun _ => BitVec.ofNat _ 0, [deqR, enqR], E.cat enqOkE (E.cat deqOkE firstE)⟩
gaa_circuitP sig (enqValid enqData deqReady) := sys
set_option sparkle.deepNoNative true in
#verify_elab_deep sig
#ved_u1_deep sig
end Tests.Gaa.ScratchB
