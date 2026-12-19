import sys
name=sys.argv[1]; nd=int(sys.argv[2]); withhead=int(sys.argv[3])  # nd data regs, withhead 0/1
W=8; D=2
# regs: [head?(1)] count(2) d0..d{nd-1}
gam=([1] if withhead else [])+[2]+[W]*nd
off=1 if withhead else 0
cidx=off
dl=",".join(map(str,gam))
out=f'''import Tools.VedU1Deep
import Sparkle.Gaa.GenPCmd
namespace Tests.Gaa.{name}
open Lean Elab Command Term Meta
open Sparkle.Core.Domain Sparkle.Core.Signal Sparkle.Core
open Tools.VedU1Contract Tools.VedU1Entry Tools.VedU1Deep
open Sparkle.Gaa Sparkle.Gaa.Gen
attribute [local simp] Tools.VedU1Lemmas.ult_decide Tools.VedU1Lemmas.ule_decide
abbrev G : List Nat := [{dl}]
abbrev I : List Nat := [1, {W}, 1]
def rd (p : Port) (i : Nat) (h : i < G.length := by decide) : EP G I (G.get ⟨i,h⟩) := .regAt p ⟨i, h⟩
def deqR : RuleP G I :=
  .ofList (.and (.inp ⟨2, by decide⟩) (.not (.eq (rd .p0 {cidx}) (.const 0))))
    [⟨⟨{cidx},by decide⟩, .p0, .sub (rd .p0 {cidx}) (.const 1)⟩]
def enqR : RuleP G I :=
  .ofList (.and (.inp ⟨0, by decide⟩) (.not (.eq (rd .p1 {cidx}) (.const {D}))))
    [⟨⟨{cidx},by decide⟩, .p1, .add (rd .p1 {cidx}) (.const 1)⟩'''
for k in range(nd):
    out+=f''',
     ⟨⟨{off+1+k},by decide⟩, .p1, .inp ⟨1, by decide⟩⟩'''
out+=''']
'''
out+=f'''def sys : SysP G I 2 := ⟨fun _ => BitVec.ofNat _ 0, [deqR, enqR], E.reg ⟨{cidx},by decide⟩⟩
gaa_circuitP sig (enqValid enqData deqReady) := sys
set_option sparkle.deepNoNative true in
#verify_elab_deep sig
#ved_u1_deep sig
end Tests.Gaa.{name}
'''
open(f"Tests/Gaa/{name}.lean","w").write(out)
