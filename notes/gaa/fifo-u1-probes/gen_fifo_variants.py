import sys
name,D,W=sys.argv[1],int(sys.argv[2]),int(sys.argv[3])
hw={2:1,4:2,8:3}[D]; cw=hw+1
gam=[hw,cw]+[W]*D
n=len(gam)
def fin(i): return f"⟨{i}, by decide⟩"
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
def slot1 : EP G I {hw} := .add (rd .p1 0) (.slice (rd .p1 1) {hw-1} 0)
def deqR : RuleP G I :=
  .ofList (.and (.inp ⟨2, by decide⟩) (.not (.eq (rd .p0 1) (.const 0))))
    [⟨⟨0,by decide⟩, .p0, .add (rd .p0 0) (.const 1)⟩, ⟨⟨1,by decide⟩, .p0, .sub (rd .p0 1) (.const 1)⟩]
def enqR : RuleP G I :=
  .ofList (.and (.inp ⟨0, by decide⟩) (.not (.eq (rd .p1 1) (.const {D}))))
    [⟨⟨1,by decide⟩, .p1, .add (rd .p1 1) (.const 1)⟩''' 
for k in range(D):
    out+=f''',
     ⟨⟨{2+k},by decide⟩, .p1, .mux (.eq slot1 (.const {k})) (.inp ⟨1, by decide⟩) (rd .p1 {2+k})⟩'''
out+=f''']
def deqOkE : E G I 1 := .and (.inp ⟨2, by decide⟩) (.not (.eq (.reg ⟨1, by decide⟩) (.const 0)))
def enqOkE : E G I 1 := .and (.inp ⟨0, by decide⟩) (.or (.not (.eq (.reg ⟨1, by decide⟩) (.const {D}))) (.inp ⟨2, by decide⟩))
'''
if D==2:
    out+=f"def firstE : E G I {W} := .mux (.eq (.reg ⟨0,by decide⟩) (.const 0)) (.reg ⟨2,by decide⟩) (.reg ⟨3,by decide⟩)\n"
else:
    out+=f"def firstE : E G I {W} := .mux (.eq (.reg ⟨0,by decide⟩) (.const 0)) (.reg ⟨2,by decide⟩) (.mux (.eq (.reg ⟨0,by decide⟩) (.const 1)) (.reg ⟨3,by decide⟩) (.mux (.eq (.reg ⟨0,by decide⟩) (.const 2)) (.reg ⟨4,by decide⟩) (.reg ⟨5,by decide⟩)))\n"
out+=f'''def sys : SysP G I {2+W} := ⟨fun _ => BitVec.ofNat _ 0, [deqR, enqR], E.cat enqOkE (E.cat deqOkE firstE)⟩
gaa_circuitP sig (enqValid enqData deqReady) := sys
set_option sparkle.deepNoNative true in
#verify_elab_deep sig
#ved_u1_deep sig
end Tests.Gaa.{name}
'''
open(f"Tests/Gaa/{name}.lean","w").write(out)
