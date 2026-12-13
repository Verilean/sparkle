import sys
name=sys.argv[1]; opts=set(sys.argv[2:])
D=2; W=8; hw=1; cw=2
gam=[hw,cw]+[W]*D
dl=",".join(map(str,gam))
slot = "(rd .p1 0)" if 'slothead' in opts else "(.add (rd .p1 0) (.slice (rd .p1 1) 0 0))"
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
def slot1 : EP G I {hw} := {slot}
def deqR : RuleP G I :=
  .ofList (.and (.inp ⟨2, by decide⟩) (.not (.eq (rd .p0 1) (.const 0))))
    [⟨⟨0,by decide⟩, .p0, .add (rd .p0 0) (.const 1)⟩, ⟨⟨1,by decide⟩, .p0, .sub (rd .p0 1) (.const 1)⟩]
def enqR : RuleP G I :=
  .ofList (.and (.inp ⟨0, by decide⟩) (.not (.eq (rd .p1 1) (.const {D}))))
    [⟨⟨1,by decide⟩, .p1, .add (rd .p1 1) (.const 1)⟩'''
for k in range(D):
    if 'plainwr' in opts:
        out+=f''',
     ⟨⟨{2+k},by decide⟩, .p1, .inp ⟨1, by decide⟩⟩'''
    else:
        out+=f''',
     ⟨⟨{2+k},by decide⟩, .p1, .mux (.eq slot1 (.const {k})) (.inp ⟨1, by decide⟩) (rd .p1 {2+k})⟩'''
out+=']\n'
if 'nodeq' in opts:
    sched="[enqR]"
else:
    sched="[deqR, enqR]"
if 'outreg' in opts:
    oe="(E.reg ⟨1,by decide⟩ : E G I 2)"; ow=2
else:
    out+=f'''def deqOkE : E G I 1 := .and (.inp ⟨2, by decide⟩) (.not (.eq (.reg ⟨1, by decide⟩) (.const 0)))
def enqOkE : E G I 1 := .and (.inp ⟨0, by decide⟩) (.or (.not (.eq (.reg ⟨1, by decide⟩) (.const {D}))) (.inp ⟨2, by decide⟩))
def firstE : E G I {W} := .mux (.eq (.reg ⟨0,by decide⟩) (.const 0)) (.reg ⟨2,by decide⟩) (.reg ⟨3,by decide⟩)
'''
    oe="E.cat enqOkE (E.cat deqOkE firstE)"; ow=2+W
out+=f'''def sys : SysP G I {ow} := ⟨fun _ => BitVec.ofNat _ 0, {sched}, {oe}⟩
gaa_circuitP sig (enqValid enqData deqReady) := sys
set_option sparkle.deepNoNative true in
#verify_elab_deep sig
#ved_u1_deep sig
end Tests.Gaa.{name}
'''
open(f"Tests/Gaa/{name}.lean","w").write(out)
