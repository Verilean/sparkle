import sys
name=sys.argv[1]; k=int(sys.argv[2]); w=int(sys.argv[3]); nr=int(sys.argv[4])  # k regs, width w, nr rules each writing all regs
gam=",".join([str(w)]*k)
out=f'''import Tools.VedU1Deep
import Sparkle.Gaa.GenPCmd
namespace Tests.Gaa.{name}
open Lean Elab Command Term Meta
open Sparkle.Core.Domain Sparkle.Core.Signal Sparkle.Core
open Tools.VedU1Contract Tools.VedU1Entry Tools.VedU1Deep
open Sparkle.Gaa Sparkle.Gaa.Gen
attribute [local simp] Tools.VedU1Lemmas.ult_decide Tools.VedU1Lemmas.ule_decide
abbrev G : List Nat := [{gam}]
abbrev I : List Nat := [1, {w}]
def rd (p : Port) (i : Nat) (h : i < G.length := by decide) : EP G I (G.get ⟨i,h⟩) := .regAt p ⟨i, h⟩
'''
for r in range(nr):
    ws=",\n     ".join(f"⟨⟨{i},by decide⟩, .p0, .add (rd .p0 {i}) (.inp ⟨1, by decide⟩)⟩" for i in range(k))
    out+=f'''def rule{r} : RuleP G I := .ofList (.inp ⟨0, by decide⟩)
    [{ws}]
'''
sched=", ".join(f"rule{r}" for r in range(nr))
out+=f'''def sys : SysP G I {w} := ⟨fun _ => BitVec.ofNat _ 0, [{sched}], E.reg ⟨0,by decide⟩⟩
gaa_circuitP sig (en d) := sys
set_option sparkle.deepNoNative true in
#verify_elab_deep sig
#ved_u1_deep sig
end Tests.Gaa.{name}
'''
open(f"Tests/Gaa/{name}.lean","w").write(out)
