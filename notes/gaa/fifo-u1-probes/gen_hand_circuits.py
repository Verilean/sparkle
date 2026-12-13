import sys
name=sys.argv[1]; k=int(sys.argv[2]); form=sys.argv[3]
regs="\n".join(f"    let h{i} ← Signal.reg (BitVec.ofNat 4 0)" for i in range(k))
lets="\n".join(f"    let r{i} := (h{i} : Signal defaultDomain (BitVec 4))" for i in range(k))
if form=='mux':
    nxt="\n".join(f"    h{i} <~ (Signal.mux en (r{i} + d) r{i} : Signal defaultDomain (BitVec 4))" for i in range(k))
elif form=='mask':
    nxt="\n".join(f"    h{i} <~ (((m &&& (r{i} + d)) ||| ((~~~m) &&& r{i})) : Signal defaultDomain (BitVec 4))" for i in range(k))
    lets+="\n    let m := (Signal.mux en (Signal.pure (BitVec.ofNat 4 15)) (Signal.pure (BitVec.ofNat 4 0)) : Signal defaultDomain (BitVec 4))"
elif form=='dcmp':
    nxt="\n".join(f"    h{i} <~ (Signal.mux en2 (r{i} + d) r{i} : Signal defaultDomain (BitVec 4))" for i in range(k))
    lets+="\n    let en2 := (d === (Signal.pure (BitVec.ofNat 4 3) : Signal defaultDomain (BitVec 4)) : Signal defaultDomain Bool)"
elif form=='rcmp':
    nxt="\n".join(f"    h{i} <~ (Signal.mux en2 (r{i} + d) r{i} : Signal defaultDomain (BitVec 4))" for i in range(k))
    lets+="\n    let en2 := (r0 === (Signal.pure (BitVec.ofNat 4 3) : Signal defaultDomain (BitVec 4)) : Signal defaultDomain Bool)"
elif form=='bv1':
    nxt="\n".join(f"    h{i} <~ (Signal.mux en2 (r{i} + d) r{i} : Signal defaultDomain (BitVec 4))" for i in range(k))
    lets+="\n    let en2 := (en === (Signal.pure (BitVec.ofNat 1 1) : Signal defaultDomain (BitVec 1)) : Signal defaultDomain Bool)"
elif form=='plain':
    nxt="\n".join(f"    h{i} <~ (r{i} + d : Signal defaultDomain (BitVec 4))" for i in range(k))
elif form=='if':
    nxt="    if en then\n"+"\n".join(f"      h{i} <~ (r{i} + d : Signal defaultDomain (BitVec 4))" for i in range(k))+"\n    else\n"+"\n".join(f"      h{i} <~ r{i}" for i in range(k))
ENTY = 'BitVec 1' if form=='bv1' else 'Bool'
out=f'''import Tools.VedU1Deep
import Sparkle.Core.CircuitMonad
import Sparkle.Core.CircuitDo
namespace Tests.Gaa.{name}
open Lean Elab Command Term Meta
open Sparkle.Core.Domain Sparkle.Core.Signal Sparkle.Core
open Tools.VedU1Contract Tools.VedU1Entry Tools.VedU1Deep
attribute [local simp] Tools.VedU1Lemmas.ult_decide Tools.VedU1Lemmas.ule_decide
def sig (en : Signal defaultDomain {ENTY}) (d : Signal defaultDomain (BitVec 4)) : Signal defaultDomain (BitVec 4) :=
  circuit do
{regs}
{lets}
{nxt}
    return r0
set_option sparkle.deepNoNative true in
#verify_elab_deep sig
#ved_u1_deep sig
end Tests.Gaa.{name}
'''
open(f"Tests/Gaa/{name}.lean","w").write(out)
