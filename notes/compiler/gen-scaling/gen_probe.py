#!/usr/bin/env python3
"""Generate Lean probes for generation-time scaling of an N x N PE mesh.

Usage: gen_probe.py OUTDIR N [N ...]

For each N writes OUTDIR/MeshInl<N>.lean (PE inlined into the top) and
OUTDIR/MeshHw<N>.lean (PE as a @[hardware_module]). Each probe times the
stages of `#writeVerilogDesign` separately and prints one line:

  SCALE variant=inl n=16 pes=256 elab_ms=... opt_ms=... emit_ms=... stmts=... bytes=...
"""
import sys
from pathlib import Path

HEADER = """import Sparkle
import Sparkle.Compiler.Elab

open Sparkle.Core.Domain Sparkle.Core.Signal

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace GenScaling{tag}{n}
"""

PE_INL = """
def peP {{dom : DomainConfig}} (aIn pIn w : Signal dom (BitVec 32)) : Signal dom (BitVec 32) :=
  Signal.register 0#32 (pIn + aIn * w)

def peA {{dom : DomainConfig}} (aIn : Signal dom (BitVec 32)) : Signal dom (BitVec 32) :=
  Signal.register 0#32 aIn
"""

PE_HW = """
structure PeOut (dom : DomainConfig) where
  aOut : Signal dom (BitVec 32)
  pOut : Signal dom (BitVec 32)

instance {{dom : DomainConfig}} : Sparkle.Core.HasDomain (PeOut dom) dom := ⟨⟩

@[hardware_module] def pe {{dom : DomainConfig}}
    (aIn pIn w : Signal dom (BitVec 32)) : PeOut dom :=
  circuit do
    let aReg ← Signal.reg (0#32)
    let pReg ← Signal.reg (0#32)
    let aS := (aReg : Signal dom (BitVec 32))
    let pS := (pReg : Signal dom (BitVec 32))
    aReg <~ aIn
    pReg <~ pIn + aIn * w
    return ({{ aOut := aS, pOut := pS }} : PeOut dom)
"""

FOOTER = """
open Lean Elab Command in
elab "#scale_probe" id:ident : command => do
  let declName ← liftCoreM (Lean.resolveGlobalConstNoOverload id)
  liftTermElabM do
    let t0 ← IO.monoMsNow
    let design ← Sparkle.Compiler.Elab.synthesizeHierarchical declName
    let stmts := design.modules.foldl (fun acc m => acc + m.body.length) 0
    IO.eprintln s!"stmts {{stmts}}"
    let t1 ← IO.monoMsNow
    let opt := design.modules.map Sparkle.IR.Optimize.optimizeModule
    let ostmts := opt.foldl (fun acc m => acc + m.body.length) 0
    IO.eprintln s!"opt_stmts {{ostmts}}"
    let t2 ← IO.monoMsNow
    let text := String.intercalate "\\n" (opt.map Sparkle.Backend.Verilog.emitModule)
    let bytes := text.utf8ByteSize
    IO.eprintln s!"bytes {{bytes}}"
    let t3 ← IO.monoMsNow
    IO.println s!"SCALE variant={tag} n={n} pes={pes} elab_ms={{t1 - t0}} opt_ms={{t2 - t1}} emit_ms={{t3 - t2}} modules={{design.modules.length}} stmts={{stmts}} opt_stmts={{ostmts}} bytes={{bytes}}"

#scale_probe mesh

end GenScaling{ntag}{n}
"""


def mesh(n: int, hw: bool) -> str:
    args = " ".join(f"a{i}" for i in range(n))
    out = [f"\ndef mesh {{dom : DomainConfig}}\n    ({args} : Signal dom (BitVec 32)) :\n    Signal dom (BitVec 32) :=",
           "  let zero : Signal dom (BitVec 32) := Signal.pure (0#32)"]
    for i in range(n):
        for j in range(n):
            a_in = f"a{i}" if j == 0 else f"a_{i}_{j-1}"
            p_in = "zero" if i == 0 else f"p_{i-1}_{j}"
            w = f"(Signal.pure ({i * n + j + 1}#32))"
            if hw:
                out.append(f"  let e_{i}_{j} := pe {a_in} {p_in} {w}")
                out.append(f"  let a_{i}_{j} := e_{i}_{j}.aOut")
                out.append(f"  let p_{i}_{j} := e_{i}_{j}.pOut")
            else:
                out.append(f"  let a_{i}_{j} := peA {a_in}")
                out.append(f"  let p_{i}_{j} := peP {a_in} {p_in} {w}")
    # Keep every PE live: xor-reduce the bottom row and the right column.
    live = [f"p_{n-1}_{j}" for j in range(n)] + [f"a_{i}_{n-1}" for i in range(n)]
    acc = live[0]
    for k, x in enumerate(live[1:]):
        out.append(f"  let r{k} := {acc} ^^^ {x}")
        acc = f"r{k}"
    out.append(f"  {acc}")
    return "\n".join(out) + "\n"


def main() -> None:
    outdir = Path(sys.argv[1])
    outdir.mkdir(parents=True, exist_ok=True)
    for n in map(int, sys.argv[2:]):
        for tag, hw in (("inl", False), ("hw", True)):
            name = f"Mesh{tag.capitalize()}{n}.lean"
            body = (HEADER.format(tag=tag.capitalize(), n=n)
                    + (PE_HW if hw else PE_INL).format()
                    + mesh(n, hw)
                    + FOOTER.format(tag=tag, ntag=tag.capitalize(), n=n, pes=n * n))
            (outdir / name).write_text(body)
            print(outdir / name)


if __name__ == "__main__":
    main()
