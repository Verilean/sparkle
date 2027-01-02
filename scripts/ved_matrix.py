"""Generate reproducible U1 checks. Run with --help for selection options."""
import argparse
import hashlib
import itertools


AXES = {
    "op": ("signExtend", "shiftLeft", "ushiftRight"),
    "width": (2, 4, 8),
    "input": ("direct", "add"),
    "register": (False, True),
    "shape": ("flat", "shared", "inline", "inst"),
}

CYCLES = 64

# IR mutations, each applied to the first selected tuple it fits.  A mutant must be refused by the
# proof AND differ from Lean on the trace; both are pass conditions of the run (neither is
# conditional on the other).
MUTANTS = [
    ("dropReg", lambda r: r[3], "(dropReg)"),
    ("bumpInit", lambda r: r[3], "(bumpInit)"),
    ("addToSub", lambda r: r[2] == "add", "(swapOp .add .sub)"),
    ("addToXor", lambda r: r[2] == "add", "(swapOp .add .xor)"),
    ("shrToAsr", lambda r: r[0] == "ushiftRight", "(swapOp .shr .asr)"),
    ("shlToShr", lambda r: r[0] == "shiftLeft", "(swapOp .shl .shr)"),
    ("shiftAmount", lambda r: r[0] != "signExtend", "(bumpAnyConst)"),
]


def constant_output(row):
    """(x << 1) + (x << 1) = x << 2 is 0 at width 2: nothing a mutation changes is visible"""
    op, w, _, _, shape = row
    return op == "shiftLeft" and shape == "shared" and w == 2


# Every combination of these three factors is covered (on top of every pair of all factors): the
# operation, the register and the shape decide the structure the compiler and the proof see.
IMPORTANT = ("op", "register", "shape")


def cover(row):
    items = list(zip(AXES, row))
    imp = [x for x in items if x[0] in IMPORTANT]
    return set(itertools.combinations(items, 2)) | {tuple(imp)}


def select(seed, full):
    rows = list(itertools.product(*AXES.values()))
    rows.sort(key=lambda row: hashlib.sha256(f"{seed}:{row}".encode()).digest())
    target = set().union(*map(cover, rows))
    missing = target.copy()
    chosen = []
    while missing:
        row = max(rows, key=lambda r: len(cover(r) & missing))
        chosen.append(row)
        missing -= cover(row)
    if full:
        chosen = rows
    # Check each projection against the full Cartesian product independently.
    values = list(AXES.values())
    for i, j in itertools.combinations(range(len(AXES)), 2):
        if {(r[i], r[j]) for r in chosen} != set(itertools.product(values[i], values[j])):
            raise ValueError(f"missing pair: {i}, {j}")
    idx = [list(AXES).index(a) for a in IMPORTANT]
    if {tuple(r[i] for i in idx) for r in chosen} != set(itertools.product(*(values[i] for i in idx))):
        raise ValueError(f"missing combination of {IMPORTANT}")
    npairs = sum(1 for t in target if len(t) == 2)
    return chosen, npairs, len(target) - npairs


def tuple_name(row):
    op, w, source, reg, shape = row
    return f"{op}_{w}_{source}_{int(reg)}_{shape}"


def lean_of(decl, row):
    n = 2 if row[2] == "add" else 1
    xs = " ".join(f"xs[{i}]!" for i in range(n))
    f = decl if row[4] == "inst" else f"(@{decl} defaultDomain)"
    return f"(fun xs => leanTrace{n} {f} {xs})"


def emit(row, seed):
    op, w, source, reg, shape = row
    name = tuple_name(row)
    out = 2 * w if op == "signExtend" else w
    args = "a b" if source == "add" else "a"
    n = 2 if source == "add" else 1
    operand = "(a + b)" if source == "add" else "a"
    fn = f"(BitVec.signExtend {out} ·)" if op == "signExtend" else f"(BitVec.{op} · 1)"
    print(f"\n-- {name}")
    # inst: a `@[hardware_module]` child (a real instance), in the fixed domain it requires
    dom = "defaultDomain" if shape == "inst" else "dom"
    binder = "" if shape == "inst" else "{dom : DomainConfig} "
    if shape in ("inline", "inst"):
        # the operand computed by a separate declaration: inlined, or a child module
        attr = "@[hardware_module]\n" if shape == "inst" else ""
        print(f"{attr}def {name}_pre {binder}({args} : Signal {dom} (BitVec {w})) : "
              f"Signal {dom} (BitVec {w}) :=\n  {operand}")
        operand = f"({name}_pre {args})"
    for form in ("map", "functor"):
        one = f"Signal.map {fn} s" if form == "map" else f"{fn} <$> s"
        # shared: the operand feeds two copies of the operation
        body = f"({one}) + ({one})" if shape == "shared" else one
        if reg:
            body = f"Signal.register 0#{out} ({body})"
        decl = f"{name}_{form}"
        print(f"def {decl} {binder}({args} : Signal {dom} (BitVec {w})) : "
              f"Signal {dom} (BitVec {out}) :=\n  let s := {operand}\n  {body}")
        if shape == "inst":
            # `#ved_u1` covers one module; a real child instance is refused (checked by trace and RTL)
            print(f"run_cmd expectRefused \"order\" ``{decl} "
                  f"(discard <| Tools.VedU1Entry.vedU1EntryS ``{decl})")
        else:
            print(f"run_cmd checkPos ``{decl} 1")
        print(f"run_cmd traceCheck ``{decl} {w} {n} {seed} {CYCLES} {lean_of(decl, row)}")
    print(f"example {binder}({args} : Signal {dom} (BitVec {w})) : "
          f"{name}_map {args} = {name}_functor {args} := by rfl")


def emit_mutants(rows, seed):
    print("\n-- IR mutants of selected tuples: refused by the proof AND observably different from Lean")
    for kind, fits, mut in MUTANTS:
        row = next((r for r in rows if fits(r) and not constant_output(r) and r[4] != "inst"), None)
        if row is None:
            print(f"-- {kind}: no selected tuple fits")
            continue
        decl = f"{tuple_name(row)}_map"
        n = 2 if row[2] == "add" else 1
        print(f"run_cmd traceKill \"{kind} {decl}\" ``{decl} {row[1]} {n} {seed} {CYCLES} "
              f"{lean_of(decl, row)} {mut}")
        print(f"run_cmd do ctl `mut_{kind} ``{decl} "
              f"(← liftTermElabM do ofExcept ({mut} (← modOf ``{decl})))")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--seed", type=int, default=269)
    parser.add_argument("--full", action="store_true", help="exercise every tuple")
    parser.add_argument("--case", help="replay one named tuple from the full set")
    opts = parser.parse_args()
    rows, npairs, ntriples = select(opts.seed, opts.full or opts.case)
    if opts.case:
        rows = [r for r in rows if tuple_name(r) == opts.case]
        if not rows:
            parser.error("unknown case")
    else:
        print(f"-- {len(rows)} tuples, {npairs} factor pairs, {ntriples} combinations of "
              f"{'/'.join(IMPORTANT)}, both syntaxes, seed {opts.seed}")
    print("""import Tests.Ved.GenTrace
namespace Tests.Ved.GeneratedMatrix
open Lean Elab Command Term Meta Sparkle.Core.Domain Sparkle.Core.Signal
open Tests.Ved.U1EqLutCheck Tests.Ved.GenTrace
""")
    for row in rows:
        emit(row, opts.seed)
    emit_mutants(rows, opts.seed)
    print("""
-- Non-equivalent mutation with a witness: the sign bit changes the high bits.
def signedWide {dom : DomainConfig} (x : Signal dom (BitVec 4)) :=
  Signal.register 0#8 (Signal.map (BitVec.signExtend 8 ·) x)
def zeroWide {dom : DomainConfig} (x : Signal dom (BitVec 4)) :=
  Signal.register 0#8 (Signal.map (BitVec.zeroExtend 8 ·) x)
example : BitVec.signExtend 8 (8#4) ≠ BitVec.zeroExtend 8 (8#4) := by decide +kernel
run_cmd checkPos ``signedWide 1
run_cmd checkPos ``zeroWide 1
run_cmd do ctl `badExtension ``signedWide (← liftTermElabM (modOf ``zeroWide))
end Tests.Ved.GeneratedMatrix""")


if __name__ == "__main__":
    main()
