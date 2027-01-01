"""Generate reproducible U1 checks. Run with --help for selection options."""
import argparse
import hashlib
import itertools


AXES = {
    "op": ("signExtend", "shiftLeft", "ushiftRight"),
    "width": (2, 4, 8),
    "input": ("direct", "add"),
    "register": (False, True),
}


def pairs(row):
    return set(itertools.combinations(zip(AXES, row), 2))


def select(seed, full):
    rows = list(itertools.product(*AXES.values()))
    rows.sort(key=lambda row: hashlib.sha256(f"{seed}:{row}".encode()).digest())
    target = set().union(*map(pairs, rows))
    missing = target.copy()
    chosen = []
    while missing:
        row = max(rows, key=lambda r: len(pairs(r) & missing))
        chosen.append(row)
        missing -= pairs(row)
    if full:
        chosen = rows
    # Check each projection against the full Cartesian product independently.
    for i, j in itertools.combinations(range(len(AXES)), 2):
        values = list(AXES.values())
        if {(r[i], r[j]) for r in chosen} != set(itertools.product(values[i], values[j])):
            raise ValueError(f"missing pair: {i}, {j}")
    return chosen, len(target)


def emit(row):
    op, w, source, reg = row
    name = f"{op}_{w}_{source}_{int(reg)}"
    out = 2 * w if op == "signExtend" else w
    args = "a b" if source == "add" else "a"
    operand = "(a + b)" if source == "add" else "a"
    fn = f"(BitVec.signExtend {out} ·)" if op == "signExtend" else f"(BitVec.{op} · 1)"
    print(f"\n-- {name}")
    for form, body in [("map", f"Signal.map {fn} {operand}"),
                       ("functor", f"{fn} <$> {operand}")]:
        decl = f"{name}_{form}"
        if reg:
            body = f"Signal.register 0#{out} ({body})"
        print(f"def {decl} {{dom : DomainConfig}} ({args} : Signal dom (BitVec {w})) : "
              f"Signal dom (BitVec {out}) :=\n  {body}")
        print(f"run_cmd checkPos ``{decl} 1")
    print(f"example {{dom : DomainConfig}} ({args} : Signal dom (BitVec {w})) : "
          f"{name}_map {args} = {name}_functor {args} := by rfl")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--seed", type=int, default=269)
    parser.add_argument("--full", action="store_true", help="exercise every tuple")
    parser.add_argument("--case", help="replay one named tuple from the full set")
    opts = parser.parse_args()
    rows, count = select(opts.seed, opts.full or opts.case)
    if opts.case:
        rows = [r for r in rows if f"{r[0]}_{r[1]}_{r[2]}_{int(r[3])}" == opts.case]
        if not rows:
            parser.error("unknown case")
    else:
        print(f"-- {len(rows)} tuples, {count} factor pairs, both syntaxes, seed {opts.seed}")
    print("""import Tests.Ved.U1EqLutCheck
namespace Tests.Ved.GeneratedMatrix
open Lean Elab Command Term Meta Sparkle.Core.Domain Sparkle.Core.Signal
open Tests.Ved.U1EqLutCheck
""")
    for row in rows:
        emit(row)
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
