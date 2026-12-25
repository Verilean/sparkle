#!/usr/bin/env python3
"""Vectors for tb_keygen.sv (unit 2, KeygenHW): seed hex files and a manifest per case, from pqc_ref.py.
Manifest: line 1 = pk (P||root, 40 bytes hex); then one line per read-port entry: `level idx nbytes hex`
(level 0..b = kept node, 11 = surrogate j, 12 = P, 13 = prf, 14 = root). cases.txt line:
name seedfile manifest mode b expected-cycles|- neq-pk-hex|- ctl pk2-hex|-
  expected cycles: the measured JIT counts (Tests/PQC/KeygenHWJIT.lean, KeygenHWNarrowJIT.lean) where one
  exists; `-` for a b without a measured value (the bench then says "cycles not checked").
  ctl 0|1|2: output-holding control of the bench (seed_ctl.hex, pk2 = its reference pk).
Usage: make_keygen_vectors.py OUTDIR [bmax] [--only B] [--seed HEXFILE] [--ctl]
  default: every b in 1..bmax (default 2) plus the flipped-S and reset-mid-run controls (b = 2);
  --only B: just the case b = B (any b in 1..10), no controls; --seed: seed file (32 lines of one hex byte;
  default the test seed 0x80..0x9f); --ctl: add the holding control to a --only case."""
import os
import sys
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent))
import pqc_ref as r

args = sys.argv[1:]
only = None
seed_file = None
want_ctl = False
pos = []
while args:
    a = args.pop(0)
    if a == "--only": only = int(args.pop(0))
    elif a == "--seed": seed_file = args.pop(0)
    elif a == "--ctl": want_ctl = True
    else: pos.append(a)
out = Path(pos[0]); out.mkdir(parents=True, exist_ok=True)
bmax = int(pos[1]) if len(pos) > 1 else 2
if only is not None and not 1 <= only <= 10:
    sys.exit("--only B needs 1 <= B <= 10")
if seed_file:
    S = bytes(int(x, 16) for x in Path(seed_file).read_text().split())
    assert len(S) == 32, "seed file: 32 bytes, one hex byte per line"
else:
    S = bytes(0x80 + i for i in range(32))
S2 = bytearray(S); S2[7] ^= 0x10; S2 = bytes(S2)       # one flipped bit
S3 = bytearray(S); S3[20] ^= 0x55; S3 = bytes(S3)      # the second seed of the holding control
for n, d in (("seed", S), ("seed_flip", S2), ("seed_ctl", S3)):
    (out / f"{n}.hex").write_text("\n".join(f"{x:02x}" for x in d) + "\n")
# PQC_CORE=narrow: counts of Tests/PQC/KeygenHWNarrowJIT.lean (b = 3 not measured on the narrow core)
CYC = ({1: 245519, 2: 485685} if os.environ.get('PQC_CORE') == 'narrow'
       else {1: 150519, 2: 297433, 3: 591433})


def manifest(name, seed, b):
    pk, P, prf, kept, sur, root = r.keygen(seed, b)
    L = [pk.hex()]
    for z, lvl in enumerate(kept):
        L += [f"{z} {i} 20 {x.hex()}" for i, x in enumerate(lvl)]
    L += [f"11 {j} 20 {s.hex()}" for j, s in enumerate(sur)]
    L += [f"12 0 20 {P.hex()}", f"13 0 32 {prf.hex()}", f"14 0 20 {root.hex()}"]
    (out / f"{name}.man").write_text("\n".join(L) + "\n")
    return pk


def cyc(b): return str(CYC[b]) if b in CYC else "-"


cases = []
def case(b, ctl):
    manifest(f"b{b}", S, b)
    pk2 = r.keygen(S3, b)[0].hex() if ctl else "-"
    cases.append((f"b={b}", "seed", f"b{b}", 0, b, cyc(b), "-", ctl, pk2))


if only is not None:
    case(only, 1 if want_ctl else 0)
else:
    for b in range(1, bmax + 1):
        case(b, 2 if b == 1 else 1 if b == 2 else 0)
    pk2 = manifest("b2", S, 2)
    pkf = manifest("flip_b2", S2, 2)
    assert pkf != pk2
    cases.append(("control_flipS_b=2", "seed_flip", "flip_b2", 0, 2, cyc(2), pk2.hex(), 0, "-"))
    cases.append(("reset_mid_run_b=2", "seed", "b2", 2, 2, cyc(2), "-", 0, "-"))
(out / "cases.txt").write_text("\n".join(" ".join(map(str, c)) for c in cases) + "\n")
