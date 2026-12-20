#!/usr/bin/env python3
"""Vectors for tb_keygen.sv (unit 2, KeygenHW): seed hex files and a manifest per case, from pqc_ref.py.
Manifest: line 1 = pk (P||root, 40 bytes hex); then one line per read-port entry: `level idx nbytes hex`
(level 0..b = kept node, 11 = surrogate j, 12 = P, 13 = prf, 14 = root). cases.txt line:
name seedfile manifest mode b expected-cycles neq-pk-hex|-  (cycles = the JIT count, Tests/PQC/KeygenHWJIT.lean).
Usage: make_keygen_vectors.py OUTDIR [bmax]"""
import sys
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent))
import pqc_ref as r

out = Path(sys.argv[1]); out.mkdir(parents=True, exist_ok=True)
bmax = int(sys.argv[2]) if len(sys.argv) > 2 else 2
S = bytes(0x80 + i for i in range(32))
S2 = bytearray(S); S2[7] ^= 0x10; S2 = bytes(S2)
for n, d in (("seed", S), ("seed_flip", S2)):
    (out / f"{n}.hex").write_text("\n".join(f"{x:02x}" for x in d) + "\n")
import os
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


cases = []
for b in range(1, bmax + 1):
    manifest(f"b{b}", S, b)
    cases.append((f"b={b}", "seed", f"b{b}", 0, b, CYC[b], "-"))
pk2 = manifest("b2", S, 2)
pkf = manifest("flip_b2", S2, 2)
assert pkf != pk2
cases.append(("control_flipS_b=2", "seed_flip", "flip_b2", 0, 2, CYC[2], pk2.hex()))
cases.append(("reset_mid_run_b=2", "seed", "b2", 2, 2, CYC[2], "-"))
(out / "cases.txt").write_text("\n".join(" ".join(map(str, c)) for c in cases) + "\n")
