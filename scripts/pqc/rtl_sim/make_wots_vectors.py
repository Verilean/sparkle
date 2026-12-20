#!/usr/bin/env python3
"""Vectors for tb_wots.sv (unit 1, WotsHW): P||S hex files and cases.txt from pqc_ref.py.
cases.txt line: name hexfile mode layer tree leaf expected-pk-hex expected-cycles (cycles = the JIT count,
Tests/PQC/WotsHWJIT.lean). Usage: make_wots_vectors.py OUTDIR"""
import sys
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent))
import pqc_ref as r

out = Path(sys.argv[1]); out.mkdir(parents=True, exist_ok=True)
S = bytes(0x80 + i for i in range(32))                 # the test seed of Tests/PQC/LeanSphincsRef.lean
S2 = bytearray(S); S2[7] ^= 0x10; S2 = bytes(S2)       # control: one bit flipped
P, _ = r.derive(S, 10)                                 # keygen's P of the Standard profile (b = 10), as WotsHWJIT.testP
for n, d in (("ps", P + S), ("ps_flip", P + S2)):
    (out / f"{n}.hex").write_text("\n".join(f"{x:02x}" for x in d) + "\n")
import os
# PQC_CORE=narrow: cycle count of the unit on the narrow Keccak core (Tests/PQC/WotsHWNarrowJIT.lean)
CYC = 119959 if os.environ.get('PQC_CORE') == 'narrow' else 73371
cases = [("(0,0,0)", "ps", 0, 0, 0, 0), ("(0,3,17)", "ps", 0, 0, 3, 17), ("(1,5,31)", "ps", 0, 1, 5, 31),
         ("(2,0,0)", "ps", 0, 2, 0, 0), ("(2,0,1023)", "ps", 0, 2, 0, 1023),
         ("(0,3,17)_back_to_back", "ps", 1, 0, 3, 17),
         ("control_flipS_(2,0,0)", "ps_flip", 0, 2, 0, 0), ("reset_mid_run_(2,0,5)", "ps", 2, 2, 0, 5)]
lines = []
for name, f, mode, layer, tree, leaf in cases:
    pk = r.wots_pk(P, S2 if f == "ps_flip" else S, layer, tree, leaf)
    lines.append(f"{name} {f} {mode} {layer} {tree} {leaf} {pk.hex()} {CYC}")
assert r.wots_pk(P, S2, 2, 0, 0) != r.wots_pk(P, S, 2, 0, 0)
(out / "cases.txt").write_text("\n".join(lines) + "\n")
