#!/usr/bin/env python3
"""Writes the keygen `kept` memory image (65,536 lines, one hex byte each, for $readmemh) of the test seed at b = 10
from the independent Python reference (pqc_ref.py), for the warm run of tb_signer.sv.
Layout (gen_keygen_hw.py): node (z, i) at byte 20 (off z + i), off z = sum_{k<z} 2^(b-k); surrogate j at 40,940 + 20 j;
P at 41,320; prf at 41,340; root at 41,372.   Usage: kept_image.py OUT.hex [seed.hex]"""
import sys
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent))
import pqc_ref as r

out = Path(sys.argv[1])
S = bytes(int(x, 16) for x in Path(sys.argv[2]).read_text().split()) if len(sys.argv) > 2 else bytes(0x80 + i for i in range(32))
b = 10
pk, P, prf, kept, sur, root = r.keygen(S, b)
img = bytearray(65536)
off = 0
for z, lvl in enumerate(kept):
    for i, x in enumerate(lvl):
        img[20 * (off + i): 20 * (off + i) + 20] = x
    off += len(lvl)
for j, s in enumerate(sur): img[40940 + 20 * j: 40940 + 20 * j + 20] = s
img[41320:41340] = P; img[41340:41372] = prf; img[41372:41392] = root
out.write_text("\n".join(f"{x:02x}" for x in img) + "\n")
print("kept image written; pk", pk.hex())
