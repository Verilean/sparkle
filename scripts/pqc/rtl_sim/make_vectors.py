#!/usr/bin/env python3
"""Writes the verifier RTL-simulation vectors (pk ‖ m ‖ sig, 6852 bytes, one hex byte per line) and
their expected results and verify cycle counts, from the official vectors copied in
Tests/PQC/LeanSphincsRef.lean (lean-sphincs 8cc0d760, formal/Tests/Spec.lean) and the ten Foundry
vectors in Tests/PQC/FoundryVectors.lean (evm/test/LeanSphincs.t.sol at the same SHA).
cases.txt lines: name expected-accept expected-cycles (cycles = the JIT count + 1, the bench counts
the start cycle). Usage: make_vectors.py OUTDIR"""
import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[3]
src = (ROOT / "Tests/PQC/LeanSphincsRef.lean").read_text().split("\n")


def grab(name):
    i = next(j for j, l in enumerate(src) if l.split(" ")[:2] == ["def", name])
    out = []
    while i < len(src) and src[i].strip():
        out.append(src[i])
        i += 1
    return bytes.fromhex("".join(re.findall(r'"([0-9a-f]*)"', "\n".join(out))))


pk, sig = grab("publicKey"), grab("signature")
hpk, hsig = grab("highPublicKey"), grab("highSignature")
rpk, rsig, w376 = grab("rootBitPublicKey"), grab("rootBitSignature"), grab("sum376Wots")
msg = bytes((i + 0xA0) & 255 for i in range(40))
N, K, A, V = 20, 17, 10, 40
l1 = N + K * (A + 1) * N + (4 + V * N + 5 * N)          # as Tests/PQC/LeanSphincsRef.lean `sum376Signature`
s376 = hsig[:l1] + w376 + hsig[l1 + 4 + V * N:]
FULL = 142648                                          # every full verify (JIT 142647)
cases = [("accept_std", pk, msg, sig, 1, FULL), ("accept_high", hpk, msg, hsig, 1, FULL),
         ("reject_reversed", pk, msg[::-1], sig, 0, 33686),
         ("reject_flip", pk, msg, sig[:-1] + bytes([sig[-1] ^ 1]), 0, FULL),
         ("reject_sum376", hpk, msg, s376, 0, 69178), ("reject_rootbit", rpk, msg, rsig, 0, FULL)]
fv = (ROOT / "Tests/PQC/FoundryVectors.lean").read_text()
body = fv[fv.index("def vectors"):]
for m in re.finditer(r'\("(python_[0-9a-z_]+)",(.*?)\)(?=,\n  \(|\s*\])', body, re.S):
    hexes = re.findall(r'hex \(?\s*((?:"[0-9a-f]*"\s*(?:\+\+)?\s*)+)', m.group(2))
    p_, m_, s_ = (bytes.fromhex("".join(re.findall(r'"([0-9a-f]*)"', h))) for h in hexes)
    cases.append(("foundry_" + m.group(1)[len("python_"):], p_, m_, s_, 1, FULL))
assert sum(c[0].startswith("foundry_") for c in cases) == 10, "expected 10 Foundry vectors"
out = Path(sys.argv[1])
out.mkdir(parents=True, exist_ok=True)
for name, p, m, s, exp, _ in cases:
    data = p + m + s
    assert len(data) == 6852, (name, len(data))
    (out / f"{name}.hex").write_text("\n".join(f"{b:02x}" for b in data) + "\n")
(out / "cases.txt").write_text("\n".join(f"{n} {e} {c}" for n, _, _, _, e, c in cases) + "\n")
