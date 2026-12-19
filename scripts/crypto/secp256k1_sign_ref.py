#!/usr/bin/env python3
"""Independent secp256k1 ECDSA reference (pure Python integers, no libraries).

Prints the expected (r, s) for the fixed public test vectors of
Tests/IP/Crypto/SignCoreSmallE2EJIT.lean.  s is the raw value
k^-1 (z + r d) mod n, without low-s normalisation, as the signer core returns it.

    python3 -I scripts/crypto/secp256k1_sign_ref.py
"""

P = 2**256 - 2**32 - 977
N = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
G = (0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798,
     0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8)


def add(a, b):
    if a is None:
        return b
    if b is None:
        return a
    (x1, y1), (x2, y2) = a, b
    if x1 == x2 and (y1 + y2) % P == 0:
        return None
    if a == b:
        lam = 3 * x1 * x1 * pow(2 * y1, P - 2, P) % P
    else:
        lam = (y2 - y1) * pow(x2 - x1, P - 2, P) % P
    x3 = (lam * lam - x1 - x2) % P
    return (x3, (lam * (x1 - x3) - y1) % P)


def mul(k, pt):
    acc = None
    while k:
        if k & 1:
            acc = add(acc, pt)
        pt = add(pt, pt)
        k >>= 1
    return acc


def sign(d, k, z):
    r = mul(k, G)[0] % N
    s = pow(k, N - 2, N) * (z + r * d) % N
    assert r != 0 and s != 0
    return r, s


# (d, k, z): public test values, not keys in use anywhere
VECTORS = [
    (1, 2, 3),
    (0x0123456789ABCDEF0123456789ABCDEF0123456789ABCDEF0123456789ABCDEF, 1, 0xC0FFEE),
    (0x1D, N - 1, 2**256 - 1),
    (N - 1, 0x7FFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFF, 0x5A5A),
]

if __name__ == "__main__":
    for d, k, z in VECTORS:
        r, s = sign(d, k, z)
        print(f"  (0x{d:X}, 0x{k:X}, 0x{z:X},\n   0x{r:064X},\n   0x{s:064X}),")
