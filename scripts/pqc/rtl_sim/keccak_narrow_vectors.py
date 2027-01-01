#!/usr/bin/env python3
"""Writes the RTL vectors of the narrow Keccak-f candidate: per vector 25 input lanes then 25 expected lanes,
one 16-digit hex word per line. The permutation here is an independent Python Keccak-f[1600], checked on
start against hashlib's SHA3-256("abc") and the Keccak-256("") known answer before any vector is written.
Usage: keccak_narrow_vectors.py OUTFILE"""
import hashlib
import sys

M = (1 << 64) - 1
RC = [0x0000000000000001, 0x0000000000008082, 0x800000000000808A, 0x8000000080008000, 0x000000000000808B,
      0x0000000080000001, 0x8000000080008081, 0x8000000000008009, 0x000000000000008A, 0x0000000000000088,
      0x0000000080008009, 0x000000008000000A, 0x000000008000808B, 0x800000000000008B, 0x8000000000008089,
      0x8000000000008003, 0x8000000000008002, 0x8000000000000080, 0x000000000000800A, 0x800000008000000A,
      0x8000000080008081, 0x8000000000008080, 0x0000000080000001, 0x8000000080008008]
ROT = [[0, 36, 3, 41, 18], [1, 44, 10, 45, 2], [62, 6, 43, 15, 61], [28, 55, 25, 21, 56], [27, 20, 39, 8, 14]]


def rol(v, n):
    n %= 64
    return ((v << n) | (v >> (64 - n))) & M if n else v


def keccak_f(a):  # a[x + 5y]
    a = list(a)
    for rnd in range(24):
        c = [a[x] ^ a[x + 5] ^ a[x + 10] ^ a[x + 15] ^ a[x + 20] for x in range(5)]
        d = [c[(x + 4) % 5] ^ rol(c[(x + 1) % 5], 1) for x in range(5)]
        a = [a[i] ^ d[i % 5] for i in range(25)]
        b = [0] * 25
        for x in range(5):
            for y in range(5):
                b[y + 5 * ((2 * x + 3 * y) % 5)] = rol(a[x + 5 * y], ROT[x][y])
        a = [b[x + 5 * y] ^ ((~b[(x + 1) % 5 + 5 * y]) & b[(x + 2) % 5 + 5 * y]) for y in range(5) for x in range(5)]
        a[0] ^= RC[rnd]
    return a


def block(msg, pad):
    bs = bytearray(200)
    bs[:len(msg)] = msg
    bs[len(msg)] ^= pad
    bs[135] ^= 0x80
    return [int.from_bytes(bs[8 * i:8 * i + 8], "little") for i in range(25)]


def digest(st):
    return b"".join(st[i].to_bytes(8, "little") for i in range(4))


# self-check of the Python permutation
assert digest(keccak_f(block(b"abc", 0x06))) == hashlib.sha3_256(b"abc").digest()
assert digest(keccak_f(block(b"", 0x01))).hex() == "c5d2460186f7233c927e7db2dcc703c0e500b653ca82273b7bfad8045d85a470"

vs = [[0] * 25, [M] * 25, [1 << (2 * i + 1) for i in range(25)], list(range(25)),
      block(b"", 0x01), block(b"abc", 0x01), keccak_f([0] * 25),
      [1 << ((i * 7) % 64) for i in range(25)], [(1 << 63) | (1 << (16 * (i % 4))) for i in range(25)]]
x = 12345
for _ in range(12):
    st = []
    for _ in range(25):
        x = (x * 6364136223846793005 + 1442695040888963407) & M
        st.append(x)
    vs.append(st)
with open(sys.argv[1], "w") as f:
    for st in vs:
        for v in st + keccak_f(st):
            f.write("%016x\n" % v)
print(len(vs), "vectors")
