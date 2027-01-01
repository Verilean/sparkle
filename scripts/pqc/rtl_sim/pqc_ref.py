#!/usr/bin/env python3
"""Independent Python reference of the leanSPHINCS keygen pieces used by the RTL benches. Written from the
definitions in IP/PQC/LeanSphincs.lean (Spec.lean at the pinned SHA), not from the hardware or the Lean code's
helpers: own Keccak-f[1600], Keccak-256 (pad 0x01, NOT hashlib.sha3_256 which pads 0x06), SHAKE256 (checked
against hashlib.shake_256 at import), adrs, th, secrets, wotsPk, keygen."""
import hashlib

N, V, W = 20, 40, 16
TAG = b"leanSPHINCS"
CHAIN, WOTS_PK, TREE, WOTS_PRF, SURROGATE, KEYS = 0, 1, 2, 5, 8, 9
M64 = (1 << 64) - 1
RC = [0x1, 0x8082, 0x800000000000808a, 0x8000000080008000, 0x808b, 0x80000001, 0x8000000080008081,
      0x8000000000008009, 0x8a, 0x88, 0x80008009, 0x8000000a, 0x8000808b, 0x800000000000008b,
      0x8000000000008089, 0x8000000000008003, 0x8000000000008002, 0x8000000000000080, 0x800a,
      0x800000008000000a, 0x8000000080008081, 0x8000000000008080, 0x80000001, 0x8000000080008008]
ROT = [[0, 36, 3, 41, 18], [1, 44, 10, 45, 2], [62, 6, 43, 15, 61], [28, 55, 25, 21, 56], [27, 20, 39, 8, 14]]


def rol(x, n):
    n %= 64
    return ((x << n) | (x >> (64 - n))) & M64 if n else x


def keccak_f(a):  # a[x][y]
    for rc in RC:
        c = [a[x][0] ^ a[x][1] ^ a[x][2] ^ a[x][3] ^ a[x][4] for x in range(5)]
        d = [c[(x - 1) % 5] ^ rol(c[(x + 1) % 5], 1) for x in range(5)]
        a = [[a[x][y] ^ d[x] for y in range(5)] for x in range(5)]
        b = [[0] * 5 for _ in range(5)]
        for x in range(5):
            for y in range(5):
                b[y][(2 * x + 3 * y) % 5] = rol(a[x][y], ROT[x][y])
        a = [[b[x][y] ^ ((~b[(x + 1) % 5][y]) & b[(x + 2) % 5][y]) for y in range(5)] for x in range(5)]
        a[0][0] ^= rc
    return a


def sponge(data, rate, ds, outlen):
    p = bytearray(data) + bytes([ds])
    p += bytes(-len(p) % rate)
    p[-1] |= 0x80
    a = [[0] * 5 for _ in range(5)]
    for off in range(0, len(p), rate):
        for i in range(rate // 8):
            a[i % 5][i // 5] ^= int.from_bytes(p[off + 8 * i: off + 8 * i + 8], "little")
        a = keccak_f(a)
    out = b""
    while True:
        for i in range(rate // 8):
            out += a[i % 5][i // 5].to_bytes(8, "little")
        if len(out) >= outlen:
            return out[:outlen]
        a = keccak_f(a)


def keccak256(d): return sponge(d, 136, 0x01, 32)
def shake256(d, n): return sponge(d, 136, 0x1F, n)


assert keccak256(b"").hex() == "c5d2460186f7233c927e7db2dcc703c0e500b653ca82273b7bfad8045d85a470"
assert shake256(b"abc" * 100, 800) == hashlib.shake_256(b"abc" * 100).digest(800)


def be(w, x): return x.to_bytes(w, "big")
def adrs(layer, tree, typ, keypair=0, w2=0, w3=0): return be(1, layer) + be(8, tree) + be(1, typ) + be(4, keypair) + be(4, w2) + be(4, w3)
def th(P, a, x): return keccak256(P + a + x)[:N]


def secrets(P, S, count, a):
    o = shake256(P + a + S, count * N)
    return [o[i * N:(i + 1) * N] for i in range(count)]


def derive(S, b):
    o = shake256(TAG + bytes(8) + be(1, b) + adrs(0, 0, KEYS) + S, N + 32)
    return o[:N], o[N:]


def wots_pk(P, S, layer, tree, leaf):
    ends = b""
    for i, x in enumerate(secrets(P, S, V, adrs(layer, tree, WOTS_PRF, leaf))):
        for j in range(W - 1):
            x = th(P, adrs(layer, tree, CHAIN, leaf, i, j), x)
        ends += x
    return th(P, adrs(layer, tree, WOTS_PK, leaf), ends)


def keygen(S, b):
    """-> (pk, P, prf, kept levels, surrogates, root)"""
    P, prf = derive(S, b)
    kept = [[wots_pk(P, S, 2, 0, j) for j in range(2 ** b)]]
    for z in range(1, b + 1):
        low = kept[-1]
        kept.append([th(P, adrs(2, 0, TREE, 0, z, i), low[2 * i] + low[2 * i + 1]) for i in range(len(low) // 2)])
    sur = secrets(P, S, 20 - b, adrs(2, 0, SURROGATE)) if b < 20 else []
    root = kept[b][0]
    for j, s in enumerate(sur):
        root = th(P, adrs(2, 0, TREE, 0, b + j + 1, 0), root + s)
    return P + root, P, prf, kept, sur, root
