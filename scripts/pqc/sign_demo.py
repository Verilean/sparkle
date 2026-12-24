#!/usr/bin/env python3
"""Host side of the leanSPHINCS hardware-signer TEST-KEY demo (notes/pqc/sign-demo.md).

Sends a message over the frame of notes/pqc/contract.md 5.1 (cmd 1 || len 2 BE || payload; response status 1 || len 2 BE ||
payload) to the signer and verifies the returned 6,772-byte signature with an independent pure-Python verifier
(`verify` below, written from `verify` of IP/PQC/LeanSphincs.lean with the Keccak of scripts/pqc/rtl_sim/pqc_ref.py).
No part of signing is done here: the host moves bytes and checks.

  python3 -I scripts/pqc/sign_demo.py --port /dev/cu.usbserial-XXXX [--text "hello" | --msg-hex 80 bytes hex]
  python3 -I scripts/pqc/sign_demo.py --sim RUNNER --text "hello"      RUNNER REQ.hex RESP.hex : see scripts/pqc/rtl_sim/run_sign_top.sh
  python3 -I scripts/pqc/sign_demo.py --selftest                       verifier checks on the committed official vector (no hardware)

Transports: --port (serial, 115200 8N1, termios, stdlib only) or --sim (an RTL/JIT driver exchanging hex files).
Message: 40 bytes. --text S uses SHAKE256(S)[:40] (the profile signs a 40-byte message, normally a digest).
Exit status 0 only if the signature verifies against the public key the device returned AND (with --expect-pk) that key
equals the expected one. The key is the built-in TEST seed of the bitstream; never use it for anything of value."""
import argparse, hashlib, os, select, subprocess, sys, tempfile, termios, time
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE / "rtl_sim"))
import pqc_ref as r  # independent Keccak / adrs / th (checked against hashlib at import)

N, V, W, K, A, T = 20, 40, 16, 17, 10, 375
LAYERS = [5, 5, 20]
FRAME = bytes([0x00, 0x12]) + b"leanSPHINCS:160-v1"
CHAIN, WOTS_PK, TREE, FORS_TREE, FORS_ROOTS, ENCODING = 0, 1, 2, 3, 4, 7
SIG = N + K * (A + 1) * N + sum(4 + V * N + h * N for h in LAYERS)  # 6772
assert SIG == 6772


# ---- independent verifier (spec `verify`)
def chunks(x, size): return [x[i:i + size] for i in range(0, len(x), size)]
def th(P, a, x): return r.th(P, a, x)
def digits(P, layer, tree, leaf, M, counter):
    h = int.from_bytes(r.keccak256(P + r.adrs(layer, tree, ENCODING, leaf) + M + counter), "big")
    return [(h >> (256 - 4 * (i + 1))) % 16 for i in range(V)]
def climb(node, value, index, path):
    for z, sib in enumerate(path):
        value = node(z + 1, index >> (z + 1), value + sib if (index >> z) % 2 == 0 else sib + value)
    return value
def position(index, layer):
    e = index >> sum(LAYERS[:layer])
    return e >> LAYERS[layer], e % (1 << LAYERS[layer])
def digest(R, P, root, m):
    d = r.keccak256(R + P + root + FRAME + m)
    bits = int.from_bytes(d[:22], "big")
    index = (int.from_bytes(d[22:26], "big") % (1 << 25)) * 32 + d[26] % 32
    return index, [(bits >> (176 - A * (c + 1))) % (1 << A) for c in range(K)]
def fors_pk(P, tree, leaf, indices, sig):
    roots = b""
    for c, (s, op) in enumerate(zip(indices, chunks(sig, (A + 1) * N))):
        node = lambda z, i, x, c=c: th(P, r.adrs(0, tree, FORS_TREE, leaf, z, c * (1 << (A - z)) + i), x)
        roots += climb(node, node(0, s, op[:N]), s, chunks(op[N:], N))
    return th(P, r.adrs(0, tree, FORS_ROOTS, leaf), roots)
def verify_layer(P, index, layer, M, sig):
    tree, leaf = position(index, layer)
    x = digits(P, layer, tree, leaf, M, sig[:4])
    if sum(x) != T: return None
    ends = b""
    for i, v in enumerate(chunks(sig[4:4 + V * N], N)):
        for j in range(x[i], W - 1): v = th(P, r.adrs(layer, tree, CHAIN, leaf, i, j), v)
        ends += v
    pk = th(P, r.adrs(layer, tree, WOTS_PK, leaf), ends)
    node = lambda z, i, y: th(P, r.adrs(layer, tree, TREE, 0, z, i), y)
    return climb(node, pk, leaf, chunks(sig[4 + V * N:], N))
def verify(pk, m, sig):
    if len(pk) != 2 * N or len(m) != 40 or len(sig) != SIG: return False
    P, root = pk[:N], pk[N:]
    index, indices = digest(sig[:N], P, root, m)
    tree, leaf = position(index, 0)
    M = fors_pk(P, tree, leaf, indices, sig[N:N + K * (A + 1) * N])
    s = sig[N + K * (A + 1) * N:]
    for layer, size in ((0, 4 + V * N + 5 * N), (1, 4 + V * N + 5 * N), (2, len(s))):
        M = verify_layer(P, index, layer, M, s[:size]); s = s[size:]
        if M is None: return False
    return M == root


# ---- transports
class Serial:
    def __init__(self, port, baud=termios.B115200):
        self.fd = os.open(port, os.O_RDWR | os.O_NOCTTY)
        a = termios.tcgetattr(self.fd)
        a[0] = 0; a[1] = 0; a[3] = 0                                   # iflag, oflag, lflag: raw
        a[2] = termios.CS8 | termios.CREAD | termios.CLOCAL           # 8N1, no flow control
        a[4] = a[5] = baud; a[6][termios.VMIN] = 0; a[6][termios.VTIME] = 0
        termios.tcsetattr(self.fd, termios.TCSANOW, a); termios.tcflush(self.fd, termios.TCIOFLUSH)
    def exchange(self, req, timeout):
        os.write(self.fd, req)
        buf = bytearray(); t0 = time.time(); need = 3
        while len(buf) < need:
            left = timeout - (time.time() - t0)
            if left <= 0: raise TimeoutError(f"timeout: {len(buf)} of {need} response bytes")
            if select.select([self.fd], [], [], min(left, 1.0))[0]:
                buf += os.read(self.fd, 4096)
                if len(buf) >= 3: need = 3 + int.from_bytes(buf[1:3], "big")
        return bytes(buf)
class Sim:
    def __init__(self, runner): self.runner = runner
    def exchange(self, req, timeout):
        with tempfile.TemporaryDirectory() as d:
            rq, rs = Path(d, "req.hex"), Path(d, "resp.hex")
            rq.write_text("\n".join(f"{b:02x}" for b in req) + "\n")
            subprocess.run([self.runner, str(rq), str(rs)], check=True)
            return bytes(int(x, 16) for x in rs.read_text().split())

def frame(cmd, payload=b""): return bytes([cmd]) + len(payload).to_bytes(2, "big") + payload
def parse(resp):
    if len(resp) < 3 or len(resp) != 3 + int.from_bytes(resp[1:3], "big"): raise ValueError(f"malformed response ({len(resp)} bytes)")
    return resp[0], resp[3:]
STATUS = {0: "ok", 1: "length", 2: "unknown cmd", 3: "no key", 4: "limit", 5: "attempts", 6: "bad used-count"}

def selftest():
    # the committed official vector lives in Tests/PQC/LeanSphincsRef.lean; `pqc-signer-ref official DIR` writes it as hex
    d = Path(sys.argv[sys.argv.index("--selftest") + 1]) if len(sys.argv) > sys.argv.index("--selftest") + 1 else None
    if d is None: sys.exit("--selftest DIR (DIR from `pqc-signer-ref official DIR`: pk.hex msg.hex exp.hex)")
    rd = lambda n: bytes(int(x, 16) for x in (d / n).read_text().split())
    pk, m, sig = rd("pk.hex"), rd("msg.hex"), rd("exp.hex")
    ok = verify(pk, m, sig)
    bad = [verify(pk, m, bytes([sig[i] ^ 1]) + sig[1:]) if i == 0 else verify(pk, m, sig[:i] + bytes([sig[i] ^ 1]) + sig[i + 1:])
           for i in (0, 25, 3000, 3800, 4700, 5600, 6771)]
    wrongm = verify(pk, m[:-1] + bytes([m[-1] ^ 1]), sig); wrongpk = verify(bytes([pk[0] ^ 1]) + pk[1:], m, sig)
    print(f"official vector verifies: {ok}; one flipped bit at 7 positions rejected: {not any(bad)}; wrong message rejected: {not wrongm}; wrong pk rejected: {not wrongpk}")
    sys.exit(0 if ok and not any(bad) and not wrongm and not wrongpk else 1)

def main():
    if "--selftest" in sys.argv: selftest()
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--port"); ap.add_argument("--sim", metavar="RUNNER")
    g = ap.add_mutually_exclusive_group(required=True)
    g.add_argument("--text"); g.add_argument("--msg-hex")
    ap.add_argument("--expect-pk", help="hex of the expected 40-byte public key")
    ap.add_argument("--verify-pk", help="hex of a 40-byte key to verify against instead of the device read-out (only for the warm RTL simulation, whose key read-out registers are not filled because the keygen is not run; a real device is verified against its own read-out)")
    ap.add_argument("--timeout", type=float, default=120.0)
    ap.add_argument("--out", help="write the signature (hex) here")
    a = ap.parse_args()
    if bool(a.port) == bool(a.sim): ap.error("exactly one of --port / --sim")
    m = hashlib.shake_256(a.text.encode()).digest(40) if a.text is not None else bytes.fromhex(a.msg_hex)
    if len(m) != 40: ap.error("message must be 40 bytes")
    tr = Serial(a.port) if a.port else Sim(a.sim)
    t0 = time.time()
    if a.sim:   # one simulation run for both frames (a cold keygen is paid once); the runner is told the number of frames
        resp = tr.exchange(frame(0x02) + frame(0x03, m), a.timeout)
        n1 = 3 + int.from_bytes(resp[1:3], "big")
        first, second = resp[:n1], resp[n1:]
    else: first = tr.exchange(frame(0x02), 60)
    st, pk = parse(first)
    print(f"KEYGEN/public key: status {st} ({STATUS.get(st, '?')}), {len(pk)} bytes, {time.time() - t0:.1f} s")
    if st != 0 or len(pk) != 40: sys.exit(1)
    print("public key", pk.hex())
    if a.expect_pk and pk.hex() != a.expect_pk.lower(): print("public key differs from --expect-pk"); sys.exit(1)
    if a.verify_pk: pk = bytes.fromhex(a.verify_pk); print("verifying against --verify-pk", pk.hex())
    t1 = time.time()
    st, sig = parse(second if a.sim else tr.exchange(frame(0x03, m), a.timeout))
    print(f"SIGN: status {st} ({STATUS.get(st, '?')}), {len(sig)} bytes, {time.time() - t1:.1f} s; message {m.hex()}")
    if st != 0: sys.exit(1)
    if a.out: Path(a.out).write_text(sig.hex() + "\n")
    print("signature sha256", hashlib.sha256(sig).hexdigest())
    t2 = time.time(); ok = verify(pk, m, sig)
    print(f"independent verifier (pure Python): {'ACCEPT' if ok else 'REJECT'} ({time.time() - t2:.1f} s)")
    sys.exit(0 if ok else 1)

if __name__ == "__main__": main()
