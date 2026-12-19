#!/usr/bin/env python3
"""Host tool for the Tang Nano 20K ternary matrix-vector unit.

Contract: notes/tang20k/bitlinear-plan.md (frozen at 71c8e3f6).  Pure Python, no
libraries beyond the standard library.

    python3 -I host/tang20k/matvec.py selftest VECTORS     # no hardware
    python3 -I host/tang20k/matvec.py --port /dev/ttyUSB1 id
    python3 -I host/tang20k/matvec.py --port /dev/ttyUSB1 demo --seed 1 --runs 5

`ref_matvec` is an independent integer reference (code 3 decodes to 0, x are
signed bytes).  `selftest` compares it with the vectors printed by the Lean
reference (`lake exe tang20k-matvec-vectors`) and checks frame encoding.

On the Tang Nano 20K the FPGA UART is the interface-01 port (usually
/dev/ttyUSB1; ttyUSB0 is JTAG), and the BL616 bridge forwards host-to-FPGA
bytes only after DTR/RTS are pulsed (done in `open_port`).
"""
import os
import sys
import time

ROWS = COLS = 64
STATUS = {0: "ok", 1: "bad checksum", 2: "bad length", 3: "bad offset",
          4: "unknown cmd", 5: "no weights", 6: "no result"}


# --- reference ---------------------------------------------------------------

def decode(code):
    return {0: -1, 1: 0, 2: 1, 3: 0}[code & 3]


def ref_matvec(W, x):
    """W: 64 rows of 64 codes (0..3); x: 64 ints in [-128, 127]."""
    assert len(W) == ROWS and all(len(r) == COLS for r in W)
    assert len(x) == COLS and all(-128 <= v <= 127 for v in x)
    return [sum(decode(c) * v for c, v in zip(row, x)) for row in W]


def pack_w(W):
    """1024 weight bytes: byte 16 i + q holds columns 4q..4q+3 of row i, column 4q+r in bits 2r+1..2r."""
    out = bytearray()
    for row in W:
        for q in range(16):
            b = 0
            for r in range(4):
                b |= (row[4 * q + r] & 3) << (2 * r)
            out.append(b)
    return bytes(out)


# --- frames ------------------------------------------------------------------

def frame(cmd, payload=b"", sum_adj=0):
    body = bytes([cmd, len(payload) & 0xFF, len(payload) >> 8]) + bytes(payload)
    return b"\xA5" + body + bytes([(sum(body) + sum_adj) & 0xFF])


def parse_resp(bs):
    """-> (status, cmd, payload) or raise ValueError."""
    if len(bs) < 6 or bs[0] != 0x5A:
        raise ValueError(f"bad response header: {bs[:6].hex()}")
    st, cmd, lo, hi = bs[1], bs[2], bs[3], bs[4]
    n = lo | (hi << 8)
    if len(bs) != n + 6:
        raise ValueError(f"response length {len(bs)} != {n + 6}")
    payload = bs[5:5 + n]
    if (st + cmd + lo + hi + sum(payload)) & 0xFF != bs[5 + n]:
        raise ValueError("bad response checksum")
    return st, cmd, payload


def y_of(payload):
    ys = []
    for i in range(64):
        v = payload[2 * i] | (payload[2 * i + 1] << 8)
        ys.append(v - 65536 if v >= 32768 else v)
    cycles = int.from_bytes(payload[128:132], "little")
    return ys, cycles


# --- serial ------------------------------------------------------------------

def open_port(path, baud=115200):
    import termios
    import fcntl
    import array
    fd = os.open(path, os.O_RDWR | os.O_NOCTTY)
    iflag, oflag, cflag, lflag, _i, _o, cc = termios.tcgetattr(fd)
    spd = getattr(termios, f"B{baud}")
    cflag = ((cflag | termios.CLOCAL | termios.CREAD) & ~termios.CSIZE) | termios.CS8
    cflag &= ~(termios.PARENB | termios.CSTOPB | termios.CRTSCTS)
    iflag &= ~(termios.IXON | termios.IXOFF | termios.IXANY | termios.INLCR |
               termios.ICRNL | termios.IGNCR | termios.ISTRIP | termios.INPCK | termios.BRKINT)
    oflag &= ~termios.OPOST
    lflag &= ~(termios.ICANON | termios.ECHO | termios.ECHOE | termios.ISIG | termios.IEXTEN)
    cc = list(cc)
    cc[termios.VMIN] = 0
    cc[termios.VTIME] = 1  # 0.1 s read timeout
    termios.tcsetattr(fd, termios.TCSANOW, [iflag, oflag, cflag, lflag, spd, spd, cc])
    TIOCMGET, TIOCMSET, DTR, RTS = 0x5415, 0x5418, 0x002, 0x004
    for d, r in [(1, 1), (0, 0), (1, 0), (0, 1), (1, 1)]:
        b = array.array('i', [0])
        fcntl.ioctl(fd, TIOCMGET, b, True)
        v = b[0]
        v = (v | DTR) if d else (v & ~DTR)
        v = (v | RTS) if r else (v & ~RTS)
        fcntl.ioctl(fd, TIOCMSET, array.array('i', [v]))
        time.sleep(0.03)
    time.sleep(0.1)
    termios.tcflush(fd, termios.TCIOFLUSH)
    return fd


class Device:
    def __init__(self, fd, timeout=1.0):
        self.fd = fd
        self.timeout = timeout

    def _read(self, n, deadline):
        buf = b""
        while len(buf) < n and time.monotonic() < deadline:
            buf += os.read(self.fd, n - len(buf))
        return buf

    def transact(self, fr):
        """Send one frame, wait for its response; on a timeout wait for silence and retry once."""
        import termios
        for attempt in range(2):
            os.write(self.fd, fr)
            termios.tcdrain(self.fd)
            deadline = time.monotonic() + self.timeout
            head = self._read(5, deadline)
            if len(head) == 5 and head[0] == 0x5A:
                n = head[3] | (head[4] << 8)
                rest = self._read(n + 1, deadline)
                if len(rest) == n + 1:
                    return parse_resp(head + rest)
            time.sleep(0.01)                       # at least 2 ms of silence
            termios.tcflush(self.fd, termios.TCIFLUSH)
        raise TimeoutError("no response")

    def ident(self):
        return self.transact(frame(1))

    def upload(self, W, max_restarts=3):
        data = pack_w(W)
        for _ in range(max_restarts + 1):
            o = 0
            while True:
                st, _c, p = self.transact(frame(2, bytes([o & 0xFF, o >> 8]) + data[o:o + 64]))
                nxt = p[0] | (p[1] << 8)
                if st == 0 and o == 960:
                    return True
                if st == 0:
                    o = nxt
                elif st == 3 and nxt < 1024:
                    o = nxt                         # a lost acknowledgement
                else:
                    break                           # restart from offset 0
        return False

    def run(self, x):
        st, _c, p = self.transact(frame(3, bytes(v & 0xFF for v in x)))
        if st != 0:
            raise RuntimeError(f"RUN: {STATUS.get(st, st)}")
        return y_of(p)


# --- self test (no hardware) -------------------------------------------------

def read_vectors(path):
    cases, cur = [], {}
    with open(path) as f:
        for line in f:
            tag, _, rest = line.strip().partition(" ")
            if tag == "case":
                cur = {"name": rest}
                cases.append(cur)
            elif tag == "w":
                cur["w"] = bytes.fromhex(rest)
            elif tag in ("x", "y"):
                cur[tag] = [int(v) for v in rest.split()]
    return cases


def unpack_w(data):
    return [[(data[16 * i + c // 4] >> (2 * (c % 4))) & 3 for c in range(64)] for i in range(64)]


def selftest(path):
    ok = True
    cases = read_vectors(path)
    for c in cases:
        W = unpack_w(c["w"])
        good = pack_w(W) == c["w"] and ref_matvec(W, c["x"]) == c["y"]
        print(f"  {'ok  ' if good else 'FAIL'} {c['name']}")
        ok &= good
    # frame encoding and response parsing
    assert frame(1) == bytes([0xA5, 1, 0, 0, 1])
    assert parse_resp(bytes([0x5A, 0, 1, 6, 0, 0xB1, 0x7A, 1, 64, 64, 64,
                             (1 + 6 + 0xB1 + 0x7A + 1 + 64 * 3) & 0xFF]))[2] == bytes([0xB1, 0x7A, 1, 64, 64, 64])
    print(f"  {len(cases)} vector cases; frame checks ok")
    return ok and len(cases) > 0


def lcg(seed, n):
    out, s = [], seed
    for _ in range(n):
        s = (s * 1103515245 + 12345) % 2147483648
        out.append(s // 65536)
    return out


def main(argv):
    import argparse
    ap = argparse.ArgumentParser()
    ap.add_argument("--port")
    sub = ap.add_subparsers(dest="cmd", required=True)
    st = sub.add_parser("selftest")
    st.add_argument("vectors")
    sub.add_parser("id")
    dm = sub.add_parser("demo")
    dm.add_argument("--seed", type=int, default=1)
    dm.add_argument("--runs", type=int, default=5)
    a = ap.parse_args(argv)
    if a.cmd == "selftest":
        return 0 if selftest(a.vectors) else 1
    dev = Device(open_port(a.port))
    if a.cmd == "id":
        print(dev.ident())
        return 0
    codes = lcg(a.seed, 4096)
    W = [[codes[64 * i + j] % 4 if codes[64 * i + j] % 4 != 3 else 1 for j in range(64)] for i in range(64)]
    t0 = time.monotonic()
    if not dev.upload(W):
        print("upload failed")
        return 1
    print(f"upload: {time.monotonic() - t0:.3f} s")
    bad = 0
    for k in range(a.runs):
        x = [(v % 256) - 128 for v in lcg(a.seed + 100 + k, 64)]
        t0 = time.monotonic()
        y, cycles = dev.run(x)
        dt = time.monotonic() - t0
        good = y == ref_matvec(W, x)
        bad += not good
        print(f"run {k}: {'match' if good else 'MISMATCH'}, {dt * 1000:.1f} ms, {cycles} device cycles")
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
