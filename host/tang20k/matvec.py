#!/usr/bin/env python3
"""Host tool for the Tang Nano 20K ternary matrix-vector unit.

Contract: notes/tang20k/bitlinear-plan.md (frozen at 71c8e3f6).  Pure Python, no
libraries beyond the standard library.

    python3 -I host/tang20k/matvec.py selftest VECTORS     # no hardware
    python3 -I host/tang20k/matvec.py --port /dev/ttyUSB1 id
    python3 -I host/tang20k/matvec.py --port /dev/ttyUSB1 demo --seed 1 --runs 5

`ref_matvec` is an independent integer reference (code 3 decodes to 0, x are
signed bytes).  `selftest` compares it with the vectors printed by the Lean
reference (`lake exe tang20k-matvec-vectors`), checks frame encoding, input
checks, and the host's response checks and retry rules against `FakeLink`.
`FakeLink` is a Python model of the device side of the contract written for
these host tests; it is not evidence about the hardware (the device is tested
in Tests/Tang20K/MatVecProtoTest.lean).

The host checks everything before sending: W is 64 rows of 64 codes in 0..2
(code 3 is reserved and refused, although the device decodes it as 0), x is 64
integers in -128..127.  Nothing is silently masked.

On the Tang Nano 20K the FPGA UART is the interface-01 port (usually
/dev/ttyUSB1; ttyUSB0 is JTAG), and the BL616 bridge forwards host-to-FPGA
bytes only after DTR/RTS are pulsed (done in `open_port`).
"""
import os
import sys
import time

ROWS = COLS = 64
CHUNK = 64
NO_LOAD = 0xFFFF
STATUS = {0: "ok", 1: "bad checksum", 2: "bad length", 3: "bad offset",
          4: "unknown cmd", 5: "no weights", 6: "no result"}
CMD_ID, CMD_LOAD, CMD_RUN, CMD_READ = 1, 2, 3, 4
OK_LEN = {CMD_ID: 6, CMD_LOAD: 2, CMD_RUN: 132, CMD_READ: 132}


class ProtocolError(Exception):
    """A response that the contract does not allow (wrong cmd, length, offset)."""


# --- reference ---------------------------------------------------------------

def decode(code):
    return {0: -1, 1: 0, 2: 1, 3: 0}[code]


def ref_matvec(W, x):
    """W: 64 rows of 64 codes (0..3); x: 64 ints in [-128, 127]."""
    assert len(W) == ROWS and all(len(r) == COLS for r in W)
    assert all(c in (0, 1, 2, 3) for r in W for c in r)
    assert len(x) == COLS and all(-128 <= v <= 127 for v in x)
    return [sum(decode(c) * v for c, v in zip(row, x)) for row in W]


def check_w(W):
    if not isinstance(W, (list, tuple)) or len(W) != ROWS:
        raise ValueError(f"W must have {ROWS} rows")
    for i, row in enumerate(W):
        if not isinstance(row, (list, tuple)) or len(row) != COLS:
            raise ValueError(f"W row {i} must have {COLS} codes")
        for j, c in enumerate(row):
            if not isinstance(c, int) or isinstance(c, bool) or c not in (0, 1, 2):
                raise ValueError(f"W[{i}][{j}] = {c!r}: codes are 0 (-1), 1 (0), 2 (+1)")


def check_x(x):
    if not isinstance(x, (list, tuple)) or len(x) != COLS:
        raise ValueError(f"x must have {COLS} entries")
    for j, v in enumerate(x):
        if not isinstance(v, int) or isinstance(v, bool) or not -128 <= v <= 127:
            raise ValueError(f"x[{j}] = {v!r}: must be a signed 8-bit integer")


def pack_w(W):
    """1024 weight bytes: byte 16 i + q holds columns 4q..4q+3 of row i, column 4q+r in bits 2r+1..2r."""
    out = bytearray()
    for row in W:
        for q in range(16):
            b = 0
            for r in range(4):
                b |= row[4 * q + r] << (2 * r)
            out.append(b)
    return bytes(out)


def unpack_w(data):
    return [[(data[16 * i + c // 4] >> (2 * (c % 4))) & 3 for c in range(64)] for i in range(64)]


# --- frames ------------------------------------------------------------------

def frame(cmd, payload=b"", sum_adj=0):
    body = bytes([cmd, len(payload) & 0xFF, len(payload) >> 8]) + bytes(payload)
    return b"\xA5" + body + bytes([(sum(body) + sum_adj) & 0xFF])


def expected_len(cmd, st):
    if st == 0:
        return OK_LEN[cmd]
    return 2 if cmd == CMD_LOAD else 0


def parse_resp(bs, cmd=None):
    """-> (status, cmd, payload) or raise ProtocolError.  With `cmd`, also check the
    echoed cmd and the payload length the contract fixes for that cmd and status."""
    if len(bs) < 6 or bs[0] != 0x5A:
        raise ProtocolError(f"bad response header: {bs[:6].hex()}")
    st, rc, lo, hi = bs[1], bs[2], bs[3], bs[4]
    n = lo | (hi << 8)
    if len(bs) != n + 6:
        raise ProtocolError(f"response length {len(bs)} != {n + 6}")
    payload = bs[5:5 + n]
    if (st + rc + lo + hi + sum(payload)) & 0xFF != bs[5 + n]:
        raise ProtocolError("bad response checksum")
    if st not in STATUS:
        raise ProtocolError(f"unknown status {st}")
    if cmd is not None:
        if rc != cmd:
            raise ProtocolError(f"response cmd {rc} != request cmd {cmd}")
        if n != expected_len(cmd, st):
            raise ProtocolError(f"cmd {cmd} status {st}: payload {n} B, expected {expected_len(cmd, st)} B")
    return st, rc, payload


def y_of(payload):
    ys = []
    for i in range(64):
        v = payload[2 * i] | (payload[2 * i + 1] << 8)
        ys.append(v - 65536 if v >= 32768 else v)
    cycles = int.from_bytes(payload[128:132], "little")
    return ys, cycles


# --- transports --------------------------------------------------------------

class SerialLink:
    """A termios serial port.  write may be partial; read returns what arrived by `deadline`."""

    def __init__(self, path, baud=115200):
        self.fd = open_port(path, baud)

    def write(self, bs):
        return os.write(self.fd, bs)

    def drain(self):
        import termios
        termios.tcdrain(self.fd)

    def read(self, n, deadline):
        buf = b""
        while len(buf) < n and time.monotonic() < deadline:
            buf += os.read(self.fd, n - len(buf))
        return buf

    def quiet(self):
        """Wait at least 2 ms of silence on our side and drop anything received."""
        import termios
        time.sleep(0.01)
        termios.tcflush(self.fd, termios.TCIFLUSH)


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
    """One request, one response.  `max_frames` bounds the frames one upload may send."""

    def __init__(self, link, timeout=1.0, resends=1, max_restarts=3):
        self.link = link
        self.timeout = timeout
        self.resends = resends
        self.max_restarts = max_restarts
        self.frames_sent = 0

    def _write_all(self, bs):
        sent = 0
        while sent < len(bs):
            k = self.link.write(bs[sent:])
            if k <= 0:
                raise OSError("serial write made no progress")
            sent += k
        self.link.drain()
        self.frames_sent += 1

    def transact(self, cmd, payload=b"", frame_limit=None):
        """Send one frame and check its response.  On a timeout wait for silence and
        resend (at most `resends` times); a response the contract does not allow
        raises ProtocolError and is not retried.  No frame is sent once
        `frames_sent` has reached `frame_limit` (ProtocolError)."""
        fr = frame(cmd, payload)
        for _ in range(self.resends + 1):
            if frame_limit is not None and self.frames_sent >= frame_limit:
                raise ProtocolError(f"frame budget used up ({frame_limit} frames sent)")
            self._write_all(fr)
            deadline = time.monotonic() + self.timeout
            head = self.link.read(5, deadline)
            if len(head) == 5:
                if head[0] != 0x5A:
                    raise ProtocolError(f"bad response header: {head.hex()}")
                n = head[3] | (head[4] << 8)
                if n > 132:
                    raise ProtocolError(f"response payload {n} B is longer than any allowed")
                rest = self.link.read(n + 1, deadline)
                if len(rest) == n + 1:
                    return parse_resp(head + rest, cmd)
            self.link.quiet()
        raise TimeoutError("no response")

    def ident(self):
        st, _c, p = self.transact(CMD_ID)
        if st != 0 or p != bytes([0xB1, 0x7A, p[2], 64, 64, 64]):
            raise ProtocolError(f"unexpected ID response: status {st}, {p.hex()}")
        return {"version": p[2], "rows": 64, "cols": 64, "chunk": 64}

    def upload(self, W):
        """Upload rule of the contract §4.3.  Returns True when the device acknowledged
        chunk 960 of one in-order load; False after `max_restarts` restarts; at most
        16 * (max_restarts + 1) * 2 frames are sent in all, resends included."""
        check_w(W)
        data = pack_w(W)
        budget = 16 * (self.max_restarts + 1) * 2
        limit = self.frames_sent + budget
        for _ in range(self.max_restarts + 1):
            o = 0
            while True:
                st, _c, p = self.transact(CMD_LOAD, bytes([o & 0xFF, o >> 8]) + data[o:o + CHUNK], limit)
                nxt = p[0] | (p[1] << 8)
                if nxt != NO_LOAD and (nxt % CHUNK or nxt >= 1024):
                    raise ProtocolError(f"next offset {nxt:#x} is not a chunk offset")
                if st == 0:
                    want = NO_LOAD if o == 960 else o + CHUNK
                    if nxt != want:
                        raise ProtocolError(f"ok for chunk {o}: next offset {nxt:#x}, expected {want:#x}")
                    if o == 960:
                        return True
                    o = nxt
                elif st == 3 and nxt != NO_LOAD:
                    o = nxt                         # a lost acknowledgement
                else:
                    break                           # restart from offset 0
        return False

    def run(self, x):
        check_x(x)
        st, _c, p = self.transact(CMD_RUN, bytes(v & 0xFF for v in x))
        if st != 0:
            raise RuntimeError(f"RUN: {STATUS[st]}")
        return y_of(p)

    def read_y(self):
        st, _c, p = self.transact(CMD_READ)
        if st != 0:
            raise RuntimeError(f"READ_Y: {STATUS[st]}")
        return y_of(p)


# --- fake transport for the host tests (not the device) ----------------------

class FakeLink:
    """Device side of the contract in Python, with faults: `drop` = indices of
    responses (counted from 0) that are computed but never delivered; `max_write` =
    bytes accepted per write call; `mangle(i, resp)` may rewrite response i."""

    def __init__(self, drop=(), max_write=None, mangle=None, dead=False, always_restart=False):
        self.drop, self.max_write, self.mangle = set(drop), max_write, mangle
        self.dead, self.always_restart = dead, always_restart
        self.inbuf, self.outbuf, self.nresp = b"", b"", 0
        self.w, self.load_next, self.w_valid = bytearray(1024), None, False
        self.y, self.r_valid = None, False
        self.writes = 0

    def write(self, bs):
        k = len(bs) if self.max_write is None else min(len(bs), self.max_write)
        self.writes += 1
        self.inbuf += bs[:k]
        while len(self.inbuf) >= 5:
            n = self.inbuf[2] | (self.inbuf[3] << 8)
            if len(self.inbuf) < n + 5:
                break
            fr, self.inbuf = self.inbuf[:n + 5], self.inbuf[n + 5:]
            resp = self._handle(fr[1], fr[4:4 + n])
            i, self.nresp = self.nresp, self.nresp + 1
            if self.mangle:
                resp = self.mangle(i, resp)
            if not self.dead and i not in self.drop:
                self.outbuf += resp
        return k

    def _handle(self, cmd, p):
        def resp(st, payload=b""):
            body = bytes([st, cmd, len(payload) & 0xFF, len(payload) >> 8]) + payload
            return b"\x5A" + body + bytes([sum(body) & 0xFF])
        nxt = lambda: (NO_LOAD if self.load_next is None else self.load_next).to_bytes(2, "little")
        if cmd == CMD_ID:
            return resp(0, bytes([0xB1, 0x7A, 1, 64, 64, 64]))
        if cmd == CMD_LOAD:
            o = p[0] | (p[1] << 8)
            if self.always_restart or not (o == 0 or o == self.load_next):
                return resp(3, nxt())
            if o == 0:
                self.w_valid, self.r_valid = False, False
            self.w[o:o + 64] = p[2:66]
            self.load_next = None if o == 960 else o + 64
            self.w_valid = o == 960
            return resp(0, nxt())
        if cmd == CMD_RUN:
            if not self.w_valid:
                return resp(5)
            x = [v - 256 if v >= 128 else v for v in p]
            self.y, self.r_valid = ref_matvec(unpack_w(self.w), x), True
        if cmd == CMD_READ and not self.r_valid:
            return resp(6)
        return resp(0, b"".join((v & 0xFFFF).to_bytes(2, "little") for v in self.y)
                    + (4097).to_bytes(4, "little"))

    def drain(self):
        pass

    def read(self, n, deadline):
        out, self.outbuf = self.outbuf[:n], self.outbuf[n:]
        return out

    def quiet(self):
        self.outbuf = b""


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


def lcg(seed, n):
    out, s = [], seed
    for _ in range(n):
        s = (s * 1103515245 + 12345) % 2147483648
        out.append(s // 65536)
    return out


def demo_w(seed):
    codes = lcg(seed, 4096)
    return [[codes[64 * i + j] % 3 for j in range(64)] for i in range(64)]


def demo_x(seed):
    return [(v % 256) - 128 for v in lcg(seed, 64)]


def host_checks():
    """Host rules against FakeLink.  Returns a list of (name, ok)."""
    res = []

    def case(name, f):
        try:
            ok = f()
        except Exception as e:  # a check that raises is a failure
            ok = False
            name += f" (raised {type(e).__name__}: {e})"
        res.append((name, bool(ok)))

    def refuses(exc, f):
        try:
            f()
        except exc:
            return True
        return False

    W, x = demo_w(1), demo_x(101)
    y = ref_matvec(W, x)

    def no_send(bad_w=None, bad_x=None):
        link = FakeLink()
        dev = Device(link, timeout=0)
        if bad_w is not None:
            r = refuses(ValueError, lambda: dev.upload(bad_w))
        else:
            r = refuses(ValueError, lambda: dev.run(bad_x))
        return r and link.writes == 0

    W3 = [row[:] for row in W]
    W3[5][7] = 3
    Wneg = [row[:] for row in W]
    Wneg[0][0] = -1
    case("refuse code 3 before sending", lambda: no_send(bad_w=W3))
    case("refuse code -1 before sending", lambda: no_send(bad_w=Wneg))
    case("refuse 63 rows", lambda: no_send(bad_w=W[:63]))
    case("refuse a 65-column row", lambda: no_send(bad_w=[W[0] + [1]] + W[1:]))
    case("refuse x = 128", lambda: no_send(bad_x=x[:63] + [128]))
    case("refuse x = -129", lambda: no_send(bad_x=[-129] + x[1:]))
    case("refuse 63 inputs", lambda: no_send(bad_x=x[:63]))
    case("refuse a bool input", lambda: no_send(bad_x=[True] + x[1:]))

    def normal(max_write):
        link = FakeLink(max_write=max_write)
        dev = Device(link, timeout=0)
        ok = dev.upload(W) and dev.frames_sent == 16
        y1, c1 = dev.run(x)
        y2, c2 = dev.read_y()
        x2 = demo_x(102)
        y3, _ = dev.run(x2)
        return ok and y1 == y and y2 == y and c1 == c2 == 4097 and y3 == ref_matvec(W, x2)
    case("upload + RUN + READ_Y + second RUN", lambda: normal(None))
    case("partial writes of 7 bytes are completed", lambda: normal(7))
    case("ID response checked", lambda: Device(FakeLink(), timeout=0).ident()["rows"] == 64)

    def lost_ack(drop, frames):
        link = FakeLink(drop=drop)
        dev = Device(link, timeout=0)
        return dev.upload(W) and dev.frames_sent == frames and link.w == pack_w(W) and dev.run(x)[0] == y
    # chunk 5's ack lost: resend 320 -> bad offset + 384 -> continue: 16 + 1 frames
    case("lost acknowledgement of chunk 320", lambda: lost_ack({5}, 17))
    # chunk 960's ack lost: resend 960 -> bad offset + FFFF -> reload from 0: 16 + 1 + 16 frames
    case("lost acknowledgement of chunk 960 -> full reload", lambda: lost_ack({15}, 33))

    def dead():
        link = FakeLink(dead=True)
        dev = Device(link, timeout=0)
        return refuses(TimeoutError, lambda: dev.upload(W)) and dev.frames_sent == 2
    case("silent device: one resend, then TimeoutError", dead)

    def restarts():
        dev = Device(FakeLink(always_restart=True), timeout=0, max_restarts=3)
        return dev.upload(W) is False and dev.frames_sent == 4
    case("bad offset + FFFF every time: False after 3 restarts (4 frames)", restarts)

    def ping_pong():
        # a device that keeps answering bad offset with the same offset: the frame budget ends it
        def m(i, r):
            body = bytes([3, CMD_LOAD, 2, 0, 64, 0])
            return b"\x5A" + body + bytes([sum(body) & 0xFF])
        dev = Device(FakeLink(mangle=m), timeout=0, max_restarts=1)
        return refuses(ProtocolError, lambda: dev.upload(W)) and dev.frames_sent == 64
    case("no progress: frame budget ends the upload", ping_pong)

    def budget_with_resend():
        # max_restarts 0 -> budget 32; responses 0 and 31 lost, so the 32nd frame's
        # response is missing and a resend would be frame 33: it must not be sent
        def m(i, r):
            body = bytes([3, CMD_LOAD, 2, 0, 64, 0])
            return b"\x5A" + body + bytes([sum(body) & 0xFF])
        dev = Device(FakeLink(mangle=m, drop={0, 31}), timeout=0, max_restarts=0)
        return refuses(ProtocolError, lambda: dev.upload(W)) and dev.frames_sent == 32
    case("frame budget also bounds resends", budget_with_resend)

    def mangled(m, act):
        # refused on the first frame, not later by the frame budget
        dev = Device(FakeLink(mangle=m), timeout=0)
        return refuses(ProtocolError, lambda: act(dev)) and dev.frames_sent == 1

    def resp(st, cmd, payload):
        body = bytes([st, cmd, len(payload) & 0xFF, len(payload) >> 8]) + payload
        return b"\x5A" + body + bytes([sum(body) & 0xFF])
    case("wrong response cmd", lambda: mangled(lambda i, r: resp(0, CMD_RUN, r[5:-1]), lambda d: d.ident()))
    case("wrong payload length for ok", lambda: mangled(lambda i, r: resp(0, CMD_ID, r[5:-2]), lambda d: d.ident()))
    case("error status with a payload", lambda: mangled(lambda i, r: resp(5, CMD_RUN, b"\0"), lambda d: d.run(x)))
    case("ok with a wrong next offset", lambda: mangled(
        lambda i, r: resp(0, CMD_LOAD, (128).to_bytes(2, "little")), lambda d: d.upload(W)))
    case("next offset not a chunk offset", lambda: mangled(
        lambda i, r: resp(3, CMD_LOAD, (65).to_bytes(2, "little")), lambda d: d.upload(W)))
    case("bad response checksum", lambda: mangled(lambda i, r: r[:-1] + bytes([(r[-1] + 1) & 0xFF]),
                                                  lambda d: d.ident()))
    case("RUN before upload: no weights", lambda: refuses(RuntimeError, lambda: Device(FakeLink(), timeout=0).run(x)))
    return res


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
                             (1 + 6 + 0xB1 + 0x7A + 1 + 64 * 3) & 0xFF]), CMD_ID)[2] == bytes([0xB1, 0x7A, 1, 64, 64, 64])
    print(f"  {len(cases)} vector cases; frame checks ok")
    checks = host_checks()
    for name, good in checks:
        print(f"  {'ok  ' if good else 'FAIL'} host: {name}")
        ok &= good
    print(f"  {sum(g for _, g in checks)}/{len(checks)} host checks")
    return ok and len(cases) > 0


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
    dev = Device(SerialLink(a.port))
    if a.cmd == "id":
        print(dev.ident())
        return 0
    W = demo_w(a.seed)
    t0 = time.monotonic()
    if not dev.upload(W):
        print("upload failed")
        return 1
    print(f"upload: {time.monotonic() - t0:.3f} s, {dev.frames_sent} frames")
    bad = 0
    for k in range(a.runs):
        x = demo_x(a.seed + 100 + k)
        t0 = time.monotonic()
        y, cycles = dev.run(x)
        dt = time.monotonic() - t0
        good = y == ref_matvec(W, x)
        bad += not good
        print(f"run {k}: {'match' if good else 'MISMATCH'}, {dt * 1000:.1f} ms, {cycles} device cycles")
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
