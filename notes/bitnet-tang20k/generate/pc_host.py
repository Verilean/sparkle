"""PC side of the BitNet generation path: tokenize a prompt, send token ids, receive generated ids, print text.  The PC does NO model
arithmetic: tokenizer (pinned `tokenizer.json`, BPE 4096) in, token ids over the link, token ids back, detokenizer out.

usage (python3 -I; the tokenizer needs the `tokenizers` package, e.g. the pinned environment's python):
  pc_host.py --tok tokenizer.json --prompt "Once upon a time" --max-new 8 --driver CMD [ARG ...]    talk to a simulation driver process
  pc_host.py --ids 5 17 33 --max-new 6 --driver CMD [ARG ...]                                        raw ids (no tokenizer needed)
  pc_host.py --ids 5 17 33 --max-new 6 --port /dev/cu.usbserial-XXXX [--baud 115200] [--timeout S]  talk to the board over its UART
  pc_host.py --load IMAGE --port DEVICE                                                              load a model image into the board's SDRAM and verify it
  pc_host.py --encode-only ... / --selftest                                                          frame encode / self test (no driver)
Transports: --driver (a simulation driver process: request frame on its stdin, response frame from its stdout) or --port (the board's
serial line, raw 8N1 via termios, standard library only).  The bytes are the same on both.

Frame layer = the SLIP framing of IP/Net/SLIP.lean (END 0xC0 delimits frames, ESC 0xDB escapes END -> DB DC and ESC -> DB DD) around
    type(1) | seq(1) | n(2, LE) | payload(n) | crc32(4, LE; IEEE 802.3 as IP/Net/CRC32.lean, over type..payload)
  type 0x01 PROMPT    payload: max_new(2, LE) then token ids, 2 bytes each, LE
  type 0x02 GENERATED payload: token ids, 2 bytes each, LE (only the newly generated ids; greedy decoding on the FPGA side)
  type 0x7F ERROR     payload: ASCII text
Model loader (SDRAM addresses are 32-bit WORD indices, little-endian words, 2^21 words in the SDRAM; frames are served one at a time, the response
of one frame is awaited before the next is sent; the FPGA writes a LOAD only after its frame CRC has been checked):
  type 0x10 LOAD      payload: addr(4) then exactly 8 words (addr a multiple of 8)               -> 0x11 LOADED   addr(4) n(4)  (n = 8)
  type 0x12 CHECK     payload: addr(4) n(4)  (n a multiple of 8, >= 8)                                  -> 0x13 CHECKSUM addr(4) n(4) crc(4)
                      crc = IEEE CRC-32 (zlib.crc32) over the 4n bytes of the range, computed by the FPGA from what it reads back from the SDRAM (bursts of 8 words)
  type 0x14 READBACK  payload: addr(4) n(4)  (n = 8 exactly)                                            -> 0x15 DATA     addr(4) then 8 words
  error responses (0x7F) for a size / alignment / range violation.  `--load IMAGE`: IMAGE is a binary file of little-endian 32-bit words (or a .txt / .hex
  file with one hex word per line); it is padded with zero words to a multiple of 8 words; the host sends it in LOAD frames of 8 words (the link's frame buffer is 8 words), asks for the
  FPGA's CRC-32 of the whole range and compares length and checksum with its own, then reads back the first and the last block and compares them.
The receiver rejects a frame with a bad length, a bad CRC or a malformed escape; the PC never resends silently.
"""
import sys, os, time, zlib, struct, subprocess, argparse

END, ESC, ESC_END, ESC_ESC = 0xC0, 0xDB, 0xDC, 0xDD
T_PROMPT, T_GEN, T_ERR = 0x01, 0x02, 0x7F
T_LOAD, T_LOADED, T_CHECK, T_CHECKSUM, T_READBACK, T_DATA = 0x10, 0x11, 0x12, 0x13, 0x14, 0x15
SDRAM_WORDS = 1 << 21

def slip_encode(b):
    out = bytearray([END])
    for x in b:
        if x == END: out += bytes([ESC, ESC_END])
        elif x == ESC: out += bytes([ESC, ESC_ESC])
        else: out.append(x)
    out.append(END)
    return bytes(out)

def slip_decode(buf):
    """Return (list of raw frames, rest).  Raises ValueError on a malformed escape."""
    frames, cur, esc = [], bytearray(), False
    for x in buf:
        if esc:
            if x == ESC_END: cur.append(END)
            elif x == ESC_ESC: cur.append(ESC)
            else: raise ValueError('malformed SLIP escape')
            esc = False
        elif x == ESC: esc = True
        elif x == END:
            if cur: frames.append(bytes(cur))
            cur = bytearray()
        else: cur.append(x)
    if esc: raise ValueError('dangling SLIP escape at end of input')
    return frames, bytes(cur)

def make_frame(ftype, seq, payload):
    body = struct.pack('<BBH', ftype, seq & 255, len(payload)) + payload
    return slip_encode(body + struct.pack('<I', zlib.crc32(body) & 0xFFFFFFFF))

def parse_frame(raw):
    if len(raw) < 8: raise ValueError('short frame')
    ftype, seq, n = struct.unpack('<BBH', raw[:4])
    if len(raw) != 4 + n + 4: raise ValueError('bad length')
    if struct.unpack('<I', raw[-4:])[0] != zlib.crc32(raw[:-4]) & 0xFFFFFFFF: raise ValueError('bad CRC')
    return ftype, seq, raw[4:4 + n]

def prompt_frame(ids, max_new, seq=0):
    assert 0 < len(ids) and all(0 <= i < 65536 for i in ids) and 0 < max_new < 65536
    return make_frame(T_PROMPT, seq, struct.pack('<H', max_new) + b''.join(struct.pack('<H', i) for i in ids))

def ids_of(payload):
    if len(payload) % 2: raise ValueError('odd id payload')
    return list(struct.unpack('<%dH' % (len(payload) // 2), payload))

def load_payload(addr, words):
    return struct.pack('<I', addr) + b''.join(struct.pack('<I', w) for w in words)

def words_crc(words):
    return zlib.crc32(b''.join(struct.pack('<I', w) for w in words)) & 0xFFFFFFFF

def read_image(path):
    """Image words (list of ints), padded with zero words to a multiple of 8."""
    if path.endswith(('.txt', '.hex')):
        w = [int(x, 16) for x in open(path).read().split()]
    else:
        b = open(path, 'rb').read()
        if len(b) % 4: raise ValueError('binary image length %d is not a multiple of 4' % len(b))
        w = list(struct.unpack('<%dI' % (len(b) // 4), b))
    if not w: raise ValueError('empty image')
    w += [0] * (-len(w) % 8)
    if len(w) > SDRAM_WORDS: raise ValueError('image of %d words does not fit the SDRAM (%d words)' % (len(w), SDRAM_WORDS))
    return w

def loader_exchange(xfer, ftype, seq, payload, want):
    """One loader request through `xfer(request_bytes) -> response_bytes`; returns the payload of the expected response type."""
    frames, rest = slip_decode(xfer(make_frame(ftype, seq, payload)))
    if rest or len(frames) != 1: raise ValueError('expected exactly one complete response frame, got %d (+%d stray bytes)' % (len(frames), len(rest)))
    t, rseq, pl = parse_frame(frames[0])
    if rseq != seq & 255: raise ValueError('sequence mismatch')
    if t == T_ERR: raise RuntimeError('board error: ' + pl.decode('ascii', 'replace'))
    if t != want: raise ValueError('unexpected frame type 0x%02x (wanted 0x%02x)' % (t, want))
    return pl

def load_image(xfer, words, block=8, log=lambda *a: None):
    """Send `words` to SDRAM address 0, then verify length and checksum (FPGA side) and read back the first and last block.  Raises on any mismatch."""
    n, seq = len(words), 0
    for a in range(0, n, block):
        k = min(block, n - a)
        pl = loader_exchange(xfer, T_LOAD, seq, load_payload(a, words[a:a + k]), T_LOADED); seq += 1
        if struct.unpack('<II', pl) != (a, k): raise ValueError('LOADED acknowledges %s, sent (%d, %d)' % (struct.unpack('<II', pl), a, k))
        if (a // block) % 64 == 0: log('loaded %d / %d words' % (a + k, n))
    pl = loader_exchange(xfer, T_CHECK, seq, struct.pack('<II', 0, n), T_CHECKSUM); seq += 1
    ra, rn, crc = struct.unpack('<III', pl)
    mine = words_crc(words)
    if rn != n: raise ValueError('length mismatch: the board checked %d words, the image has %d' % (rn, n))
    if crc != mine: raise ValueError('checksum mismatch: board 0x%08x, image 0x%08x' % (crc, mine))
    for a in (0, max(0, n - 8) // 8 * 8):
        k = min(8, n - a)
        pl = loader_exchange(xfer, T_READBACK, seq, struct.pack('<II', a, k), T_DATA); seq += 1
        got = list(struct.unpack('<%dI' % ((len(pl) - 4) // 4), pl[4:]))
        if struct.unpack('<I', pl[:4])[0] != a or got != words[a:a + k]: raise ValueError('readback mismatch at word %d' % a)
    return mine

BAUDS = {9600: 'B9600', 19200: 'B19200', 38400: 'B38400', 57600: 'B57600', 115200: 'B115200', 230400: 'B230400'}

def serial_open(port, baud):
    import termios
    fd = os.open(port, os.O_RDWR | os.O_NOCTTY)
    a = termios.tcgetattr(fd)
    a[0] = 0; a[1] = 0                                           # iflag, oflag: raw
    a[2] = termios.CS8 | termios.CREAD | termios.CLOCAL         # cflag: 8N1, no flow control
    a[3] = 0                                                     # lflag: no echo, non-canonical
    sp = getattr(termios, BAUDS[baud]); a[4] = a[5] = sp
    a[6][termios.VMIN] = 0; a[6][termios.VTIME] = 1              # reads return after 0.1 s without data
    termios.tcsetattr(fd, termios.TCSANOW, a); termios.tcflush(fd, termios.TCIOFLUSH)
    return fd

def serial_transfer(port, baud, req, timeout):
    """Send one request frame, return the bytes up to and including the first complete response frame (END ... END with content)."""
    fd = serial_open(port, baud)
    try:
        os.write(fd, req)
        buf, t0 = bytearray(), time.monotonic()
        while time.monotonic() - t0 < timeout:
            chunk = os.read(fd, 4096)
            if chunk:
                buf += chunk
                body = buf.strip(bytes([END]))
                if body and buf.count(END) >= 2 and buf.rstrip(bytes([END])) != buf: return bytes(buf)
        raise TimeoutError('no complete response frame within %.1f s (%d bytes received)' % (timeout, len(buf)))
    finally: os.close(fd)

def serial_xfer(port, baud, timeout):
    """Return xfer(request) -> response bytes over one open serial line (kept open for the whole load)."""
    fd = serial_open(port, baud)
    def xfer(req):
        os.write(fd, req)
        buf, t0 = bytearray(), time.monotonic()
        while time.monotonic() - t0 < timeout:
            chunk = os.read(fd, 4096)
            if chunk:
                buf += chunk
                if buf.count(END) >= 2 and len(buf.strip(bytes([END]))) > 0 and buf[-1] == END: return bytes(buf)
        raise TimeoutError('no complete response frame within %.1f s (%d bytes received)' % (timeout, len(buf)))
    return xfer, fd

def exchange(cmd, ids, max_new, seq=0, port=None, baud=115200, timeout=60.0):
    req = prompt_frame(ids, max_new, seq)
    if port:
        out = serial_transfer(port, baud, req, timeout)
    else:
        p = subprocess.run(cmd, input=req, stdout=subprocess.PIPE, stderr=sys.stderr, check=False)
        if p.returncode != 0: raise RuntimeError('driver exit code %d' % p.returncode)
        out = p.stdout
    frames, rest = slip_decode(out)
    if rest or len(frames) != 1: raise ValueError('expected exactly one complete response frame, got %d (+%d stray bytes)' % (len(frames), len(rest)))
    ftype, rseq, pl = parse_frame(frames[0])
    if rseq != seq & 255: raise ValueError('sequence mismatch')
    if ftype == T_ERR: raise RuntimeError('driver error: ' + pl.decode('ascii', 'replace'))
    if ftype != T_GEN: raise ValueError('unexpected frame type %d' % ftype)
    return ids_of(pl)

def selftest():
    import random
    rnd = random.Random(1)
    ids = [5, 17, 33, 0x00C0, 0x00DB, 0xDBC0, 4095]            # ids whose bytes collide with END / ESC
    f = prompt_frame(ids, 6)
    fr, rest = slip_decode(f); assert len(fr) == 1 and not rest
    t, s, pl = parse_frame(fr[0]); assert t == T_PROMPT and struct.unpack('<H', pl[:2])[0] == 6 and ids_of(pl[2:]) == ids
    assert f.count(bytes([END])) == 2 and bytes([END, END]) not in f[1:-1]
    for _ in range(200):                                        # random payload round trip incl. END / ESC bytes
        p = bytes(rnd.choice([END, ESC, ESC_END, ESC_ESC, rnd.randrange(256)]) for _ in range(rnd.randrange(0, 40)))
        t, s, q = parse_frame(slip_decode(make_frame(T_GEN, 9, p))[0][0]); assert (t, s, q) == (T_GEN, 9, p)
    bad = bytearray(f); bad[3] ^= 1                              # a flipped byte is rejected
    try: parse_frame(slip_decode(bytes(bad))[0][0]); raise SystemExit('FAIL: flipped byte accepted')
    except ValueError: pass
    try: slip_decode(bytes([END, ESC, 0x41, END])); raise SystemExit('FAIL: bad escape accepted')
    except ValueError: pass
    try: parse_frame(slip_decode(f[:-3] + bytes([END]))[0][0]); raise SystemExit('FAIL: truncated frame accepted')
    except ValueError: pass
    try: slip_decode(f + bytes([ESC])); raise SystemExit('FAIL: dangling escape after a good frame accepted')
    except ValueError: pass
    try: slip_decode(bytes([ESC])); raise SystemExit('FAIL: lone escape accepted')
    except ValueError: pass
    fr, rest = slip_decode(f + bytes([ESC, ESC_END, END])); assert len(fr) == 2 and rest == b''   # a complete escape pair is still fine
    # ---- loader: a software model of the board's loader (same frame rules as fpga/tangNano20k/bitnet_link.v) and the host flow against it ----
    class Board:
        def __init__(self, corrupt=None, drop=None): self.mem, self.corrupt, self.drop, self.nload = {}, corrupt, drop, 0
        def __call__(self, req):
            frames, _ = slip_decode(req); t, sq, pl = parse_frame(frames[0])
            def err(txt): return make_frame(T_ERR, sq, txt.encode())
            if t == T_LOAD:
                n = (len(pl) - 4) // 4; a = struct.unpack('<I', pl[:4])[0]
                if len(pl) != 36 or a % 8: return err('bad loader frame (size or alignment)')
                if a + n > SDRAM_WORDS: return err('loader range outside the SDRAM')
                self.nload += 1
                if self.drop is not None and self.nload - 1 == self.drop: return make_frame(T_LOADED, sq, struct.pack('<II', a, n))   # acknowledges, writes nothing
                d = bytearray(pl[4:])
                if self.corrupt is not None and self.nload - 1 == self.corrupt: d[1] ^= 0x10
                for i in range(n): self.mem[a + i] = struct.unpack('<I', bytes(d[4 * i:4 * i + 4]))[0]
                return make_frame(T_LOADED, sq, struct.pack('<II', a, n))
            a, n = struct.unpack('<II', pl)
            if t == T_CHECK:
                if n == 0 or n % 8 or a % 8: return err('bad loader frame (size or alignment)')
                if a + n > SDRAM_WORDS: return err('loader range outside the SDRAM')
                return make_frame(T_CHECKSUM, sq, struct.pack('<III', a, n, words_crc([self.mem.get(a + i, 0) for i in range(n)])))
            if t == T_READBACK:
                if n != 8 or a % 8: return err('bad loader frame (size or alignment)')
                if a + n > SDRAM_WORDS: return err('loader range outside the SDRAM')
                return make_frame(T_DATA, sq, struct.pack('<I', a) + b''.join(struct.pack('<I', self.mem.get(a + i, 0)) for i in range(n)))
            return err('bad PROMPT frame')
    img = [rnd.randrange(1 << 32) for _ in range(203)]; img = img + [0] * (-len(img) % 8)
    b = Board(); crc = load_image(b, img); assert crc == words_crc(img) and [b.mem[i] for i in range(len(img))] == img
    for kw, what in (({'corrupt': 3}, 'a corrupted word in a LOAD frame'), ({'drop': 2}, 'a LOAD frame acknowledged but not written')):
        try: load_image(Board(**kw), img); raise SystemExit('FAIL: %s not detected' % what)
        except ValueError as e: assert 'checksum mismatch' in str(e), e
    for bad in (struct.pack('<I', 4) + b'\x00' * 32, struct.pack('<I', 0) + b'\x00' * 28, struct.pack('<I', 0) + b'\x00' * 64):
        try: loader_exchange(Board(), T_LOAD, 1, bad, T_LOADED); raise SystemExit('FAIL: bad LOAD accepted')
        except RuntimeError: pass
    # failure replies: an ERROR frame is a failure whatever the driver's exit status, a non-zero exit is a failure, GENERATED is success
    import os, tempfile
    def run_exchange(frame, code):
        with tempfile.TemporaryDirectory() as d:
            fp = os.path.join(d, 'frame.bin'); open(fp, 'wb').write(frame)
            cmd = [sys.executable, '-I', '-c', 'import sys; sys.stdout.buffer.write(open(sys.argv[1],"rb").read()); sys.exit(int(sys.argv[2]))', fp, str(code)]
            return exchange(cmd, [5, 6], 2)
    assert run_exchange(make_frame(T_GEN, 0, struct.pack('<2H', 7, 8)), 0) == [7, 8]
    for fr, code, what in [(make_frame(T_ERR, 0, b'simulation did not complete cleanly'), 1, 'ERROR frame, exit 1'),
                           (make_frame(T_ERR, 0, b'simulation did not complete cleanly'), 0, 'ERROR frame, exit 0'),
                           (make_frame(T_GEN, 0, struct.pack('<2H', 7, 8)), 1, 'GENERATED frame, exit 1')]:
        try: run_exchange(fr, code); raise SystemExit('FAIL: accepted ' + what)
        except RuntimeError: pass
    print('pc_host selftest: ALL PASS')

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--tok'); ap.add_argument('--prompt'); ap.add_argument('--ids', type=int, nargs='*')
    ap.add_argument('--max-new', type=int, default=8)
    ap.add_argument('--driver', nargs=argparse.REMAINDER); ap.add_argument('--selftest', action='store_true')
    ap.add_argument('--port', help='serial device of the board UART (e.g. /dev/cu.usbserial-XXXX on macOS)')
    ap.add_argument('--baud', type=int, default=115200, choices=sorted(BAUDS)); ap.add_argument('--timeout', type=float, default=60.0)
    ap.add_argument('--load', metavar='IMAGE', help='load a model image into the board SDRAM over --port and verify length and checksum')
    ap.add_argument('--encode-only', action='store_true', help='write the request frame to stdout and exit')
    a = ap.parse_args()
    if a.selftest: return selftest()
    if a.load:
        if not a.port: ap.error('--load needs --port DEVICE')
        words = read_image(a.load)
        xfer, fd = serial_xfer(a.port, a.baud, a.timeout)
        try: crc = load_image(xfer, words, log=lambda m: print(m, file=sys.stderr))
        finally: os.close(fd)
        print('loaded %d words (%d bytes), board CRC-32 0x%08x equals the image CRC-32; first and last block read back equal' % (len(words), 4 * len(words), crc))
        return
    tk = None
    if a.ids is not None: ids = a.ids
    else:
        from tokenizers import Tokenizer
        tk = Tokenizer.from_file(a.tok); ids = tk.encode(a.prompt).ids
    print('prompt ids:', ids, file=sys.stderr)
    if a.encode_only: sys.stdout.buffer.write(prompt_frame(ids, a.max_new)); return
    if not a.port and not a.driver: ap.error('give --driver CMD ... or --port DEVICE')
    gen = exchange(a.driver, ids, a.max_new, port=a.port, baud=a.baud, timeout=a.timeout)
    print('generated ids:', gen, file=sys.stderr)
    if tk is None and a.tok:
        from tokenizers import Tokenizer
        tk = Tokenizer.from_file(a.tok)
    print(tk.decode(ids + gen) if tk else ' '.join(map(str, ids + gen)))

main()
