"""PC side of the BitNet generation path: tokenize a prompt, send token ids, receive generated ids, print text.  The PC does NO model
arithmetic: tokenizer (pinned `tokenizer.json`, BPE 4096) in, token ids over the link, token ids back, detokenizer out.

usage (python3 -I; the tokenizer needs the `tokenizers` package, e.g. the pinned environment's python):
  pc_host.py --tok tokenizer.json --prompt "Once upon a time" --max-new 8 --driver CMD [ARG ...]    talk to a simulation driver process
  pc_host.py --ids 5 17 33 --max-new 6 --driver CMD [ARG ...]                                        raw ids (no tokenizer needed)
  pc_host.py --ids 5 17 33 --max-new 6 --port /dev/cu.usbserial-XXXX [--baud 115200] [--timeout S]  talk to the board over its UART
  pc_host.py --encode-only ... / --selftest                                                          frame encode / self test (no driver)
Transports: --driver (a simulation driver process: request frame on its stdin, response frame from its stdout) or --port (the board's
serial line, raw 8N1 via termios, standard library only).  The bytes are the same on both.

Frame layer = the SLIP framing of IP/Net/SLIP.lean (END 0xC0 delimits frames, ESC 0xDB escapes END -> DB DC and ESC -> DB DD) around
    type(1) | seq(1) | n(2, LE) | payload(n) | crc32(4, LE; IEEE 802.3 as IP/Net/CRC32.lean, over type..payload)
  type 0x01 PROMPT    payload: max_new(2, LE) then token ids, 2 bytes each, LE
  type 0x02 GENERATED payload: token ids, 2 bytes each, LE (only the newly generated ids; greedy decoding on the FPGA side)
  type 0x7F ERROR     payload: ASCII text
The receiver rejects a frame with a bad length, a bad CRC or a malformed escape; the PC never resends silently.
"""
import sys, os, time, zlib, struct, subprocess, argparse

END, ESC, ESC_END, ESC_ESC = 0xC0, 0xDB, 0xDC, 0xDD
T_PROMPT, T_GEN, T_ERR = 0x01, 0x02, 0x7F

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
    print('pc_host selftest: ALL PASS')

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--tok'); ap.add_argument('--prompt'); ap.add_argument('--ids', type=int, nargs='*')
    ap.add_argument('--max-new', type=int, default=8)
    ap.add_argument('--driver', nargs=argparse.REMAINDER); ap.add_argument('--selftest', action='store_true')
    ap.add_argument('--port', help='serial device of the board UART (e.g. /dev/cu.usbserial-XXXX on macOS)')
    ap.add_argument('--baud', type=int, default=115200, choices=sorted(BAUDS)); ap.add_argument('--timeout', type=float, default=60.0)
    ap.add_argument('--encode-only', action='store_true', help='write the request frame to stdout and exit')
    a = ap.parse_args()
    if a.selftest: return selftest()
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
