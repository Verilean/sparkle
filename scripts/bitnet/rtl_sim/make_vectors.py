#!/usr/bin/env python3
"""Vectors for the whole-top RTL test of the BitNet board top (scripts/bitnet/rtl_sim/run_top.sh).

usage: python3 -I make_vectors.py PC_HOST.py OUTDIR IMAGE.txt [MAXPOS]    (MAXPOS: KV positions of the generated top, default 48 = bitnetGenSmallKv)

Requests are built with the frame functions of notes/bitnet-tang20k/generate/pc_host.py (the PC protocol), the expected positive responses
too.  Positive cases use the SYNTHETIC small configuration's prompt [5,17,33] whose greedy continuation [38,58,59,16,59,35] is the fxref
result of the committed synthetic golden data (Tests/BitNet/golden/layer_seq/meta.txt); a shorter max_new gives a prefix of it.  Error cases
have no PC reference (the hardware's own texts, the same strings as the simulation driver); the response sequence number is the request's
sequence byte (0 if fewer than 2 bytes were received).  Nothing here is random: every case is fixed.
IMAGE.txt is the synthetic SDRAM image (one 32-bit word per line, hex): the loader cases (LOAD / CHECK / READBACK frames of the board link, built with
pc_host.py's loader encoders) use it; the expected checksum is zlib.crc32 over its little-endian bytes.
Output: OUTDIR/cNN.req.hex, cNN.exp.hex (one byte per line, hex), OUTDIR/cases.svh (calls for the bench).
"""
import sys, os, struct, zlib, types

src = open(sys.argv[1]).read().replace("\nmain()\n", "\n")        # pc_host.py without its command-line entry
pc = types.ModuleType("pc_host"); exec(compile(src, "pc_host", "exec"), pc.__dict__)
out = sys.argv[2]; os.makedirs(out, exist_ok=True)

GEN = [38, 58, 59, 16, 59, 35]
def raw_frame(ftype, seq, payload, crc=None, n=None):
    body = struct.pack('<BBH', ftype, seq & 255, len(payload) if n is None else n) + payload
    c = zlib.crc32(body) & 0xFFFFFFFF if crc is None else crc
    return body + struct.pack('<I', c)
def slip(b): return pc.slip_encode(b)
def gen_resp(seq, ids): return pc.make_frame(pc.T_GEN, seq, b''.join(struct.pack('<H', i) for i in ids))
def err_resp(seq, txt): return pc.make_frame(pc.T_ERR, seq, txt.encode())
def prompt(ids, mx, seq=0): return pc.prompt_frame(ids, mx, seq)
P = [5, 17, 33]
MAXP = int(sys.argv[4]) if len(sys.argv) > 4 else 48
E0, E1, E2, E3 = "bad frame (length or CRC)", "bad PROMPT frame", "token id outside the vocabulary", "prompt + generation exceed the KV positions"

IMG = [int(x, 16) for x in open(sys.argv[3]).read().split()]
def words(a, n): return IMG[a:a + n]
def ld_frame(addr, n, seq, flip=None):   # LOAD frame of image words [addr, addr+n); flip = byte index to corrupt BEFORE the frame CRC (a valid frame with wrong data)
    d = bytearray(pc.load_payload(addr, words(addr, n)))
    if flip is not None: d[4 + flip] ^= 0x01
    return pc.make_frame(pc.T_LOAD, seq, bytes(d))
def ld_resp(addr, n, seq): return pc.make_frame(pc.T_LOADED, seq, struct.pack('<II', addr, n))
def ck_resp(addr, n, seq): return pc.make_frame(pc.T_CHECKSUM, seq, struct.pack('<III', addr, n, pc.words_crc(words(addr, n))))
def rb_resp(addr, n, seq): return pc.make_frame(pc.T_DATA, seq, struct.pack('<I', addr) + b''.join(struct.pack('<I', w) for w in words(addr, n)))
def lreq(t, a, n, seq): return pc.make_frame(t, seq, struct.pack('<II', a, n))
E4, E5 = "bad loader frame (size or alignment)", "loader range outside the SDRAM"
def ld_frame_at(addr, seq): return pc.make_frame(pc.T_LOAD, seq, pc.load_payload(addr, words(0, 8)))

cases = []   # (label, request bytes, expected response bytes (None: no response), note)
cases.append(("prompt [5,17,33] max_new 6", prompt(P, 6, 0), gen_resp(0, GEN)))
cases.append(("same request again (sequencer state restarts)", prompt(P, 6, 1), gen_resp(1, GEN)))
cases.append(("seq 0xC0: END byte escaped in request and response", prompt(P, 3, 0xC0), gen_resp(0xC0, GEN[:3])))
cases.append(("seq 0xDB: ESC byte escaped", prompt(P, 1, 0xDB), gen_resp(0xDB, GEN[:1])))
b = bytearray(prompt(P, 3, 9)); b[6] ^= 0x01                       # flip a payload bit: CRC error
cases.append(("bad CRC", bytes(b), err_resp(9, E0)))
cases.append(("good request after the error", prompt(P, 2, 2), gen_resp(2, GEN[:2])))
cases.append(("wrong frame type with a good CRC", slip(raw_frame(5, 4, struct.pack('<HHHH', 3, 5, 17, 33))), err_resp(4, E1)))
cases.append(("odd payload length", slip(raw_frame(1, 5, struct.pack('<HHH', 3, 5, 17) + b'\x00')), err_resp(5, E1)))
cases.append(("max_new 0", prompt(P, 1, 6)[:0] + slip(raw_frame(1, 6, struct.pack('<HHHH', 0, 5, 17, 33))), err_resp(6, E1)))
cases.append(("id 64 outside the vocabulary", slip(raw_frame(1, 7, struct.pack('<HHHH', 2, 5, 64, 33))), err_resp(7, E2)))
cases.append((f"3 ids + max_new {MAXP - 1} = {MAXP + 1} positions > {MAXP}", prompt(P, MAXP - 1, 8), err_resp(8, E3)))
cases.append((f"{MAXP + 1} ids (more than the id buffer of {MAXP})", slip(raw_frame(1, 10, struct.pack('<H', 1) + b''.join(struct.pack('<H', i) for i in range(MAXP + 1)))), err_resp(10, E3)))
cases.append(("length field larger than the bytes sent", slip(raw_frame(1, 11, struct.pack('<HHHH', 2, 5, 17, 33), n=40)), err_resp(11, E0)))
cases.append(("malformed escape (DB 41)", bytes([0xC0, 1, 12, 0xDB, 0x41, 4, 0, 0, 0, 0xC0]), err_resp(12, E0)))
cases.append(("END END (empty frame) is skipped, then a good request", bytes([0xC0, 0xC0]) + prompt(P, 2, 13), gen_resp(13, GEN[:2])))
cases.append(("garbage bytes closed by an END: rejected as one frame (seq = its second byte)", bytes([0x11, 0x22, 0x33, 0xC0]), err_resp(0x22, E0)))
cases.append(("good request after the garbage", prompt(P, 6, 15), gen_resp(15, GEN)))
# run-request domain (same rules as Tests/BitNet/GenDriver.lean `Opts.check`): the 16-bit steps arithmetic must not wrap, an empty prompt is rejected
cases.append(("max_new 65535 with 3 ids (16-bit sum would wrap to 1)", slip(raw_frame(1, 40, struct.pack('<HHHH', 65535, 5, 17, 33))), err_resp(40, E3)))
cases.append(("max_new 65534 with 3 ids (16-bit sum would wrap to 0)", slip(raw_frame(1, 41, struct.pack('<HHHH', 65534, 5, 17, 33))), err_resp(41, E3)))
cases.append(("empty prompt (max_new only)", slip(raw_frame(1, 42, struct.pack('<H', 4))), err_resp(42, E1)))
cases.append(("good request after the domain errors", prompt(P, 6, 43), gen_resp(43, GEN)))

# loader cases on the preloaded image (they must not change the generation: the LOAD rewrites the same words)
cases.append(("LOAD rewrites image words 0..7 (same data)", ld_frame(0, 8, 16), ld_resp(0, 8, 16)))
cases.append(("CHECKSUM of words 0..63", lreq(pc.T_CHECK, 0, 64, 17), ck_resp(0, 64, 17)))
cases.append(("READBACK words 32..39", lreq(pc.T_READBACK, 32, 8, 18), rb_resp(32, 8, 18)))
cases.append(("READBACK of the last 8 image words", lreq(pc.T_READBACK, len(IMG) - 8, 8, 19), rb_resp(len(IMG) - 8, 8, 19)))
cases.append(("CHECKSUM with the sequence byte 0xC0 (END escaped in the response)", lreq(pc.T_CHECK, 128, 8, 0xC0), ck_resp(128, 8, 0xC0)))
cases.append(("LOAD of 7 words (not a multiple of 8)", pc.make_frame(pc.T_LOAD, 20, struct.pack('<I', 0) + b''.join(struct.pack('<I', w) for w in words(0, 7))), err_resp(20, E4)))
cases.append(("LOAD at word address 4 (not a multiple of 8)", ld_frame(4, 8, 21), err_resp(21, E4)))
cases.append(("LOAD of 40 words (more than the 8-word buffer)", pc.make_frame(pc.T_LOAD, 22, struct.pack('<I', 0) + b''.join(struct.pack('<I', w) for w in (words(0, 40)))), err_resp(22, E4)))
cases.append(("LOAD beyond the SDRAM (address 2^21)", ld_frame_at(1 << 21, 23), err_resp(23, E5)))
cases.append(("LOAD of 16 words (frames are exactly 8 words)", pc.make_frame(pc.T_LOAD, 45, struct.pack('<I', (1 << 21) - 8) + b''.join(struct.pack('<I', w) for w in words(0, 16))), err_resp(45, E4)))
cases.append(("LOAD at the last 8 words of the SDRAM (2^21 - 8) is accepted and rewrites nothing of the image", ld_frame_at((1 << 21) - 8, 46), ld_resp((1 << 21) - 8, 8, 46)))
cases.append(("CHECKSUM of 0 words", lreq(pc.T_CHECK, 0, 0, 24), err_resp(24, E4)))
cases.append(("CHECKSUM of 12 words", lreq(pc.T_CHECK, 0, 12, 25), err_resp(25, E4)))
cases.append(("CHECKSUM beyond the SDRAM (2^21 - 8, 16 words)", lreq(pc.T_CHECK, (1 << 21) - 8, 16, 26), err_resp(26, E5)))
cases.append(("CHECKSUM with a word count that wraps 32 bit (0xFFFFFFF8)", lreq(pc.T_CHECK, 8, 0xFFFFFFF8, 27), err_resp(27, E5)))
cases.append(("READBACK of 40 words", lreq(pc.T_READBACK, 0, 40, 28), err_resp(28, E4)))
cases.append(("READBACK of 16 words (frames are exactly 8 words)", lreq(pc.T_READBACK, 0, 16, 47), err_resp(47, E4)))
cases.append(("CHECKSUM frame with a payload of 9 bytes", pc.make_frame(pc.T_CHECK, 29, struct.pack('<II', 0, 8) + b'\x00'), err_resp(29, E4)))
INV = [w ^ 0xFFFFFFFF for w in words(0, 8)]       # DIFFERENT data (inverted words), frame CRC wrong: must be rejected and must not reach the SDRAM
cases.append(("LOAD of inverted words 0..7 with a bad frame CRC is rejected", slip(raw_frame(pc.T_LOAD, 30, pc.load_payload(0, INV), crc=(zlib.crc32(struct.pack('<BBH', pc.T_LOAD, 30, 36) + pc.load_payload(0, INV)) & 0xFFFFFFFF) ^ 1)), err_resp(30, E0)))
cases.append(("CHECKSUM of words 0..7 afterwards is still the image's (the rejected frame wrote nothing)", lreq(pc.T_CHECK, 0, 8, 44), ck_resp(0, 8, 44)))
cases.append(("CHECKSUM of the last 8 image words", lreq(pc.T_CHECK, len(IMG) - 8, 8, 31), ck_resp(len(IMG) - 8, 8, 31)))
cases.append(("generation after the loader cases", prompt(P, 6, 32), gen_resp(32, GEN)))

lines = []
for i, (label, req, exp) in enumerate(cases):
    n = "c%02d" % i
    open(f"{out}/{n}.req.hex", "w").write("".join("%02x\n" % x for x in req))
    open(f"{out}/{n}.exp.hex", "w").write("".join("%02x\n" % x for x in exp))
    lines.append(f'  do_case("{out}/{n}.req.hex", "{out}/{n}.exp.hex", {len(req)}, {len(exp)}, "{n} {label}");')
open(f"{out}/cases.svh", "w").write("\n".join(lines) + "\n")
open(f"{out}/cases_full.svh", "w").write(lines[0] + "\n" + lines[3] + "\n")           # the board's bit period: two cases only
open(f"{out}/case_r1.svh", "w").write(lines[0].replace('"c00 ', '"after reset c00 ') + "\n")
open(f"{out}/vec_paths.svh", "w").write(f'`define REQ0 "{out}/c00.req.hex"\n')
# ---- loader runs into an EMPTY SDRAM (tb FULL=3: the whole image; FULL=4: 64 words, with controls) ----
NW = len(IMG)
def case_lines(items, tag):
    out = []
    for i, (label, req, exp) in enumerate(items):
        n = f"{tag}{i:03d}"
        open(f"{out_dir}/{n}.req.hex", "w").write("".join("%02x\n" % x for x in req))
        open(f"{out_dir}/{n}.exp.hex", "w").write("".join("%02x\n" % x for x in exp))
        out.append(f'  do_case("{out_dir}/{n}.req.hex", "{out_dir}/{n}.exp.hex", {len(req)}, {len(exp)}, "{n} {label}");')
    return out
out_dir = out
def full_load(seqbase=100):
    items, a = [], 0
    while a < NW:
        n = min(8, NW - a); items.append((f"LOAD words {a}..{a + n - 1}", ld_frame(a, n, seqbase + len(items)), ld_resp(a, n, seqbase + len(items)))); a += n
    k = len(items)
    items.append((f"CHECKSUM of the whole image ({NW} words)", lreq(pc.T_CHECK, 0, NW, seqbase + k), ck_resp(0, NW, seqbase + k)))
    for j, (a, n) in enumerate(((0, 8), (4000, 8), (NW - 8, 8))):
        items.append((f"READBACK words {a}..{a + n - 1}", lreq(pc.T_READBACK, a, n, seqbase + k + 1 + j), rb_resp(a, n, seqbase + k + 1 + j)))
    items.append(("generation from the image loaded over the UART", prompt(P, 6, 3), gen_resp(3, GEN)))
    return items
open(f"{out}/cases_load.svh", "w").write("\n".join(case_lines(full_load(), "L")) + "\n")
# small controls: 64 words loaded, checksum of them expected for the TRUE data; variants load corrupted / incomplete data
def small(variant):
    items = []
    for a in range(0, 64, 8):
        flip = 5 if (variant == "flip" and a == 32) else None
        if variant == "drop" and a == 32: continue
        items.append((f"LOAD words {a}..{a + 7}", ld_frame(a, 8, 200 + a, flip), ld_resp(a, 8, 200 + a)))
    items.append(("CHECKSUM of words 0..63", lreq(pc.T_CHECK, 0, 64, 210), ck_resp(0, 64, 210)))
    items.append(("READBACK words 32..39", lreq(pc.T_READBACK, 32, 8, 211), rb_resp(32, 8, 211)))
    if variant == "ok":   # a LOAD with a wrong frame CRC and different data is rejected and writes nothing
        bad = pc.load_payload(0, [w ^ 0xFFFFFFFF for w in words(0, 8)])
        items.append(("LOAD of inverted words 0..7 with a bad frame CRC", slip(raw_frame(pc.T_LOAD, 212, bad, crc=(zlib.crc32(struct.pack('<BBH', pc.T_LOAD, 212, 36) + bad) & 0xFFFFFFFF) ^ 1)), err_resp(212, E0)))
        items.append(("CHECKSUM of words 0..63 again: unchanged", lreq(pc.T_CHECK, 0, 64, 213), ck_resp(0, 64, 213)))
    return items
for v in ("ok", "flip", "drop"):
    open(f"{out}/cases_lc_{v}.svh", "w").write("\n".join(case_lines(small(v), "S" + v[0])) + "\n")
print(f"{len(cases)} cases written to {out}")
