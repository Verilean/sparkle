#!/usr/bin/env python3
"""Vectors for the whole-top RTL test of the BitNet board top (scripts/bitnet/rtl_sim/run_top.sh).

usage: python3 -I make_vectors.py PC_HOST.py OUTDIR

Requests are built with the frame functions of notes/bitnet-tang20k/generate/pc_host.py (the PC protocol), the expected positive responses
too.  Positive cases use the SYNTHETIC small configuration's prompt [5,17,33] whose greedy continuation [38,58,59,16,59,35] is the fxref
result of the committed synthetic golden data (Tests/BitNet/golden/layer_seq/meta.txt); a shorter max_new gives a prefix of it.  Error cases
have no PC reference (the hardware's own texts, the same strings as the simulation driver); the response sequence number is the request's
sequence byte (0 if fewer than 2 bytes were received).  Nothing here is random: every case is fixed.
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
E0, E1, E2, E3 = "bad frame (length or CRC)", "bad PROMPT frame", "token id outside the vocabulary", "prompt + generation exceed the KV positions"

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
cases.append(("3 ids + max_new 15 = 17 positions > 16", prompt(P, 15, 8), err_resp(8, E3)))
cases.append(("17 ids (more than the id buffer)", slip(raw_frame(1, 10, struct.pack('<H', 1) + b''.join(struct.pack('<H', i) for i in range(17)))), err_resp(10, E3)))
cases.append(("length field larger than the bytes sent", slip(raw_frame(1, 11, struct.pack('<HHHH', 2, 5, 17, 33), n=40)), err_resp(11, E0)))
cases.append(("malformed escape (DB 41)", bytes([0xC0, 1, 12, 0xDB, 0x41, 4, 0, 0, 0, 0xC0]), err_resp(12, E0)))
cases.append(("END END (empty frame) is skipped, then a good request", bytes([0xC0, 0xC0]) + prompt(P, 2, 13), gen_resp(13, GEN[:2])))
cases.append(("garbage bytes closed by an END: rejected as one frame (seq = its second byte)", bytes([0x11, 0x22, 0x33, 0xC0]), err_resp(0x22, E0)))
cases.append(("good request after the garbage", prompt(P, 6, 15), gen_resp(15, GEN)))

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
print(f"{len(cases)} cases written to {out}")
