"""Memory placement generator, checker, SDRAM image packer and Lean emitter for the fixed-point BitNet model (Tang Nano 20K).
numpy only; run with `python3 -I`.  Source of truth for the placement: this file.  The Lean constants
(IP/BitNet/Placement/Table.lean) are GENERATED from it by `lean` below.

Everything is derived from (a) the model config, (b) fxref's formats (`fxref.rec_cfg()`), (c) a few stated hardware
parameters (burst size, row size, BSRAM count) that are ASSUMPTIONS and are command-line parameters.

usage:
  memmap.py table  [--ctx N] [--kv sdram|bsram] [--rope sdram|bsram] [--md|--tsv]   placement table + checks + per-token estimate
  memmap.py lean   [--ctx N] ...                                                    Lean module text on stdout
  memmap.py pack   MODEL_PACKED_BIN [--ctx N]                                       build the image in memory from the real model,
                                                                                    print size and sha256 (writes nothing)
"""
import sys, os, math, hashlib, argparse
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))     # python3 -I does not add the script directory
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'fixedpoint'))
import numpy as np

# ---------------------------------------------------------------- hardware parameters (ASSUMPTIONS, see memmap.md)
SDRAM_BYTES = 8 * 1024 * 1024          # embedded 64 Mbit SDR SDRAM (feasibility.md)
BURST_BYTES = 32                       # ASSUMED SDRAM burst: 8 beats x 32 bit; every tensor is aligned to and padded to this
ROW_BYTES = 1024                       # ASSUMED SDRAM row (page) size for the "no burst crosses a row" check; must be a multiple of BURST_BYTES
BSRAM_BLOCKS = 46                      # GW2AR-18: 46 blocks x 18 Kbit = 828 Kbit; vendor family datasheet figure, NOT verifiable offline
BSRAM_CFGS = [(16384, 1), (8192, 2), (4096, 4), (2048, 9), (1024, 18), (512, 36)]   # (depth, width) per block, vendor memory modes (from memory)
BSRAM_BITS = 18432
LUTRAM_MAX_BITS = 2048                 # ASSUMPTION: memories this small go to distributed RAM / registers, not a BSRAM block
BW_MBPS = {'240 MB/s (100 MHz, 60%)': 240e6, '128 MB/s (64 MHz, 50%)': 128e6}    # feasibility.md section 4 (assumed, not measured)

def cdiv(a, b): return -(-a // b)
def pad(n, a=BURST_BYTES): return cdiv(n, a) * a

def bsram_blocks(depth, width):
    return min(cdiv(depth, d) * cdiv(width, w) for d, w in BSRAM_CFGS)

class Model:
    """Model config + fxref formats.  d, nh, layers, ffn, vocab, ctx."""
    def __init__(s, d=320, nh=8, layers=8, ffn=1280, vocab=4096, ctx=256, fcfg=None):
        from fxref import rec_cfg
        s.d, s.nh, s.layers, s.ffn, s.vocab, s.ctx = d, nh, layers, ffn, vocab, ctx
        s.hd = d // nh; s.half = s.hd // 2; s.c = fcfg or rec_cfg()
        assert d % nh == 0 and s.hd % 2 == 0 and d % 16 == 0 and ffn % 16 == 0   # K % 16 == 0: TiledLinear packing (16 weights / word)
        assert ctx <= s.c.MAXPOS or fcfg is not None
        assert s.hd % 4 == 0 and s.hd // 4 + 1 <= 16    # the KV row is HD int8 + one 32-bit scale word inside a 16-word row
        s.kvrow = pad(s.hd + 4)                          # bytes of one KV row (64 for HD 40): burst aligned so an append is a plain burst write

# ---------------------------------------------------------------- tensor list
def ternary_shapes(m):
    sh = {'embed.weight': (m.vocab, m.d)}
    for l in range(m.layers):
        for k in 'qkvo': sh[f'blocks.{l}.{k}.weight'] = (m.d, m.d)
        sh[f'blocks.{l}.up.weight'] = (m.ffn, m.d); sh[f'blocks.{l}.down.weight'] = (m.d, m.ffn)
    return sh

def norm_shapes(m):
    sh = {}
    for l in range(m.layers):
        for k in ('attn_norm', 'subln', 'ffn_norm'): sh[f'blocks.{l}.{k}.weight'] = m.d
        sh[f'blocks.{l}.ffn_subln.weight'] = m.ffn
    sh['final_norm.weight'] = m.d
    return sh

def fx_names(m):
    """The names fxref uses: ternary tensors (each with a dequant (M,k) in WM), norm vectors (WM), plus the global constants."""
    return set(ternary_shapes(m)) | set(norm_shapes(m))

def u32(M, k): return (M & 0xFFFF) | ((k & 0xFF) << 16)      # scale record: M (16 bit, 2^15..2^16-1) | shift k (8 bit) << 16

class Row(dict):
    def __getattr__(s, k):
        try: return s[k]
        except KeyError: raise AttributeError(k)

def build(m, kv='sdram', rope='sdram'):
    """Placement rows.  SDRAM order = read order of one token (layer blocks contiguous), embed (head scan) last, KV region at the end
    (it is runtime state, not part of the image)."""
    rows = []; cur = 0
    def sd(name, kind, payload, shape, fmt, covers, order, layer=None):
        nonlocal cur
        r = Row(name=name, kind=kind, region='SDRAM', addr=cur, payload=payload, bytes=pad(payload), align=BURST_BYTES, shape=shape, fmt=fmt,
                covers=list(covers), order=order, layer=layer, init=True)
        r['bursts'] = r.bytes // BURST_BYTES; rows.append(r); cur += r.bytes
    # global small constants first (scales of the head, rope rows)
    sd('global.scales', 'scales', 8, (2,), 'u32 x2: EMBS (int32, embed row scale, F_res frac bits) ; HEADM (M | k<<16)', ['EMBS', 'HEADM'], 'once per token', None)
    if rope == 'sdram':
        sd('rope', 'rope', m.ctx * pad(4 * m.half, 16), (m.ctx, 2 * m.half), f'per position: cos[{m.half}], sin[{m.half}] int16 LE (CB-bit signed), row {pad(4*m.half,16)} B',
           ['COS', 'SIN'], 'row t once per token', None)
        rows[-1]['row_bytes'] = pad(4 * m.half, 16)
    for l in range(m.layers):
        p = f'blocks.{l}.'
        sd(p + 'scales', 'scales', 24, (6,), 'u32 x6: dequant (M | k<<16) for q,k,v,o,up,down', [p + x + '.weight#WM' for x in ('q', 'k', 'v', 'o', 'up', 'down')],
           f'L{l} start', l)
        sd(p + 'attn_norm.weight', 'norm', 4 * m.d, (m.d,), 'int32 LE per element (WF-bit-fraction quantised weight, < 2^19)', [p + 'attn_norm.weight'], f'L{l} 1', l)
        for k in 'qkv': sd(p + k + '.weight', 'ternary', m.d * m.d // 4, (m.d, m.d), '2-bit codes, 16/word, row-major (TiledLinear)', [p + k + '.weight'], f'L{l} 2', l)
        sd(p + 'subln.weight', 'norm', 4 * m.d, (m.d,), 'int32 LE', [p + 'subln.weight'], f'L{l} 3', l)
        sd(p + 'o.weight', 'ternary', m.d * m.d // 4, (m.d, m.d), '2-bit codes', [p + 'o.weight'], f'L{l} 4', l)
        sd(p + 'ffn_norm.weight', 'norm', 4 * m.d, (m.d,), 'int32 LE', [p + 'ffn_norm.weight'], f'L{l} 5', l)
        sd(p + 'up.weight', 'ternary', m.ffn * m.d // 4, (m.ffn, m.d), '2-bit codes', [p + 'up.weight'], f'L{l} 6', l)
        sd(p + 'ffn_subln.weight', 'norm', 4 * m.ffn, (m.ffn,), 'int32 LE', [p + 'ffn_subln.weight'], f'L{l} 7', l)
        sd(p + 'down.weight', 'ternary', m.d * m.ffn // 4, (m.d, m.ffn), '2-bit codes', [p + 'down.weight'], f'L{l} 8', l)
    sd('final_norm.weight', 'norm', 4 * m.d, (m.d,), 'int32 LE', ['final_norm.weight'], 'after layers', None)
    sd('embed.weight', 'ternary', m.vocab * m.d // 4, (m.vocab, m.d), '2-bit codes (tied head); lookup reads one row, head scans all', ['embed.weight'], 'row at start, scan at end', None)
    init_end = cur
    if kv == 'sdram':
        # KV rows are written one per (layer, head, position) with a burst-granular SDRAM write (no byte mask): a row is KVROW bytes =
        # the head's HD int8 values, then the 32-bit scale word (int16 absmax, zero extended), zero padding to a burst multiple.
        # Array order inside a layer: [head][position][row], so one head's prefix 0..t-1 is ONE contiguous read of t * KVROW bytes.
        for l in range(m.layers):
            for nm, fmt in (('K', 'K'), ('V', 'V')):
                r = Row(name=f'kv.{l}.{nm}', kind='kv', region='SDRAM', addr=cur, payload=m.nh * m.ctx * m.kvrow, bytes=pad(m.nh * m.ctx * m.kvrow), align=BURST_BYTES,
                        shape=(m.nh, m.ctx, m.kvrow), fmt=f'{fmt}: [head][pos] rows of {m.kvrow} B = {m.hd} int8 | u32 scale (int16 absmax, <2^15) | zero padding',
                        covers=[], order=f'L{l} attention', layer=l, init=False, row_bytes=m.kvrow)
                r['bursts'] = r.bytes // BURST_BYTES; rows.append(r); cur += r.bytes
    return rows, init_end, cur

def bsram_mems(m, kv='sdram', rope='sdram'):
    """BSRAM / small-memory list (depth, width bits).  Widths are the fxref register widths (rec_cfg).  Architectural buffers first,
    then the buffers the existing units declare internally (nonlinear.md)."""
    c = m.c; F = m.ffn; D = m.d; mems = []
    def mem(name, depth, width, cls, note): mems.append(dict(name=name, depth=depth, width=width, cls=cls, note=note))
    mem('x_res', D, c.XW, 'arch', 'residual stream (XW bits)')
    mem('xq', F, c.AB, 'arch', 'int8 BitLinear input buffer = TiledLinear actData port (K <= ffn)')
    mem('h', F, c.HW, 'arch', 'RMSNorm output (HW bits), up to ffn_subln length')
    for n in 'qkv': mem(n, D, c.QKW, 'arch', f'{n} projection output (QKW bits)')
    mem('kq_new', D // 4, 32, 'arch', 'quantised new K (int8) staging for the KV write: 4 byte lanes x D/4 words (read as one 32-bit word)')
    mem('vq_new', D // 4, 32, 'arch', 'quantised new V (int8) staging for the KV write: 4 byte lanes x D/4 words')
    mem('kqa_new', m.nh, c.QKW, 'arch', 'absmax of the new K per head (15 bit), for the KV row scale word')
    mem('vqa_new', m.nh, c.QKW, 'arch', 'absmax of the new V per head (15 bit)')
    mem('kv_head_K', m.ctx * m.hd // 4, 32, 'arch', 'K prefix of the head being attended: int8 packed 4 per word, loaded from SDRAM before the head starts (the only KV copy on chip)')
    mem('kv_head_V', m.ctx * m.hd // 4, 32, 'arch', 'V prefix of the head being attended (same)')
    mem('kv_head_Ka', m.ctx, c.QKW, 'arch', 'K absmax per position of the head being attended (15 bit)')
    mem('kv_head_Va', m.ctx, c.QKW, 'arch', 'V absmax per position of the head being attended (15 bit)')
    mem('kv_write_fifo', 16, 32, 'arch', 'SDRAM controller write FIFO (two bursts)')
    mem('qq', D, c.QB, 'arch', 'quantised q (int8) for the score dot product')
    mem('attn_y', D, c.YW, 'arch', 'attention output (YW bits)')
    mem('ffn_act', F, c.U2W, 'arch', 'up output u, overwritten in place by relu^2 u2 (U2W >= UW)')
    mem('norm_w_stage', 2 * F, c.WF + 7, 'arch', 'ping-pong staging of the norm weight vector being used / prefetched (19 bit), 2 x ffn')
    mem('weight_fifo', 512, 32, 'arch', 'SDRAM stream reader FIFO (512 words = 64 bursts)')
    mem('rope_row', 2 * m.half, c.CB + 2, 'arch', 'cos/sin of the current position (loaded once per token)')
    mem('rmsnorm_buf_attn_ffn_final', 2048, c.XW, 'unit', 'RmsNorm.lean internal buffer, declared 2048 x inW (inW 19), instance for attn/ffn/final (D=320)')
    mem('rmsnorm_buf_subln', 2048, c.YW, 'unit', 'RmsNorm.lean internal buffer, subln (inW 16)')
    mem('rmsnorm_buf_ffn_subln', 2048, c.U2W, 'unit', 'RmsNorm.lean internal buffer, ffn_subln (inW 19, D=1280)')
    mem('softmax_S', m.ctx, c.SW, 'unit', 'Softmax unit score buffer, one head at a time')
    mem('softmax_E', m.ctx, c.EX_O + 2, 'unit', 'Softmax unit exp buffer (14 bit)')
    if rope == 'bsram':
        mem('rope_cos', m.ctx * m.half, c.CB + 2, 'table', 'cos ROM'); mem('rope_sin', m.ctx * m.half, c.CB + 2, 'table', 'sin ROM')
    if kv == 'bsram':
        for l in range(m.layers):
            for nm, w in (('K', 8), ('V', 8), ('Ka', 16), ('Va', 16)):
                mem(f'kv.{l}.{nm}', m.ctx * (m.d if w == 8 else m.nh), w, 'kv', 'KV cache in BSRAM')
    for x in mems:
        bits = x['depth'] * x['width']; x['bits'] = bits
        x['where'] = 'LUTRAM' if bits <= LUTRAM_MAX_BITS else 'BSRAM'
        x['blocks'] = bsram_blocks(x['depth'], x['width']) if x['where'] == 'BSRAM' else 0
    return mems

def const_rows(m):
    """Small constant tables held as logic ROM (Nonlinear/Tables.lean): not SDRAM, not BSRAM."""
    c = m.c
    return [dict(name='const.rsqrt_L', entries=3 * (1 << c.RS_T) + 1, width=c.RS_O + 1, covers='RS_L'),
            dict(name='const.recip_L', entries=(1 << c.RC_T) + 1, width=c.RC_O + 1, covers='RC_L'),
            dict(name='const.exp_L', entries=(1 << c.EX_T) + 1, width=c.EX_O + 1, covers='EX_L'),
            dict(name='const.scalars', entries=3, width=32, covers='L2E, CS, CV')]

# ---------------------------------------------------------------- mechanical checks
def check(m, rows, mems, init_end, end, bsram_blocks_avail=BSRAM_BLOCKS):
    """Returns list of (check name, ok, detail).  No exceptions: every failure is reported."""
    res = []
    def add(n, ok, d=''): res.append((n, bool(ok), d))
    sd = [r for r in rows if r.region == 'SDRAM']
    top = max(r.addr + r.bytes for r in sd)      # from the rows themselves, not from the builder's running pointer
    add('SDRAM capacity', top <= SDRAM_BYTES, f'end {top} <= {SDRAM_BYTES}')
    add('alignment (addr and size multiples of burst)', all(r.addr % r.align == 0 and r.bytes % r.align == 0 and r.align % BURST_BYTES == 0 for r in sd))
    add('padding < one burst, payload <= size', all(0 <= r.bytes - r.payload < BURST_BYTES for r in sd))
    srt = sorted(sd, key=lambda r: r.addr)
    ov = [(a.name, b.name) for a, b in zip(srt, srt[1:]) if a.addr + a.bytes > b.addr]
    add('no overlap (sorted adjacent)', not ov, str(ov[:3]))
    ov2 = [(a.name, b.name) for i, a in enumerate(sd) for b in sd[i + 1:] if a.addr < b.addr + b.bytes and b.addr < a.addr + a.bytes]
    add('no overlap (pairwise)', not ov2, str(ov2[:3]))
    assert ROW_BYTES % BURST_BYTES == 0
    cross = [r.name for r in sd if r.bytes and any(((r.addr + o) // ROW_BYTES) != ((r.addr + o + BURST_BYTES - 1) // ROW_BYTES) for o in range(0, r.bytes, BURST_BYTES))]
    add('no burst crosses a row boundary', not cross, str(cross[:3]))
    names = [r.name for r in sd]
    add('unique names', len(names) == len(set(names)))
    # every fxref tensor present exactly once
    cover = {}
    for r in sd:
        for x in r.covers: cover[x] = cover.get(x, 0) + 1
    need = fx_names(m)
    have_t = {k: cover.get(k, 0) for k in need}
    add('every fxref tensor present exactly once', all(v == 1 for v in have_t.values()), str([k for k, v in have_t.items() if v != 1][:4]))
    wm = [f'blocks.{l}.{k}.weight#WM' for l in range(m.layers) for k in ('q', 'k', 'v', 'o', 'up', 'down')]
    extra = ['EMBS', 'HEADM'] + ([] if 'COS' not in cover and not any(r.name == 'rope' for r in rows) else ['COS', 'SIN'])
    add('every dequant (M,k), EMBS, HEADM, COS/SIN present exactly once', all(cover.get(x, 0) == 1 for x in wm + extra), str([x for x in wm + extra if cover.get(x, 0) != 1][:4]))
    add('nothing unknown covered', set(cover) <= need | set(wm) | set(extra) | {'COS', 'SIN'}, str(sorted(set(cover) - need - set(wm) - set(extra))[:4]))
    # ternary tensors: stream words
    add('ternary: K % 16 == 0 and bytes = N*K/4', all(r.shape[1] % 16 == 0 and r.payload == r.shape[0] * r.shape[1] // 4 for r in sd if r.kind == 'ternary'))
    kd = sorted({r.shape[1] for r in sd if r.kind == 'ternary'})
    add('K domain of TiledLinear {320,1280} (model dims)', m.d != 320 or kd == [320, 1280], str(kd))
    add('initialised image is a prefix [0, init_end)', all(r.addr + r.bytes <= init_end for r in sd if r.init) and all(r.addr >= init_end for r in sd if not r.init))
    tot = sum(x['blocks'] for x in mems)
    add(f'BSRAM blocks {tot} <= {bsram_blocks_avail}', tot <= bsram_blocks_avail, f'arch {sum(x["blocks"] for x in mems if x["cls"]=="arch")}, unit {sum(x["blocks"] for x in mems if x["cls"]=="unit")}, table {sum(x["blocks"] for x in mems if x["cls"]=="table")}, kv {sum(x["blocks"] for x in mems if x["cls"]=="kv")}')
    return res

# ---------------------------------------------------------------- per-token traffic (estimates = arithmetic)
def bursts_range(addr, n):
    """number of bursts touched by n bytes starting at addr"""
    return 0 if n == 0 else (addr + n - 1) // BURST_BYTES - addr // BURST_BYTES + 1

def per_token(m, rows, t):
    """bytes (burst-rounded) read/written for one token at cache length t (t >= 1, the new token included). Returns dict."""
    by = {r.name: r for r in rows}; rd = 0; wr = 0; parts = {}
    def R(label, nb): nonlocal rd; rd += nb * BURST_BYTES; parts[label] = parts.get(label, 0) + nb * BURST_BYTES
    # tensors read in full
    for r in rows:
        if r.kind in ('ternary', 'norm', 'scales') and r.name != 'embed.weight': R(r.kind, r.bursts)
    R('ternary', by['embed.weight'].bursts)                                  # head scan
    emb_row = m.d // 16 * 4                                                  # 80 B for d = 320
    worst = max(bursts_range(by['embed.weight'].addr + tok * emb_row, emb_row) for tok in range(m.vocab))
    R('embed row', worst)
    if 'rope' in by: R('rope', bursts_range(by['rope'].addr, by['rope'].row_bytes))
    kvb = 0
    for l in range(m.layers):
        for nm in ('K', 'V'):
            r = by.get(f'kv.{l}.{nm}')
            if r is None: continue
            for h in range(m.nh):
                base = r.addr + h * m.ctx * m.kvrow
                R('kv read', bursts_range(base, t * m.kvrow))                        # prefix 0..t-1 of head h (one contiguous read)
                wr += bursts_range(base + (t - 1) * m.kvrow, m.kvrow) * BURST_BYTES  # the new row (burst aligned: exactly kvrow bytes)
    return dict(read=rd, write=wr, parts=parts)

# ---------------------------------------------------------------- image
def fx_arrays_check(m, fx):
    """The model object must be consistent with the layout dims."""
    assert (fx.D, fx.NH, fx.L) == (m.d, m.nh, m.layers) and fx.EMB.shape == (m.vocab, m.d)

def pack_ternary(Wt):
    N, K = Wt.shape; assert K % 16 == 0
    code = np.where(Wt == 1, 2, np.where(Wt == 0, 1, 0)).astype(np.uint64).reshape(N, K // 16, 16)
    return (code << (2 * np.arange(16)).astype(np.uint64)).sum(-1).astype('<u4').reshape(-1)

def unpack_ternary(words, N, K):
    w = words.astype(np.uint64).reshape(N, K // 16, 1)
    code = ((w >> (2 * np.arange(16)).astype(np.uint64)) & 3).reshape(N, K).astype(np.int64)
    return np.where(code == 2, 1, np.where(code == 1, 0, np.where(code == 0, -1, 0))).astype(np.int8)    # 11 treated as 0 (TiledLinear)

def build_image(m, rows, init_end, fx):
    """SDRAM image (bytes, length init_end) from an fxref.FX object: fx.WN (ternary states), fx.WM (norm int vectors, (M,k) dequants),
    fx.EMB / EMBS / HEADM, fx.COS / SIN.  Padding bytes = 0x55 (code 01 = weight 0), never consumed by the stream."""
    fx_arrays_check(m, fx)
    img = bytearray(b'\x55' * init_end)
    def put(r, b):
        assert len(b) == r.payload, (r.name, len(b), r.payload); img[r.addr:r.addr + r.payload] = b
    c = m.c
    for r in rows:
        if not r.init: continue
        n = r.name
        if r.kind == 'ternary': put(r, pack_ternary(fx.WN[n]).tobytes())
        elif r.kind == 'norm':
            v = np.asarray(fx.WM[n], dtype=np.int64); assert v.shape == r.shape and np.abs(v).max() < (1 << 31) and np.abs(v).max() < (1 << (c.WF + 7)), n
            put(r, v.astype('<i4').tobytes())
        elif n == 'global.scales':
            assert abs(fx.EMBS) < (1 << 31); M, k = fx.HEADM
            put(r, np.array([fx.EMBS & 0xFFFFFFFF, u32(M, k)], dtype='<u4').tobytes())
        elif r.kind == 'scales':
            p = n[:-len('scales')]; w = []
            for x in ('q', 'k', 'v', 'o', 'up', 'down'):
                M, k = fx.WM[p + x + '.weight']; assert 0 <= M < (1 << 16) and 0 <= k < 256; w.append(u32(M, k))
            put(r, np.array(w, dtype='<u4').tobytes())
        elif n == 'rope':
            rb = r.row_bytes; out = bytearray(b'\x55' * r.bytes)
            for t in range(m.ctx):
                row = np.concatenate([fx.COS[t], fx.SIN[t]]).astype('<i2').tobytes(); out[t * rb:t * rb + len(row)] = row
            put(r, bytes(out[:r.payload]))
        else: raise AssertionError(n)
    return bytes(img)

def read_back(m, rows, img, fx):
    """Decode every initialised tensor from the image and compare with the fxref object; returns list of mismatching names."""
    bad = []; by = {r.name: r for r in rows}
    for r in rows:
        if not r.init: continue
        b = np.frombuffer(img, dtype=np.uint8, count=r.payload, offset=r.addr); n = r.name
        if r.kind == 'ternary':
            if not np.array_equal(unpack_ternary(b.view('<u4'), *r.shape), fx.WN[n]): bad.append(n)
        elif r.kind == 'norm':
            if not np.array_equal(b.view('<i4').astype(np.int64), np.asarray(fx.WM[n], dtype=np.int64)): bad.append(n)
        elif n == 'global.scales':
            w = b.view('<u4'); M, k = fx.HEADM
            if int(w[0]) != fx.EMBS & 0xFFFFFFFF or int(w[1]) != u32(M, k): bad.append(n)
        elif r.kind == 'scales':
            w = b.view('<u4'); p = n[:-len('scales')]
            if [int(x) for x in w] != [u32(*fx.WM[p + x + '.weight']) for x in ('q', 'k', 'v', 'o', 'up', 'down')]: bad.append(n)
        elif n == 'rope':
            rb = r.row_bytes
            for t in range(m.ctx):
                row = np.frombuffer(img, dtype='<i2', count=2 * m.half, offset=r.addr + t * rb).astype(np.int64)
                if not (np.array_equal(row[:m.half], fx.COS[t]) and np.array_equal(row[m.half:], fx.SIN[t])): bad.append(f'rope[{t}]'); break
    return bad

# ---------------------------------------------------------------- reports
def ctx_limits(m, kv_blocks_free, fixed_sdram_end):
    """Largest context from the KV budgets (arithmetic).  SDRAM: bytes per token over all layers, rows padded per array."""
    best_sd = 0
    for ctx in range(1, 4096):
        need = m.layers * 2 * pad(m.nh * ctx * m.kvrow)
        if fixed_sdram_end + need <= SDRAM_BYTES: best_sd = ctx
        else: break
    # BSRAM: (a) one memory per array (4 per layer, each occupies whole blocks) and (b) ideal packing of all KV bits into free blocks (upper bound)
    best_bs = 0
    for ctx in range(1, 4096):
        b = sum(bsram_blocks(ctx * (m.d if w == 8 else m.nh), w) for _ in range(m.layers) for w in (8, 8, 16, 16))
        if b <= kv_blocks_free: best_bs = ctx
        else: break
    bits_tok = m.layers * (2 * m.d * m.c.KVB + 2 * m.nh * 16)
    ideal = (kv_blocks_free * BSRAM_BITS) // bits_tok
    return best_sd, (best_bs, ideal, bits_tok)

def table_text(m, rows, mems, init_end, end, res, fmt='md'):
    o = []
    sep = ' | ' if fmt == 'md' else '\t'
    def line(*cells):
        o.append(('| ' + ' | '.join(str(x) for x in cells) + ' |') if fmt == 'md' else '\t'.join(str(x) for x in cells))
    line('tensor', 'region', 'address', 'bytes', 'payload', 'align', 'bursts', 'read order', 'format')
    if fmt == 'md': line(*['---'] * 9)
    for r in rows: line(r.name, r.region, f'0x{r.addr:06X}', r.bytes, r.payload, r.align, r.bursts, r.order, r.fmt)
    return '\n'.join(o)

FAULTS = {   # negative-control fault injection (test only): corrupt the placement after build, before the checks
    'overlap': lambda rr: next(r for r in rr if r.name == 'blocks.1.k.weight').__setitem__('addr', next(r for r in rr if r.name == 'blocks.1.k.weight')['addr'] - 32),
    'misalign': lambda rr: next(r for r in rr if r.name == 'blocks.1.k.weight').__setitem__('addr', next(r for r in rr if r.name == 'blocks.1.k.weight')['addr'] + 4),
    'missing': lambda rr: rr.remove(next(r for r in rr if r.name == 'blocks.0.v.weight')),
}

def positive(s):
    v = int(s)
    if v < 1: raise argparse.ArgumentTypeError(f'must be a positive integer, got {v}')
    return v

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('cmd', choices=['table', 'lean', 'pack', 'summary'])
    ap.add_argument('model', nargs='?')
    ap.add_argument('--ctx', type=positive, default=256)
    ap.add_argument('--kv', choices=['sdram', 'bsram'], default='sdram'); ap.add_argument('--rope', choices=['sdram', 'bsram'], default='sdram')
    ap.add_argument('--tsv', action='store_true')
    ap.add_argument('--out', default=None, help='pack: also write the byte image to this path (keep it OUTSIDE the source tree)')
    ap.add_argument('--bsram-blocks', type=positive, default=BSRAM_BLOCKS)
    ap.add_argument('--cfg', default='real', choices=['real', 'small'], help='small = the seeded synthetic configuration of the layer sequencer test (d 80, 2 heads, 2 layers, ffn 160, vocab 64, ctx 48)')
    ap.add_argument('--ns', default='Table', help='Lean namespace suffix of the emitted table (Sparkle.IP.BitNet.Placement.<ns>)')
    ap.add_argument('--inject-fault', choices=sorted(FAULTS), help='negative controls only: corrupt the placement before the checks')
    a = ap.parse_args()
    if a.cmd == 'pack' and not a.model: ap.error('pack needs MODEL_PACKED_BIN')
    m = Model(d=80, nh=2, layers=2, ffn=160, vocab=64, ctx=48) if a.cfg == 'small' else Model(ctx=a.ctx)
    rows, init_end, end = build(m, a.kv, a.rope); mems = bsram_mems(m, a.kv, a.rope)
    if a.inject_fault: FAULTS[a.inject_fault](rows)
    res = check(m, rows, mems, init_end, end, a.bsram_blocks)
    failed = [x for x in res if not x[1]]
    if a.cmd == 'summary':
        import report; report.summary(m, rows, mems, init_end, end, res, a)
        if failed: print(f'\nFAILED {len(failed)} check(s): ' + '; '.join(f'{n} ({d})' for n, _, d in failed), file=sys.stderr); sys.exit(1)
        return
    if failed:   # refuse to write any artifact from a placement that fails a mechanical check
        print(f'memmap: refusing to produce output, {len(failed)} check(s) failed:', file=sys.stderr)
        for n, _, d in failed: print(f'  FAIL: {n}' + (f' ({d})' if d else ''), file=sys.stderr)
        sys.exit(1)
    if a.cmd == 'table':
        print(table_text(m, rows, mems, init_end, end, res, 'tsv' if a.tsv else 'md'))
    elif a.cmd == 'lean':
        import emit_lean; sys.stdout.write(emit_lean.emit(m, rows, mems, init_end, end, a.bsram_blocks, a.kv, a.rope, a.ns))
    elif a.cmd == 'pack':
        from fref import parse
        from fxref import FX
        W, H = parse(a.model); C = H['config']; assert (C['d'], C['n_head'], C['n_layer'], C['vocab']) == (m.d, m.nh, m.layers, m.vocab), C
        fx = FX(W, H, m.c); img = build_image(m, rows, init_end, fx); bad = read_back(m, rows, img, fx)
        print('image bytes', len(img), 'sha256', hashlib.sha256(img).hexdigest(), 'readback mismatches', bad, 'init_end', init_end, 'end(with KV)', end)
        if a.out: open(a.out, 'wb').write(img)
        if bad: sys.exit(1)

if __name__ == '__main__': main()
