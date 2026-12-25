"""Golden data for the BitNet layer sequencer test: a SEEDED SYNTHETIC small model (no model weights anywhere) run through
fxref.py (rec_cfg).  usage: python3 -I gen_golden.py OUT_DIR [--full]      (numpy only; imports ../fixedpoint/fxref.py)

Config (small, same formats as the real network): D=80 (2 heads of 40), FFN=160, vocab 64, 2 layers, KV positions 16.
Files written to OUT_DIR:
  meta.txt     key value lines: configuration, constants (eps, CS, EMBS, head M/k), weight-image layout, prompt, expected tokens
  weights.txt  the weight image, u32 words in hex, 8 per line (layout below)
  trace.txt    expected trace, in hardware event order, as segments (token, layer, tag, count, hash); the layer outputs (tag XD),
               the logits (LG) and the token (TOK) are also listed in full
  (with --full: trace_full.txt, every record, for local debugging; not committed)
Weight image (words, in this order): [EMBS, headHdr] [final_norm: D words] [embedding table: V*D/16 words]
  per layer: attn_norm D | q 1+D*D/16 | k | v | subln D | o | ffn_norm D | up 1+FFN*D/16 | ffn_subln FFN | down 1+D*FFN/16
  header word of a ternary tensor = M | (k << 16); a norm word = wq & 0x7FFFF; ternary words as in tiled-linear.md (2 bits, 10=+1 01=0 00=-1)
"""
import sys, os, math
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, '..', 'fixedpoint'))
import numpy as np
from fxref import FX, rec_cfg, rshr, rshr_v

D, NH, FFN, V, L, MAXPOS, SEED = 80, 2, 160, 64, 2, int(os.environ.get("LS_MAXPOS", "16")), int(os.environ.get("LS_SEED", "7"))
HD = D // NH
PROMPT, GEN = [5, 17, 33], int(os.environ.get("LS_GEN", "6"))
if os.environ.get("LS_PLEN"):          # long seeded random prompt (a separate generator, so the model weights are unchanged)
    PROMPT = [int(x) for x in np.random.default_rng(1234).integers(0, 64, int(os.environ["LS_PLEN"]))]
OUT = sys.argv[1]; FULL = '--full' in sys.argv
os.makedirs(OUT, exist_ok=True)
c = rec_cfg()
rng = np.random.default_rng(SEED)

# ---- tags (hardware trace tags) ----
T = dict(EMB=1, HA=2, XA=3, XQ=4, Q=5, K=6, V=7, QR=8, KR=9, QA=10, QQ=11, KA=12, KQ=13, VA=14, VQ=15, SC=16, Y=17, HS=18, XO=19,
         HF=20, U2=21, HG=22, XD=23, HN=24, LG=25, TOK=26)
FULLTAGS = {T['XD'], T['LG'], T['TOK']}

# ---- synthetic model ----
def tern(n, k):
    return rng.choice([-1, 0, 1], size=(n, k), p=[0.35, 0.30, 0.35]).astype(np.int8)
SCALE = dict(q=0.1, k=0.1, v=0.06, o=0.03, up=0.03, down=0.012)
NORMR = {'attn_norm': (59291, 74849, 66862, 2367), 'subln': (45973, 101587, 64601, 6492), 'ffn_norm': (50409, 75758, 63907, 3218),
         'ffn_subln': (71995, 169793, 130647, 6980), 'final_norm': (92736, 116323, 105418, 3779)}
def norm_wq(kind, n):
    lo, hi, mu, sd = NORMR[kind]
    return np.clip(np.rint(rng.normal(mu, sd, n)), lo, hi).astype(np.int64)
W = {}; WQ = {}; TERN = {}
EMB_SCALE = 0.05
TERN['embed.weight'] = tern(V, D); W['embed.weight'] = (TERN['embed.weight'], EMB_SCALE)
def put_norm(name, kind, n):
    wq = norm_wq(kind, n); WQ[name] = wq
    W[name] = wq.astype(np.float64) / (math.sqrt(n) * (1 << c.WF))
put_norm('final_norm.weight', 'final_norm', D)
for l in range(L):
    p = 'blocks.%d.' % l
    put_norm(p + 'attn_norm.weight', 'attn_norm', D); put_norm(p + 'subln.weight', 'subln', D)
    put_norm(p + 'ffn_norm.weight', 'ffn_norm', D); put_norm(p + 'ffn_subln.weight', 'ffn_subln', FFN)
    for kd, (n, k) in dict(q=(D, D), k=(D, D), v=(D, D), o=(D, D), up=(FFN, D), down=(D, FFN)).items():
        TERN[p + kd + '.weight'] = tern(n, k); W[p + kd + '.weight'] = (TERN[p + kd + '.weight'], SCALE[kd])
H = {'config': {'d': D, 'n_head': NH, 'n_layer': L}}
fx = FX(W, H, c); fx2 = FX(W, H, c)
for name, wq in WQ.items():
    assert (fx.WM[name] == wq).all(), name        # float round trip reproduces the integers

# ---- weight image ----
def pack_row_words(states):          # (N, K) -> N*K/16 words, row-major
    N, K = states.shape; assert K % 16 == 0
    code = np.where(states > 0, 2, np.where(states == 0, 1, 0)).astype(np.uint64)
    code = code.reshape(N, K // 16, 16)
    words = np.zeros((N, K // 16), np.uint64)
    for i in range(16): words |= code[:, :, i] << np.uint64(2 * i)
    return [int(w) for w in words.reshape(-1)]
def hdr(name):
    M, k = fx.WM[name]; assert 0 < M < (1 << 16) and 1 <= k < 64
    return M | (k << 16)
words = []
def off(): return len(words)
EMBS = fx.EMBS; HM, HK = fx.HEADM
assert 0 < HM < (1 << 16) and 1 <= HK < 64
G_BASE = off(); words += [EMBS & 0xFFFFFFFF, HM | (HK << 16)]
FN_BASE = off(); words += [int(v) & 0x7FFFF for v in WQ['final_norm.weight']]
EMB_BASE = off(); words += pack_row_words(TERN['embed.weight'])
LAYER_BASE = off(); layer_off = {}
for l in range(L):
    p = 'blocks.%d.' % l; start = off()
    for nm, key in [('attn_norm', 'attn_norm.weight'), ('q', 'q.weight'), ('k', 'k.weight'), ('v', 'v.weight'), ('subln', 'subln.weight'),
                    ('o', 'o.weight'), ('ffn_norm', 'ffn_norm.weight'), ('up', 'up.weight'), ('ffn_subln', 'ffn_subln.weight'), ('down', 'down.weight')]:
        layer_off.setdefault(nm, off() - start) if l == 0 else None
        if nm in ('attn_norm', 'subln', 'ffn_norm', 'ffn_subln'):
            words += [int(v) & 0x7FFFF for v in WQ[p + key]]
        else:
            words += [hdr(p + key)] + pack_row_words(TERN[p + key])
    if l == 0: LAYER_WORDS = off() - start
assert off() == LAYER_BASE + L * LAYER_WORDS
words = [w & 0xFFFFFFFF for w in words]

# ---- traced step: transcription of FX.step with trace events in hardware order ----
def hashrec(h, idx, val):
    return (h * 1000003 + idx * 4294967296 + (val & 0xFFFFFFFF) + 1) % ((1 << 61) - 1)
def traced_step(fx, tok, ev):
    c = fx.c; Dm, NHh, HDd, t = fx.D, fx.NH, fx.HD, fx.t
    def E(layer, tag, idx, val): ev.append((layer, T[tag], int(idx), int(val)))
    x = fx.EMB[tok].astype(np.int64) * fx.EMBS
    for i in range(Dm): E(0, 'EMB', i, x[i])
    xs = []
    for l in range(fx.L):
        p = 'blocks.%d.' % l
        h = fx.rms(x, c.FR, p + 'attn_norm.weight', 'attn', c.HW)
        for i in range(Dm): E(l, 'HA', i, h[i])
        def quant_x(h_):
            xq, a = fx.quantv(h_, fx.qA); E(l, 'XA', 0, a)
            for i in range(len(xq)): E(l, 'XQ', i, xq[i])
        quant_x(h)
        q = fx.blin(h, p + 'q.weight', 'q', c.QKW)
        for i in range(Dm): E(l, 'Q', i, q[i])
        q = q.reshape(NHh, HDd)
        def rope_ev(a, tag):
            fx.t = t; o = fx.rope(a)
            for hh in range(NHh):
                for j in range(HDd // 2):
                    E(l, tag, hh * HDd + j, o[hh, j]); E(l, tag, hh * HDd + j + HDd // 2, o[hh, j + HDd // 2])
            return o
        q = rope_ev(q, 'QR')
        qq, aq = fx.qh(q, fx.qQ)
        for hh in range(NHh):
            E(l, 'QA', hh, aq[hh])
            for d in range(HDd): E(l, 'QQ', hh * HDd + d, qq[hh, d])
        k = fx.blin(h, p + 'k.weight', 'k', c.QKW)
        for i in range(Dm): E(l, 'K', i, k[i])
        k = rope_ev(k.reshape(NHh, HDd), 'KR')
        kq, ka = fx.qh(k, fx.qK)
        for hh in range(NHh):
            E(l, 'KA', hh, ka[hh])
            for d in range(HDd): E(l, 'KQ', hh * HDd + d, kq[hh, d])
        v = fx.blin(h, p + 'v.weight', 'v', c.QKW)
        for i in range(Dm): E(l, 'V', i, v[i])
        vq, va = fx.qh(v.reshape(NHh, HDd), fx.qK)
        for hh in range(NHh):
            E(l, 'VA', hh, va[hh])
            for d in range(HDd): E(l, 'VQ', hh * HDd + d, vq[hh, d])
        fx.Kq[l, t], fx.Ka[l, t], fx.Vq[l, t], fx.Va[l, t] = kq, ka, vq, va
        Kq, Ka, Vq, Va = fx.Kq[l, :t + 1], fx.Ka[l, :t + 1], fx.Vq[l, :t + 1], fx.Va[l, :t + 1]
        # ---- attention (the lines of FX.step) ----
        acc = np.einsum('hd,thd->ht', qq, Kq)
        g = rshr(aq[:, None] * Ka.T * fx.CS, fx.CSB - (c.FS + c.GB - 2 * c.FQ))
        sc = rshr(acc * g, c.GB); sc = fx.rec('score', sc, c.SW)
        d_ = sc.max(-1, keepdims=True) - sc
        x2 = d_ * fx.L2E; sh = c.FS + c.L2E
        nn_ = x2 >> sh; f = x2 & ((1 << sh) - 1); fb = sh - c.EX_T; idx = f >> fb; low = f & ((1 << fb) - 1)
        t0 = fx.EX_L[idx]; t1 = fx.EX_L[idx + 1]; e0 = t0 - rshr((t0 - t1) * low, fb)
        e = np.where(nn_ > c.EX_O + 1, 0, rshr_v(e0, nn_)); Z = e.sum(-1)
        w = rshr(e * Va.T, c.WS); accv = np.einsum('ht,thd->hd', w, Vq)
        y = np.empty((NHh, HDd), np.int64)
        for hh in range(NHh):
            r, n = fx.recip(int(Z[hh])); t1_ = rshr(accv[hh] * r, c.RC_O)
            y[hh] = rshr(t1_ * fx.CV, 20 + n + c.FQ - c.WS - c.FY)
            for tt in range(t + 1): E(l, 'SC', (hh << 8) | tt, sc[hh, tt])
            for d in range(HDd): E(l, 'Y', hh * HDd + d, min(max(int(y[hh, d]), -(1 << (c.YW - 1))), (1 << (c.YW - 1)) - 1))
        y = fx.rec('attn_y', y.reshape(Dm), c.YW)
        hs = fx.rms(y, c.FY, p + 'subln.weight', 'subln', c.HW)
        for i in range(Dm): E(l, 'HS', i, hs[i])
        quant_x(hs)
        x = fx.rec('x', x + fx.blin(hs, p + 'o.weight', 'o', c.XW), c.XW)
        for i in range(Dm): E(l, 'XO', i, x[i])
        h = fx.rms(x, c.FR, p + 'ffn_norm.weight', 'ffn', c.HW)
        for i in range(Dm): E(l, 'HF', i, h[i])
        quant_x(h)
        u = fx.blin(h, p + 'up.weight', 'up', c.UW); u = np.maximum(u, 0)
        u2 = fx.rec('u2', rshr(u * u, 2 * c.FU - c.FU2), c.U2W)
        for i in range(FFN): E(l, 'U2', i, u2[i])
        hd = fx.rms(u2, c.FU2, p + 'ffn_subln.weight', 'ffn_subln', c.HW)
        for i in range(FFN): E(l, 'HG', i, hd[i])
        quant_x(hd)
        x = fx.rec('x', x + fx.blin(hd, p + 'down.weight', 'down', c.XW), c.XW)
        for i in range(Dm): E(l, 'XD', i, x[i])
        xs.append(x.copy())
    h = fx.rms(x, c.FR, 'final_norm.weight', 'final', c.HW)
    for i in range(Dm): E(fx.L, 'HN', i, h[i])
    acc = fx.mm('embed.weight', h); M, k = fx.HEADM
    lg = fx.rec('logit', rshr(acc * M, k), c.LW)
    for i in range(V): E(fx.L, 'LG', i, lg[i])
    tk = int(np.argmax(lg)); E(fx.L, 'TOK', 0, tk)
    fx.t += 1
    return lg, xs, tk

# ---- run: prompt, then greedy generation ----
steps = len(PROMPT) + GEN - 1
tokens_in = []; tokens_out = []; seg_lines = []; allrec = []
cur = PROMPT[0]
for s in range(steps):
    tok = PROMPT[s] if s < len(PROMPT) else tokens_out[-1]
    tokens_in.append(tok)
    ev = []; coll = [[] for _ in range(L)]
    lg, xs, tk = traced_step(fx, tok, ev)
    ref = fx2.step(tok, collect=coll)            # fxref's own step: logits and block outputs must be identical
    assert (ref == lg).all() and all((coll[l][0] == xs[l]).all() for l in range(L)), 'transcription differs from FX.step at step %d' % s
    assert fx.t == fx2.t
    tokens_out.append(tk)
    allrec.append(ev)
    # segments: runs of equal (layer, tag)
    i = 0
    while i < len(ev):
        j = i
        while j < len(ev) and ev[j][0] == ev[i][0] and ev[j][1] == ev[i][1]: j += 1
        h = 0
        for (_, _, idx, val) in ev[i:j]: h = hashrec(h, idx, val)
        full = ev[i][1] in FULLTAGS
        seg_lines.append('S %d %d %d %d %d %d' % (s, ev[i][0], ev[i][1], j - i, h, 1 if full else 0))
        if full:
            for (_, _, idx, val) in ev[i:j]: seg_lines.append('%d %d' % (idx, val))
        i = j
assert not fx.sat and not fx2.sat, ('saturation events', fx.sat)
gen = tokens_out[len(PROMPT) - 1:]

# ---- files ----
def eps_of(n, fin): return int(round(1e-6 * n * (1 << (2 * fin))))
meta = ['D %d' % D, 'NH %d' % NH, 'HD %d' % HD, 'FFN %d' % FFN, 'V %d' % V, 'L %d' % L, 'MAXPOS %d' % MAXPOS,
        'epsD %d' % eps_of(D, c.FR), 'epsF %d' % eps_of(FFN, c.FU2), 'epsY %d' % eps_of(D, c.FY), 'CS %d' % fx.CS, 'CV %d' % fx.CV,
        'EMBS %d' % EMBS, 'HEADM %d' % HM, 'HEADK %d' % HK,
        'G_BASE %d' % G_BASE, 'FN_BASE %d' % FN_BASE, 'EMB_BASE %d' % EMB_BASE, 'LAYER_BASE %d' % LAYER_BASE, 'LAYER_WORDS %d' % LAYER_WORDS,
        'NWORDS %d' % len(words)]
meta += ['OFF_%s %d' % (k.upper(), v) for k, v in layer_off.items()]
meta += ['PROMPT ' + ' '.join(map(str, PROMPT)), 'STEPS %d' % steps, 'TOKENS_IN ' + ' '.join(map(str, tokens_in)),
         'TOKENS_OUT ' + ' '.join(map(str, tokens_out)), 'GENERATED ' + ' '.join(map(str, gen)), 'SEED %d' % SEED]
meta += ['TAG_%s %d' % (k, v) for k, v in T.items()]
open(os.path.join(OUT, 'meta.txt'), 'w').write('\n'.join(meta) + '\n')
open(os.path.join(OUT, 'weights.txt'), 'w').write('\n'.join(' '.join('%08x' % w for w in words[i:i + 8]) for i in range(0, len(words), 8)) + '\n')
open(os.path.join(OUT, 'trace.txt'), 'w').write('\n'.join(seg_lines) + '\n')
if FULL:
    open(os.path.join(OUT, 'trace_full.txt'), 'w').write('\n'.join('%d %d %d %d %d' % ((s,) + r) for s, ev in enumerate(allrec) for r in ev) + '\n')
print('steps', steps, 'tokens in', tokens_in, 'out', tokens_out, 'generated', gen)
print('stat', {k: v for k, v in sorted(fx.stat.items())})
print('words', len(words), 'layer words', LAYER_WORDS, 'records', sum(len(e) for e in allrec))
