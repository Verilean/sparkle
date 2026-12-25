"""Golden vectors for the BitNet nonlinear units, computed by fxref.py (rec_cfg) with SEEDED SYNTHETIC inputs.
No model weights are read or written: the embedding is a seeded random ternary matrix and the norm weights are seeded
random integers with the shapes / value ranges (scalars) of the real quantised norm weights (synth.py).
usage: python3 -I gen_golden.py OUT_DIR       (numpy only; imports ../fixedpoint/fxref.py)
Files (text, one record per line, integers): tables.txt recip.txt rsqrt.txt exp.txt relu.txt rope.txt rms.txt softmax.txt"""
import sys, os, math
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__))); sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'fixedpoint'))
import numpy as np
from fxref import rec_cfg, rshr, rshr_v
from synth import build_fx, synth_norm

OUT = sys.argv[1]; os.makedirs(OUT, exist_ok=True)
c = rec_cfg(); fx = build_fx(c)
rng = np.random.default_rng(20260101)
def w(name, lines):
    open(os.path.join(OUT, name), 'w').write('\n'.join(lines) + '\n')
def ints(a): return ' '.join(str(int(v)) for v in a)

# ---------------- tables (fxref's own arrays) ----------------
def cks(a): return int(sum((i + 1) * (int(v) & 0xFFFF) for i, v in enumerate(a.reshape(-1))) % (1 << 61))
w('tables.txt', ['rsqrt ' + ints(fx.RS_L), 'recip ' + ints(fx.RC_L), 'exp ' + ints(fx.EX_L), 'l2e %d' % fx.L2E, 'cv %d' % fx.CV,
                 'cos %d %d' % (fx.COS.size, cks(fx.COS)), 'sin %d %d' % (fx.SIN.size, cks(fx.SIN))])

# ---------------- recip: a in [1, 2^22) ----------------
A = sorted({1, 2, 3, 4, 5, 15, 16, 17, 31, 32, 33, 4095, 4096, 4097, (1 << 21) - 1, 1 << 21, (1 << 22) - 1, (1 << 22) - 2})
A += [int(v) for v in rng.integers(1, 1 << 22, 60)] + [int(2 ** rng.uniform(0, 22)) or 1 for _ in range(60)]
A = [min(max(a, 1), (1 << 22) - 1) for a in A]
w('recip.txt', ['%d %d %d' % ((a,) + fx.recip(a)) for a in A])

# ---------------- rsqrt: ss in [1, 2^48) ----------------
S = sorted({1, 2, 3, 4, 5, 15, 16, 17, 63, 64, 65, 255, 256, 5368, 5369, (1 << 47) - 1, 1 << 47, (1 << 48) - 1, (1 << 46) + 12345})
S += [int(2 ** rng.uniform(0, 47.99)) or 1 for _ in range(120)]
S = [min(max(a, 1), (1 << 48) - 1) for a in S]
w('rsqrt.txt', ['%d %d %d' % (s_, fx.rsqrt(s_)[0], 2 * fx.rsqrt(s_)[1]) for s_ in S])

# ---------------- exp: d in [0, 2^15): table path exactly as FX.step ----------------
def exp_ref(d):
    x2 = int(d) * fx.L2E; sh = c.FS + c.L2E
    nn = x2 >> sh; f = x2 & ((1 << sh) - 1); fb = sh - c.EX_T; idx = f >> fb; low = f & ((1 << fb) - 1)
    t0 = int(fx.EX_L[idx]); t1 = int(fx.EX_L[idx + 1]); e0 = t0 - rshr((t0 - t1) * low, fb)
    return 0 if nn > c.EX_O + 1 else int(rshr_v(np.int64(e0), np.int64(nn)))
D = sorted({0, 1, 2, 3, 255, 256, 257, 511, 2047, 2048, 4095, 32767, 32766, 16384, 8192, 1000})
D += [int(v) for v in rng.integers(0, 1 << 15, 80)] + [int(2 ** rng.uniform(0, 15)) - 1 for _ in range(60)]
D = [min(max(d, 0), (1 << 15) - 1) for d in D]
w('exp.txt', ['%d %d' % (d, exp_ref(d)) for d in D])

# ---------------- squared ReLU (FX.step: u = max(u,0); u2 = rec(rshr(u*u, 2FU-FU2), U2W)) ----------------
U = [-(1 << 16), (1 << 16) - 1, -1, 0, 1, 2, 63, 64, 90, 91, 362, 363, 511, 512, 513, 32767, 32768, 46340, 46341, 65535, 65534, -65535, -2, -300]
U += [int(v) for v in rng.integers(-(1 << 16), 1 << 16, 80)] + [int(2 ** rng.uniform(0, 16)) for _ in range(40)]
U = [min(max(u, -(1 << 16)), (1 << 16) - 1) for u in U]
def relu_ref(u):
    u = max(u, 0); v = rshr(u * u, 2 * c.FU - c.FU2); lim = (1 << (c.U2W - 1)) - 1
    return int(min(max(v, -lim - 1), lim))
w('relu.txt', ['%d %d' % (u, relu_ref(u)) for u in U])

# ---------------- rope: positions x heads through FX.rope ----------------
def rope_vec(t, a):
    fx.t = t; return fx.rope(a.astype(np.int64))
lines = []; lim = 1 << (c.QKW - 1)
def rvec(kind):
    if kind == 'rand': return rng.integers(-3000, 3000, (8, 40))
    if kind == 'wide': return rng.integers(-lim, lim, (8, 40))
    if kind == 'ends': return rng.choice([-lim, lim - 1, 0, 1, -1], (8, 40))
for t, kind in [(0, 'rand'), (1, 'ends'), (2, 'wide'), (17, 'rand'), (255, 'ends'), (254, 'wide'), (128, 'rand'), (37, 'ends')]:
    a = rvec(kind); o = rope_vec(t, a)
    for h in range(2):
        for j in range(20):
            lines.append('%d %d %d %d %d %d' % (t, j, a[h, j], a[h, j + 20], o[h, j], o[h, j + 20]))
w('rope.txt', lines)

# ---------------- RMSNorm: fx.rms(x, fin, wname, tag, outW) ----------------
KINDS = {'attn': ('blocks.0.attn_norm.weight', 'attn_norm', 320, c.FR, 19), 'subln': ('blocks.0.subln.weight', 'subln', 320, c.FY, 16),
         'ffn_subln': ('blocks.0.ffn_subln.weight', 'ffn_subln', 1280, c.FU2, 19)}
lines = []
for kind, (wname, nk, Dm, fin, inW) in KINDS.items():
    wq = fx.WM[wname]; assert len(wq) == Dm
    lines.append('kind %s %d %d %d' % (kind, Dm, inW, fin)); lines.append('w ' + ints(wq))
    lo, hi = -(1 << (inW - 1)), (1 << (inW - 1)) - 1
    cases = []
    cases.append(('rand', np.rint(rng.normal(0, 600 if inW == 16 else 1500, Dm)).astype(np.int64)))
    cases.append(('ends', rng.choice([lo, hi, 0, 1, -1], Dm).astype(np.int64)))
    if kind != 'ffn_subln':
        cases.append(('allneg', np.full(Dm, lo, np.int64)))
        cases.append(('zero', np.zeros(Dm, np.int64)))
        cases.append(('tiny', rng.integers(-2, 3, Dm).astype(np.int64)))
        cases.append(('onehot', np.eye(Dm, dtype=np.int64)[int(rng.integers(0, Dm))] * hi))
    else:
        cases.append(('allmax', np.full(Dm, hi, np.int64)))
        cases.append(('sparse', (rng.random(Dm) < 0.1) * rng.integers(0, 40000, Dm)))
    for nm, x in cases:
        x = np.clip(x, lo, hi).astype(np.int64)
        eps = int(round(1e-6 * Dm * (1 << (2 * fin))))
        y = fx.rms(x.copy(), fin, wname, 'g_' + kind, c.HW)
        lines.append('case %s %d' % (nm, eps)); lines.append('x ' + ints(x)); lines.append('y ' + ints(y))
w('rms.txt', lines)

# ---------------- softmax + PV for one head (the lines of FX.step after the score register) ----------------
def softmax_ref(sc, va, vq):
    T = len(sc); sc = np.asarray(sc, np.int64)[None, :]; Va = np.asarray(va, np.int64)[None, :]; Vq = np.asarray(vq, np.int64)[None]
    dd = sc.max(-1, keepdims=True) - sc
    x2 = dd * fx.L2E; sh = c.FS + c.L2E
    nn_ = x2 >> sh; f = x2 & ((1 << sh) - 1); fb = sh - c.EX_T; idx = f >> fb; low = f & ((1 << fb) - 1)
    t0 = fx.EX_L[idx]; t1 = fx.EX_L[idx + 1]; e0 = t0 - rshr((t0 - t1) * low, fb)
    e = np.where(nn_ > c.EX_O + 1, 0, rshr_v(e0, nn_))
    Z = e.sum(-1); ww = rshr(e * Va, c.WS)
    accv = ww @ np.asarray(vq, np.int64)
    r, n = fx.recip(int(Z[0]))
    t1_ = rshr(accv[0] * r, c.RC_O)
    y = rshr(t1_ * fx.CV, 20 + n + c.FQ - c.WS - c.FY)
    lim = 1 << (c.YW - 1)
    return np.clip(y, -lim, lim - 1), int(Z[0])
lines = []
sl = 1 << (c.SW - 1)
def mk(name, T, HDm, scores, vamax=1 << 14):
    sc = np.clip(scores, -sl, sl - 1).astype(np.int64)
    va = rng.integers(1, vamax + 1, T).astype(np.int64)
    vq = rng.integers(-128, 128, (T, HDm)).astype(np.int64)
    y, Z = softmax_ref(sc, va, vq)
    lines.append('case %s %d %d' % (name, T, HDm)); lines.append('s ' + ints(sc)); lines.append('a ' + ints(va))
    lines.append('v ' + ints(vq.reshape(-1))); lines.append('y ' + ints(y))
mk('single', 1, 40, np.array([123]))
mk('pair', 2, 40, np.array([-5000, 4000]))
mk('rand24', 24, 40, rng.integers(-3000, 3000, 24))
mk('wide33', 33, 40, rng.integers(-sl, sl, 33))
mk('endpoints', 8, 40, np.array([-sl, sl - 1, -sl, sl - 1, 0, -1, 1, sl - 1]))
mk('equal', 16, 40, np.full(16, 777))
mk('maxva', 12, 40, rng.integers(-200, 200, 12), vamax=1 << 14)
mk('t256', 256, 2, rng.integers(-1500, 1500, 256))
mk('t256flat', 256, 2, np.zeros(256, np.int64))
w('softmax.txt', lines)
print('files:', {f: os.path.getsize(os.path.join(OUT, f)) for f in sorted(os.listdir(OUT))}, 'total', sum(os.path.getsize(os.path.join(OUT, f)) for f in os.listdir(OUT)))
