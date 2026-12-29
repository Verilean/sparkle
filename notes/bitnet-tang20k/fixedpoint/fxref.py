"""Bit-exact fixed-point reference of the BitNet-b1.58 (d=320, 8 layers, 8 heads) network, numpy integers only.
Forward path = integer arithmetic only (int64 numpy / python int; matmul of int8 x ternary is done in float64 BLAS
purely for speed -- all operands and partial sums are integers < 2^53, so it is exact; asserted).
Floats appear ONLY offline, to build constant tables/multipliers: rsqrt, reciprocal, 2^-x, cos/sin tables, norm weights,
tensor scales -> integer constants.  Rounding everywhere: round-half-up = (x + 2^(n-1)) >> n (arithmetic shift).
"""
import math, numpy as np
from dataclasses import dataclass, asdict

@dataclass
class Cfg:
    # fractional bits of each activation format (value = int * 2^-F)
    FR: int = 16     # residual stream x
    FH: int = 14     # RMSNorm output = BitLinear input / head input
    FQ: int = 12     # q,k,v (and RoPE output)
    FU: int = 14     # FFN up output
    FU2: int = 14    # relu^2 output (input of ffn_subln)
    FY: int = 14     # attention output (input of subln)
    FS: int = 10     # attention score
    FL: int = 12     # logits
    ZB: int = 20     # normalised x/sqrt(sum x^2) (|z|<=1) inside RMSNorm
    WF: int = 12     # norm weight (times sqrt(D)) fraction bits
    # lookup tables: T = index bits, O = output fraction bits, interp = linear interpolation between entries
    RS_T: int = 6; RS_O: int = 16; RS_I: bool = True      # rsqrt, mantissa range [1,4)
    RC_T: int = 6; RC_O: int = 16; RC_I: bool = True      # reciprocal, mantissa [1,2)
    RC_EXACT: bool = False                                # True: exact integer division instead of reciprocal table (baseline)
    EX_T: int = 6; EX_O: int = 16; EX_I: bool = True      # 2^-f table, f in [0,1)
    L2E: int = 15    # log2(e) multiplier fraction bits in exp argument
    CB: int = 14     # RoPE cos/sin table fraction bits
    AB: int = 8      # BitLinear activation bits (qmax=127)
    QB: int = 8      # q bits for the score dot product
    KVB: int = 8     # K and V cache bits
    GB: int = 20     # score-scale multiplier extra bits
    WS: int = 12     # shift applied to e_t*a_v_t
    MAXPOS: int = 256
    # declared register widths (signed bits) -- saturation clamps to these
    XW: int = 24; HW: int = 22; QKW: int = 18; UW: int = 20; U2W: int = 24; YW: int = 20; SW: int = 20; LW: int = 24

def rec_cfg():
    """Recommended setting (see fixedpoint.md): narrower tables/fractions, register widths = observed + 1 guard bit."""
    return Cfg(EX_T=4, EX_O=12, RS_T=4, RS_O=12, RC_T=4, RC_O=12, FR=12, FH=10, FQ=10, FU=12, FU2=12, FY=12, FS=8, CB=12, ZB=16, GB=16,
               XW=19, HW=18, QKW=15, UW=17, U2W=19, YW=16, SW=15, LW=19)

def rshr(x, n):
    return x << (-n) if n <= 0 else (x + (1 << (n - 1))) >> n

def rshr_v(x, n):   # per-element shift counts (n >= 0 array)
    n = np.asarray(n, dtype=np.int64); n = np.minimum(n, 62)
    half = np.where(n > 0, np.left_shift(np.int64(1), np.maximum(n - 1, 0)), 0)
    return (x + half) >> n

def mant16(m):      # offline: positive real m -> (M, k) with M in [2^15, 2^16), m ~ M * 2^-k
    f, ex = math.frexp(m); M = int(round(f * 65536)); k = 16 - ex
    if M == 65536: M = 32768; k -= 1
    return M, k

def bits(v):        # signed width needed for integer magnitude v (v>=0)
    return int(v).bit_length() + 1

class FX:
    def __init__(s, W, H, cfg: Cfg):
        s.c = c = cfg; C = H['config']; s.D, s.NH, s.L = C['d'], C['n_head'], C['n_layer']; s.HD = s.D // s.NH
        s.half = s.HD // 2; s.qA = (1 << (c.AB - 1)) - 1; s.qQ = (1 << (c.QB - 1)) - 1; s.qK = (1 << (c.KVB - 1)) - 1
        s.stat = {}; s.sat = {}
        # ---- offline constant construction (float64 used here ONLY) ----
        T = c.RS_T; i = np.arange(3 * (1 << T) + 1); m = 1 + i / (1 << T)
        s.RS_L = np.round((1 << c.RS_O) / np.sqrt(m)).astype(np.int64)
        s.RS_M = np.round((1 << c.RS_O) / np.sqrt(1 + (np.arange(3 * (1 << T) + 1) + .5) / (1 << T))).astype(np.int64)
        T = c.RC_T; i = np.arange((1 << T) + 1)
        s.RC_L = np.round((1 << c.RC_O) / (1 + i / (1 << T))).astype(np.int64)
        s.RC_M = np.round((1 << c.RC_O) / (1 + (i + .5) / (1 << T))).astype(np.int64)
        T = c.EX_T; i = np.arange((1 << T) + 1)
        s.EX_L = np.round((1 << c.EX_O) * 2.0 ** (-i / (1 << T))).astype(np.int64)
        s.EX_M = np.round((1 << c.EX_O) * 2.0 ** (-(i + .5) / (1 << T))).astype(np.int64)
        s.L2E = int(round(math.log2(math.e) * (1 << c.L2E)))
        inv = 10000.0 ** (-np.arange(s.half) / s.half); ang = np.outer(np.arange(c.MAXPOS), inv)
        s.COS = np.round(np.cos(ang) * (1 << c.CB)).astype(np.int64); s.SIN = np.round(np.sin(ang) * (1 << c.CB)).astype(np.int64)
        s.CSB = 34; s.CS = int(round(s.CSB and (2.0 ** s.CSB) / (s.qQ * s.qK * math.sqrt(s.HD))))
        s.CV = int(round((1 << 20) / s.qK))
        s.WN = {}; s.WT = {}; s.WM = {}
        fo = dict(q=c.FQ, k=c.FQ, v=c.FQ, o=c.FR, up=c.FU, down=c.FR)
        for k_, v in W.items():
            if isinstance(v, tuple):
                st, sc = v; s.WT[k_] = np.ascontiguousarray(st.astype(np.float64)); kind = k_.split('.')[-2]
                if kind in fo: s.WM[k_] = mant16(float(sc) * 2.0 ** (fo[kind] - c.FH) / s.qA)
                s.WN[k_] = st
            elif 'norm' in k_ or 'subln' in k_:
                s.WM[k_] = np.round(v.astype(np.float64) * math.sqrt(len(v)) * (1 << c.WF)).astype(np.int64)
        st, sc = W['embed.weight']; s.EMB = st; s.EMBS = int(round(float(sc) * (1 << c.FR)))
        s.HEADM = mant16(float(sc) * 2.0 ** (c.FL - c.FH)); s.HEADW = s.WT['embed.weight']
        s.reset()
    def reset(s):
        c = s.c; s.t = 0; n = c.MAXPOS
        s.Kq = np.zeros((s.L, n, s.NH, s.HD), np.int64); s.Vq = np.zeros_like(s.Kq)
        s.Ka = np.zeros((s.L, n, s.NH), np.int64); s.Va = np.zeros_like(s.Ka)
    # ---- bookkeeping
    def rec(s, name, a, W_=None):
        m = int(np.abs(a).max()) if np.size(a) else 0
        o = s.stat.setdefault(name, 0); s.stat[name] = max(o, m)
        if W_ is not None:
            lim = (1 << (W_ - 1)) - 1
            if m > lim: s.sat[name] = s.sat.get(name, 0) + int((np.abs(a) > lim).sum())
            return np.clip(a, -lim - 1, lim)
        return a
    # ---- primitives
    def recip(s, a):        # a>=1 python int -> (r, n): 1/a ~ r * 2^-(RC_O+n)
        c = s.c; T = c.RC_T; n = a.bit_length() - 1
        if n >= T: mi = a >> (n - T); fb = n - T; low = a & ((1 << fb) - 1)
        else: mi = a << (T - n); fb = 0; low = 0
        i = mi - (1 << T)
        if c.RC_I:
            t0 = int(s.RC_L[i]); t1 = int(s.RC_L[i + 1]); r = t0 - rshr((t0 - t1) * low, fb) if fb else t0
        else: r = int(s.RC_M[i])
        return r, n
    def rsqrt(s, ss):       # ss>=1 python int -> (r, e2): 1/sqrt(ss) ~ r * 2^-(RS_O + e2)
        c = s.c; T = c.RS_T; n = ss.bit_length() - 1; e = n & ~1
        if e >= T: mi = ss >> (e - T); fb = e - T; low = ss & ((1 << fb) - 1)
        else: mi = ss << (T - e); fb = 0; low = 0
        i = mi - (1 << T)
        if c.RS_I:
            t0 = int(s.RS_L[i]); t1 = int(s.RS_L[i + 1]); r = t0 - rshr((t0 - t1) * low, fb) if fb else t0
        else: r = int(s.RS_M[i])
        return r, e // 2
    def rms(s, x, fin, wname, tag, outW):
        c = s.c; D = len(x); ss = int((x * x).sum()); s.rec('ss_' + tag, np.int64(ss))
        eps = int(round(1e-6 * D * (1 << (2 * fin)))); ss = ss + eps
        r, e2 = s.rsqrt(ss)
        z = rshr(x * r, c.RS_O + e2 - c.ZB); s.rec('z_' + tag, z)                 # |z| <= 2^ZB
        y = rshr(z * s.WM[wname], c.ZB + c.WF - c.FH)
        return s.rec('h_' + tag, y, outW)
    def mm(s, key, v):   # ternary x integer matrix-vector product; float64 BLAS is exact here (checked), verify_exact.py compares with int64
        a = np.rint(s.WT[key] @ v.astype(np.float64)); assert np.abs(a).max() < 2 ** 53; return a.astype(np.int64)
    def quantv(s, v, qmax):  # v int vector -> (int vector in +-qmax, a=absmax)
        a = max(int(np.abs(v).max()), 1)
        if s.c.RC_EXACT: q = (2 * v * qmax + a) // (2 * a)
        else: r, n = s.recip(a); q = rshr(v * qmax * r, s.c.RC_O + n)
        return np.clip(q, -qmax, qmax), a
    def blin(s, h, name, kind, outW):
        xq, a = s.quantv(h, s.qA)
        acc = s.mm(name, xq); s.rec('acc_' + kind, acc)
        M, k = s.WM[name]; P = acc * a; s.rec('pa_' + kind, P)
        out = rshr(P * M, k); s.rec('prod_' + kind, P * M)
        return s.rec('out_' + kind, out, outW)
    def rope(s, a):        # a (NH,HD) int Q FQ
        c = s.c; h2 = s.half; co, sn = s.COS[s.t], s.SIN[s.t]
        a1, a2 = a[:, :h2], a[:, h2:]
        o = np.concatenate([rshr(a1 * co - a2 * sn, c.CB), rshr(a2 * co + a1 * sn, c.CB)], -1)
        return s.rec('rope', o, c.QKW)
    def qh(s, a, qmax):    # per-head quantise (NH,HD)
        qs = []; As = []
        for h in range(s.NH):
            q, ah = s.quantv(a[h], qmax); qs.append(q); As.append(ah)
        return np.stack(qs), np.array(As, np.int64)
    def step(s, tok, collect=None):
        c = s.c; D, NH, HD, t = s.D, s.NH, s.HD, s.t; W = s.WM
        x = s.EMB[tok].astype(np.int64) * s.EMBS
        for l in range(s.L):
            p = f'blocks.{l}.'
            h = s.rms(x, c.FR, p + 'attn_norm.weight', 'attn', c.HW)
            q = s.blin(h, p + 'q.weight', 'q', c.QKW).reshape(NH, HD)
            k = s.blin(h, p + 'k.weight', 'k', c.QKW).reshape(NH, HD)
            v = s.blin(h, p + 'v.weight', 'v', c.QKW).reshape(NH, HD)
            q, k = s.rope(q), s.rope(k)
            kq, ka = s.qh(k, s.qK); vq, va = s.qh(v, s.qK); qq, aq = s.qh(q, s.qQ)
            s.Kq[l, t], s.Ka[l, t], s.Vq[l, t], s.Va[l, t] = kq, ka, vq, va
            Kq, Ka, Vq, Va = s.Kq[l, :t + 1], s.Ka[l, :t + 1], s.Vq[l, :t + 1], s.Va[l, :t + 1]
            acc = np.einsum('hd,thd->ht', qq, Kq); s.rec('acc_score', acc)
            g = rshr(aq[:, None] * Ka.T * s.CS, s.CSB - (c.FS + c.GB - 2 * c.FQ)); s.rec('g', g)
            sc = rshr(acc * g, c.GB); sc = s.rec('score', sc, c.SW); s.rec('acc_g', acc * g)
            d = sc.max(-1, keepdims=True) - sc
            x2 = d * s.L2E; s.rec('exp_arg', x2); sh = c.FS + c.L2E
            nn_ = x2 >> sh; f = x2 & ((1 << sh) - 1); fb = sh - c.EX_T; idx = f >> fb; low = f & ((1 << fb) - 1)
            if c.EX_I:
                t0 = s.EX_L[idx]; t1 = s.EX_L[idx + 1]; e0 = t0 - rshr((t0 - t1) * low, fb)
            else: e0 = s.EX_M[idx]
            e = np.where(nn_ > c.EX_O + 1, 0, rshr_v(e0, nn_)); s.rec('e', e)
            Z = e.sum(-1); s.rec('Z', Z)
            w = rshr(e * Va.T, c.WS); s.rec('w_e_av', w)
            accv = np.einsum('ht,thd->hd', w, Vq); s.rec('acc_pv', accv)
            y = np.empty((NH, HD), np.int64)
            for hh in range(NH):
                r, n = s.recip(int(Z[hh])); t1_ = rshr(accv[hh] * r, c.RC_O); s.rec('pv_r', accv[hh] * r)
                s.rec('pv_cv', t1_ * s.CV)
                y[hh] = rshr(t1_ * s.CV, 20 + n + c.FQ - c.WS - c.FY)
            y = s.rec('attn_y', y.reshape(D), c.YW)
            hs = s.rms(y, c.FY, p + 'subln.weight', 'subln', c.HW)
            x = s.rec('x', x + s.blin(hs, p + 'o.weight', 'o', c.XW), c.XW)
            h = s.rms(x, c.FR, p + 'ffn_norm.weight', 'ffn', c.HW)
            u = s.blin(h, p + 'up.weight', 'up', c.UW); u = np.maximum(u, 0)
            u2 = s.rec('u2', rshr(u * u, 2 * c.FU - c.FU2), c.U2W)
            hd = s.rms(u2, c.FU2, p + 'ffn_subln.weight', 'ffn_subln', c.HW)
            x = s.rec('x', x + s.blin(hd, p + 'down.weight', 'down', c.XW), c.XW)
            if collect is not None: collect[l].append(x.copy())
        h = s.rms(x, c.FR, 'final_norm.weight', 'final', c.HW)
        acc = s.mm('embed.weight', h); s.rec('acc_head', acc); M, k = s.HEADM
        lg = s.rec('logit', rshr(acc * M, k), c.LW); s.rec('prod_head', acc * M)
        s.t += 1; return lg
