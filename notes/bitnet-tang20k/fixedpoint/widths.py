"""Worst-case (theory) vs observed signed bit widths of every intermediate, recommended cfg, plus endpoint control.
usage: widths.py INPUT_DIR [main.jsonl]
Magnitude bound of a w-bit register = 2^(w-1) (the negative endpoint -2^(w-1) is representable and FX.rec clamps to it)."""
import sys, os, json, math
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import numpy as np
from fref import parse; from fxref import *
I = sys.argv[1]; MJ = sys.argv[2] if len(sys.argv) > 2 else 'main.jsonl'
W, H = parse(I + '/model_packed.bin'); c = rec_cfg(); fx = FX(W, H, c); main = {json.loads(l)['name']: json.loads(l) for l in open(MJ)}
obs = main['rec@rec']['stat']; obs_d = main['default']['stat']; D, HD = fx.D, fx.HD
def nnz(kind):
    return max(int((np.abs(W[f'blocks.{l}.{kind}.weight'][0]) > 0).sum(1).max()) for l in range(fx.L))
nz = {k: nnz(k) for k in ('q', 'k', 'v', 'o', 'up', 'down')}; nz['head'] = int((np.abs(W['embed.weight'][0]) > 0).sum(1).max())
mx = lambda w: 1 << (w - 1)      # magnitude of the negative endpoint -2^(w-1), which FX.rec allows
xm, hm, qm, um, u2m, ym, sm = mx(c.XW), mx(c.HW), mx(c.QKW), mx(c.UW), mx(c.U2W), mx(c.YW), mx(c.SW)
M16 = 65535; cs_sh = fx.CSB - (c.FS + c.GB - 2 * c.FQ)
gmax = rshr(qm * qm * fx.CS, cs_sh); accs = HD * fx.qQ * fx.qK; T = c.MAXPOS; emax = 1 << c.EX_O; wmax = rshr(emax * qm, c.WS)
accpv = T * wmax * fx.qK
rows = [
 ('acc_q', 'ternary dot q (K=320)', 127 * 320, 127 * nz['q']), ('acc_k', 'ternary dot k', 127 * 320, 127 * nz['k']), ('acc_v', 'ternary dot v', 127 * 320, 127 * nz['v']),
 ('acc_o', 'ternary dot o', 127 * 320, 127 * nz['o']), ('acc_up', 'ternary dot up', 127 * 320, 127 * nz['up']), ('acc_down', 'ternary dot down (K=1280)', 127 * 1280, 127 * nz['down']),
 ('acc_head', 'head dot, h register x ternary (K=320)', hm * 320, hm * nz['head']),
 ('ss_attn', 'sum x^2 (attn_norm, input = residual reg)', D * xm * xm, None), ('ss_ffn', 'sum x^2 (ffn_norm)', D * xm * xm, None), ('ss_final', 'sum x^2 (final_norm)', D * xm * xm, None),
 ('ss_subln', 'sum y^2 (subln, 320)', D * ym * ym, None), ('ss_ffn_subln', 'sum u2^2 (ffn_subln, 1280)', 1280 * u2m * u2m, None),
 ('z_attn', 'normalised z=x/sqrt(sum x^2), |z|<=1', 1 << c.ZB, None), ('z_ffn_subln', 'idem 1280', 1 << c.ZB, None),
 ('pa_q', 'acc*a (dequant stage A)', 127 * 320 * hm, None), ('pa_down', 'acc*a, K=1280', 127 * 1280 * hm, None),
 ('prod_q', 'acc*a*M (stage B, M<2^16)', 127 * 320 * hm * M16, None), ('prod_down', 'acc*a*M, K=1280', 127 * 1280 * hm * M16, None),
 ('prod_head', 'head acc*M', hm * 320 * M16, None),
 ('rope', 'a1*cos-a2*sin >> CB (output)', 2 * qm, None),
 ('acc_score', 'q.k int dot (40 x 127 x 127)', accs, None), ('g', 'a_q*a_k*CS >> sh (score multiplier)', gmax, None), ('acc_g', 'acc_score*g', accs * gmax, None),
 ('score', 'score register', sm, None), ('exp_arg', 'd*log2e (Q FS+15)', 2 * sm * fx.L2E, None), ('e', 'exp table value (<=2^EX_O)', emax, None),
 ('Z', 'sum e over <=256 keys', T * emax, None), ('w_e_av', 'e*a_v >> WS', wmax, None), ('acc_pv', 'sum w*vq over <=256 keys', accpv, None),
 ('pv_r', 'acc_pv*r (reciprocal mantissa)', accpv * (1 << c.RC_O), None), ('pv_cv', '(acc_pv*r>>RC_O)*CV', accpv * fx.CV, None),
 ('attn_y', 'attention output register', ym, None), ('u2', 'relu^2 register', u2m, None), ('x', 'residual register', xm, None), ('logit', 'logit register', mx(c.LW), None),
]
print('Unified width table (signed bits). impl = recommended implementation width = theoretical worst case (never below it); "register" rows are the saturating registers of `rec` (clamp at the stated width, 0 hits measured).')
print('| signal | meaning | theory worst-case bits | tight (actual nnz) | observed bits (3 prompts, rec) | observed (default fmt, wider registers: not bounded by this theory) | impl width |\n|---|---|---|---|---|---|---|')
REG = {'x': c.XW, 'u2': c.U2W, 'attn_y': c.YW, 'score': c.SW, 'logit': c.LW}   # saturating registers: their width IS the declared register (range -2^(w-1)..2^(w-1)-1)
for k, m, th, tight in rows:
    o = bits(obs[k]) if k in obs else '-'; od = bits(obs_d[k]) if k in obs_d else '-'
    tb = REG.get(k, bits(th)); assert o == '-' or o <= tb, (k, o, tb)
    kind = 'saturating register (clamp)' if k in REG else ('adder output before the clamp to the %d-bit q/k register' % c.QKW if k == 'rope' else 'exact, no clamp')
    print(f'| {k} | {m} | {tb} | {bits(tight) if tight else "-"} | {o} | {od} | {tb} ({kind}) |')
print('\nSaturating registers of `rec` (clamp to -2^(w-1)..2^(w-1)-1; observed over 3 prompts, TF+FR passes; hits = saturation events in all rec@rec runs of main.jsonl):')
sat = main['rec@rec']['sat']; print('| register | width | observed bits | clamp hits |\n|---|---|---|---|')
for nm, w, key in (('x residual', c.XW, 'x'), ('h norm output', c.HW, ['h_attn', 'h_ffn', 'h_subln', 'h_ffn_subln', 'h_final']), ('q/k/v', c.QKW, ['out_q', 'out_k', 'out_v', 'rope']), ('up', c.UW, 'out_up'),
                   ('u2', c.U2W, 'u2'), ('y attn out', c.YW, 'attn_y'), ('score', c.SW, 'score'), ('logit', c.LW, 'logit')):
    ks = key if isinstance(key, list) else [key]; ob = max(bits(obs[q]) for q in ks if q in obs); print(f'| {nm} | {w} | {ob} | {sum(sat.get(q, 0) for q in ks) if sat else 0} |')
print('total clamp hits (all registers):', sum(sat.values()))
print('\nnnz per row (max over layers):', nz, ' CS', fx.CS, 'CV', fx.CV, 'score shift', cs_sh)
tab = lambda n: n
print('table sizes: rsqrt', 3 * (1 << c.RS_T) + 1, 'x', c.RS_O + 1, 'bit; recip', (1 << c.RC_T) + 1, 'x', c.RC_O + 1, 'bit; exp', (1 << c.EX_T) + 1, 'x', c.EX_O + 1, 'bit; rope', c.MAXPOS, 'x', fx.half, 'x 2 x', c.CB + 2, 'bit')
M = [fx.WM[k] for k in fx.WM if k.endswith('.weight') and isinstance(fx.WM[k], tuple)]
print('dequant mantissas M: min', min(m for m, _ in M), 'max', max(m for m, _ in M), '(16 bit), shift k range', min(k for _, k in M), max(k for _, k in M))
ws = [v for k, v in fx.WM.items() if not isinstance(v, tuple)]; print('norm weight w*sqrt(D)*2^WF: max', max(int(v.max()) for v in ws), 'bits', bits(max(int(v.max()) for v in ws)))

# ---- endpoint control: extreme inputs (incl. -2^(w-1)) through the exact implementation formulas; results must stay within the stated bounds
print('\nEndpoint control (extreme values through the implementation formulas; "ok" = |result| <= theory bound):')
th = {k: t for k, _, t, _ in rows}; bad = 0
def chk(name, val, key):
    global bad; ok = abs(int(val)) <= th[key]; bad += (not ok)
    print(f'  {name}: |value| {abs(int(val))} (bits {bits(abs(int(val)))}) <= theory {th[key]} (bits {bits(th[key])}): {"ok" if ok else "FAIL"}')
f2 = FX(W, H, c)
for tag, key in (('attn', 'ss_attn'), ('final', 'ss_final')):                                  # x = -2^(XW-1) everywhere
    f2.stat = {}; f2.rms(np.full(D, -mx(c.XW), np.int64), c.FR, 'blocks.0.attn_norm.weight' if tag == 'attn' else 'final_norm.weight', tag, c.HW)
    chk(f'sum x^2, x=-2^{c.XW-1}', f2.stat['ss_' + tag], key); chk('z', f2.stat['z_' + tag], 'z_attn')
f2.stat = {}; f2.rms(np.full(D, -mx(c.YW), np.int64), c.FY, 'blocks.0.subln.weight', 'subln', c.HW); chk('sum y^2 (subln)', f2.stat['ss_subln'], 'ss_subln')
f2.stat = {}; f2.rms(np.full(1280, -mx(c.U2W), np.int64), c.FU2, 'blocks.0.ffn_subln.weight', 'ffn_subln', c.HW); chk('sum u2^2 (ffn_subln)', f2.stat['ss_ffn_subln'], 'ss_ffn_subln'); chk('z (1280)', f2.stat['z_ffn_subln'], 'z_ffn_subln')
for kind, key, n in (('q', 'acc_q', 320), ('k', 'acc_k', 320), ('v', 'acc_v', 320), ('o', 'acc_o', 320), ('up', 'acc_up', 320), ('down', 'acc_down', 1280)):
    best = None                                                          # row with most non-zeros, h = -2^(HW-1) * sign(weight row): xq = -127*sign -> acc = +-127*nnz
    for l in range(fx.L):
        Wt = fx.WT[f'blocks.{l}.{kind}.weight']; r = int(np.abs(Wt).sum(1).argmax()); nzr = int(np.abs(Wt[r]).sum())
        if best is None or nzr > best[0]: best = (nzr, l, r)
    nzr, l, r = best; Wt = fx.WT[f'blocks.{l}.{kind}.weight']; hv = (-mx(c.HW) * np.sign(Wt[r])).astype(np.int64); hv[hv == 0] = mx(c.HW)
    f2.stat = {}; f2.blin(hv, f'blocks.{l}.{kind}.weight', kind, 40)
    chk(f'acc_{kind} (row nnz {nzr}, h=-2^{c.HW-1}*sign)', f2.stat['acc_' + kind], key)
    chk(f'acc*a_{kind}', f2.stat['pa_' + kind], 'pa_down' if n == 1280 else 'pa_q'); chk(f'acc*a*M_{kind}', f2.stat['prod_' + kind], 'prod_down' if n == 1280 else 'prod_q')
hv = (-mx(c.HW) * np.sign(fx.WT['embed.weight'][int(np.abs(fx.WT['embed.weight']).sum(1).argmax())])).astype(np.int64)
f2.stat = {}; acc = np.abs(fx.WT['embed.weight'] @ hv.astype(np.float64)).max(); chk('acc_head (h=-2^17*sign(row))', acc, 'acc_head'); chk('acc_head*M (M=65535)', int(acc) * 65535, 'prod_head')
qq = 127; chk('acc_score (40 x 127 x 127)', HD * qq * qq, 'acc_score')
aqk = mx(c.QKW); gv = rshr(aqk * aqk * fx.CS, cs_sh); chk('g (aq=ak=-2^14)', gv, 'g'); chk('acc_score*g', HD * qq * qq * gv, 'acc_g')
chk('score (clamp endpoint -2^14)', mx(c.SW), 'score'); chk('exp_arg (d=2^15-1)', (2 * mx(c.SW) - 1) * fx.L2E, 'exp_arg')
chk('e (table max)', int(fx.EX_L.max()), 'e'); chk('Z = 256 x 2^EX_O', T * (1 << c.EX_O), 'Z')
wv = rshr((1 << c.EX_O) * aqk, c.WS); chk('w=e*a_v>>WS (a_v=-2^14)', wv, 'w_e_av'); ap = T * wv * 127; chk('acc_pv', ap, 'acc_pv')
chk('acc_pv*r', ap * (1 << c.RC_O), 'pv_r'); chk('(acc_pv*r>>RC_O)*CV', ap * fx.CV, 'pv_cv')
ro = rshr(aqk * (1 << c.CB) + aqk * (1 << c.CB), c.CB); chk('rope a1*cos-a2*sin (a1=a2=-2^14, cos=-sin... extreme)', ro, 'rope')
print('endpoint control:', 'ALL WITHIN BOUNDS' if not bad else f'{bad} FAIL'); sys.exit(1 if bad else 0)
