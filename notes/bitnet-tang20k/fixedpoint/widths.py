"""Worst-case (theory) vs observed signed bit widths of every intermediate, recommended cfg. usage: widths.py INPUT_DIR [main.jsonl]"""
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
mx = lambda w: (1 << (w - 1)) - 1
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
print('| signal | meaning | theory worst-case bits | tight bound (actual weight nnz) | observed bits (recommended) | observed bits (default fmt) |\n|---|---|---|---|---|---|')
for k, m, th, tight in rows:
    o = bits(obs[k]) if k in obs else '-'; od = bits(obs_d[k]) if k in obs_d else '-'
    print(f'| {k} | {m} | {bits(th)} | {bits(tight) if tight else "-"} | {o} | {od} |')
print('\nnnz per row (max over layers):', nz, ' CS', fx.CS, 'CV', fx.CV, 'score shift', cs_sh)
tab = lambda n: n
print('table sizes: rsqrt', 3 * (1 << c.RS_T) + 1, 'x', c.RS_O + 1, 'bit; recip', (1 << c.RC_T) + 1, 'x', c.RC_O + 1, 'bit; exp', (1 << c.EX_T) + 1, 'x', c.EX_O + 1, 'bit; rope', c.MAXPOS, 'x', fx.half, 'x 2 x', c.CB + 2, 'bit')
M = [fx.WM[k] for k in fx.WM if k.endswith('.weight') and isinstance(fx.WM[k], tuple)]
print('dequant mantissas M: min', min(m for m, _ in M), 'max', max(m for m, _ in M), '(16 bit), shift k range', min(k for _, k in M), max(k for _, k in M))
ws = [v for k, v in fx.WM.items() if not isinstance(v, tuple)]; print('norm weight w*sqrt(D)*2^WF: max', max(int(v.max()) for v in ws), 'bits', bits(max(int(v.max()) for v in ws)))
