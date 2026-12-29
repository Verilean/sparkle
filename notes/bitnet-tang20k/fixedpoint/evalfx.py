"""Evaluate fxref.FX configs against the numpy fp32 float reference (fref.Float; torch not used) on the 3 prompts.
usage: evalfx.py INPUT_DIR TIECHECK_TXT CACHE_NPZ OUT_JSONL NAME:key=val,key=val ...   (NAME:  alone = default config)
Teacher-forced sequence = prompt + torch greedy ids (from the committed torch-2.11 tie-check log), 128 generated tokens."""
import sys, json, os, hashlib, platform
for _v in ('OPENBLAS_NUM_THREADS','OMP_NUM_THREADS','MKL_NUM_THREADS'): os.environ[_v]='1'
import numpy as np
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import multiprocessing as mp
from dataclasses import asdict
from fref import *; from fxref import *
I, TIE, CACHE, OUT = sys.argv[1:5]; SPECS = sys.argv[5:]
N = 128
def mkcfg(spec):
    name, _, kv = spec.partition(':'); c = rec_cfg() if '@rec' in name else Cfg()
    for p in filter(None, kv.split(',')):
        k, v = p.split('='); cur = getattr(c, k); setattr(c, k, (v == '1' or v == 'True') if isinstance(cur, bool) else int(v))
    return name, c
_FP = None
def fingerprint():
    """Inputs the float cache depends on: model, tie-check log, float reference + parser code, fixed-point code, numpy and python versions."""
    global _FP
    if _FP is None:
        h = lambda p: hashlib.sha256(open(p, 'rb').read()).hexdigest(); d = os.path.dirname(os.path.abspath(__file__))
        _FP = json.dumps(dict(model=h(I + '/model_packed.bin'), tiecheck=h(TIE), fref=h(os.path.join(d, 'fref.py')), fxref=h(os.path.join(d, 'fxref.py')),
                              numpy=np.__version__, python=platform.python_version(), N=N), sort_keys=True)
    return _FP
def float_cache():
    if os.path.exists(CACHE):
        R = dict(np.load(CACHE, allow_pickle=True)); got = str(R['fingerprint']) if 'fingerprint' in R else None
        if got == fingerprint(): return R
        msg = f'float cache {CACHE} fingerprint mismatch (stale or foreign): cache={got} current={fingerprint()}'
        if os.environ.get('FX_CACHE_STRICT') == '1': print('evalfx: REFUSED: ' + msg, file=sys.stderr); sys.exit(2)
        print('evalfx: ' + msg + ' -> recomputing', file=sys.stderr, flush=True)
    W, H = parse(I + '/model_packed.bin'); R = {}; P = {}
    for pi, (name, ids, gen) in enumerate(torch_ids(TIE)):
        seq = ids + gen; f = Float(W, H, P); col = [[] for _ in range(f.L)]
        lg = np.stack([f.step(t, col) for t in seq]); R[f'lg{pi}'] = lg; R[f'col{pi}'] = np.stack([np.stack(c) for c in col])
        f = Float(W, H)
        for t in ids[:-1]: f.step(t)
        cur = ids[-1]; fr = []
        for _ in range(N): cur = int(f.step(cur).argmax()); fr.append(cur)
        R[f'fr{pi}'] = np.array(fr)
    R['probe'] = np.array(json.dumps(P)); R['fingerprint'] = np.array(fingerprint()); tmp = CACHE + f'.{os.getpid()}.tmp.npz'; np.savez(tmp, **R); os.replace(tmp, CACHE); return R
_W = None
def work(a):
    global _W
    (name, cfg), pi = a
    if _W is None: _W = parse(I + '/model_packed.bin')
    W, H = _W; R = float_cache(); _, ids, gen = torch_ids(TIE)[pi]; seq = ids + gen; n = len(seq); g0 = len(ids) - 1
    fx = FX(W, H, cfg); col = [[] for _ in range(fx.L)]
    lg = np.stack([fx.step(t, col) for t in seq]).astype(np.float64) / 2.0 ** cfg.FL
    lf = R[f'lg{pi}'].astype(np.float64); cf = R[f'col{pi}'].astype(np.float64)
    layers = [float(np.linalg.norm(np.stack(col[l]) / 2.0 ** cfg.FR - cf[l]) / np.linalg.norm(cf[l])) for l in range(fx.L)]
    d = lg - lf; top_f = lf.argmax(-1); top_x = lg.argmax(-1); tt = np.array(seq)
    gs = slice(g0, n - 1)
    r = dict(name=name, prompt=pi, layers=layers, logit_maxabs=float(np.abs(d).max()), logit_meanabs=float(np.abs(d).mean()),
             logit_rel=float(np.linalg.norm(d) / np.linalg.norm(lf)),
             tf_vs_float=int((top_x[gs] == top_f[gs]).sum()), tf_vs_torch=int((top_x[gs] == tt[g0 + 1:n]).sum()), tf_total=n - 1 - g0,
             float_vs_torch=int((top_f[gs] == tt[g0 + 1:n]).sum()))
    # tf mismatches with float top-1/top-2 gap
    mm = []
    for j in range(g0, n - 1):
        if top_x[j] != top_f[j]:
            s2 = np.sort(lf[j])[::-1]; mm.append((j - g0, float(s2[0] - s2[1])))
    r['tf_miss_gaps'] = mm
    st1, sat1 = dict(fx.stat), dict(fx.sat)
    fx2 = FX(W, H, cfg)
    for t in ids[:-1]: fx2.step(t)
    cur = ids[-1]; fr = []
    for _ in range(N): cur = int(fx2.step(cur).argmax()); fr.append(cur)
    fr = np.array(fr); ff = R[f'fr{pi}']; tg = np.array(gen)
    pre = lambda a, b: int(next((i for i in range(N) if a[i] != b[i]), N))
    r['fr_prefix_vs_float'] = pre(fr, ff); r['fr_prefix_vs_torch'] = pre(fr, tg); r['float_fr_prefix_vs_torch'] = pre(ff, tg)
    r['stat'] = {k: max(st1.get(k, 0), fx2.stat.get(k, 0)) for k in set(st1) | set(fx2.stat)}
    r['sat'] = {k: sat1.get(k, 0) + fx2.sat.get(k, 0) for k in set(sat1) | set(fx2.sat)}
    r['cfg'] = asdict(cfg); return r
if __name__ == '__main__':
    float_cache()
    if not SPECS: print('evalfx: float cache valid (fingerprint ok), no configs requested'); sys.exit(0)
    cfgs = [mkcfg(s) for s in SPECS]; jobs = [(c, pi) for c in cfgs for pi in range(3)]
    with mp.get_context('spawn').Pool(min(6, len(jobs))) as p: res = p.map(work, jobs, chunksize=1)
    with open(OUT, 'a') as f:
        for name, _ in cfgs:
            rs = [r for r in res if r['name'] == name]
            agg = dict(name=name, cfg=rs[0]['cfg'], prompts=rs,
                       layers=[float(np.sqrt(np.mean([r['layers'][l] ** 2 for r in rs]))) for l in range(8)],
                       logit_maxabs=max(r['logit_maxabs'] for r in rs), logit_rel=[r['logit_rel'] for r in rs],
                       tf_vs_float=sum(r['tf_vs_float'] for r in rs), tf_vs_torch=sum(r['tf_vs_torch'] for r in rs), tf_total=sum(r['tf_total'] for r in rs),
                       float_vs_torch=sum(r['float_vs_torch'] for r in rs),
                       fr_vs_float=[r['fr_prefix_vs_float'] for r in rs], fr_vs_torch=[r['fr_prefix_vs_torch'] for r in rs],
                       stat={k: max(r['stat'].get(k, 0) for r in rs) for k in rs[0]['stat']}, sat={k: sum(r['sat'].get(k, 0) for r in rs) for k in set().union(*[r['sat'] for r in rs])})
            f.write(json.dumps(agg) + '\n')
            print(f"{name}: logit max|d| {agg['logit_maxabs']:.4f} relL2 {[round(x,5) for x in agg['logit_rel']]} TF float {agg['tf_vs_float']}/{agg['tf_total']} torch {agg['tf_vs_torch']} "
                  f"FR float {agg['fr_vs_float']} torch {agg['fr_vs_torch']} sat {agg['sat']}", flush=True)
