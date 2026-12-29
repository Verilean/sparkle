"""LOCAL ONLY (not CI, nothing it writes is committed): the fxref reference of the REAL model for the SDRAM-path simulation.
usage: python3 -I real_golden.py MODEL_PACKED_BIN OUT_DIR [--ids i0 i1 ...] [--steps N]
Runs `fxref.FX.step` (rec_cfg formats) on the pinned model for N steps (prompt ids, then greedy generation) and writes, in the format of
`../layerseq/gen_golden.py`, OUT_DIR/meta.txt (PROMPT, STEPS, TOKENS_IN, TOKENS_OUT) and OUT_DIR/trace.txt (per token: the output of every
layer (tag 23), the logits (25) and the token (26), as segments with hash and full values).  Also prints the sha256 of the logits per token.
"""
import sys, os, hashlib
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, '..', 'fixedpoint')); sys.path.insert(0, os.path.join(HERE, '..', 'memmap'))
import numpy as np
from fref import parse
from fxref import FX, rec_cfg

def hashrec(h, idx, val): return (h * 1000003 + idx * 4294967296 + (val & 0xFFFFFFFF) + 1) % ((1 << 61) - 1)

def main():
    a = sys.argv[1:]
    model, out = a[0], a[1]
    ids = [1]; steps = 1
    if '--ids' in a:
        i = a.index('--ids') + 1; ids = []
        while i < len(a) and not a[i].startswith('--'): ids.append(int(a[i])); i += 1
    if '--steps' in a: steps = int(a[a.index('--steps') + 1])
    os.makedirs(out, exist_ok=True)
    W, H = parse(model); c = rec_cfg(); fx = FX(W, H, c)
    seg = []; tin = []; tout = []; lh = []
    for s in range(steps):
        tok = ids[s] if s < len(ids) else tout[-1]
        tin.append(tok)
        coll = [[] for _ in range(fx.L)]
        lg = fx.step(tok, collect=coll)
        tk = int(np.argmax(lg)); tout.append(tk)
        def emit(layer, tag, vals, full=True):
            h = 0
            for i, v in enumerate(vals): h = hashrec(h, i, int(v))
            seg.append('S %d %d %d %d %d %d' % (s, layer, tag, len(vals), h, 1 if full else 0))
            if full: seg.extend('%d %d' % (i, int(v)) for i, v in enumerate(vals))
        for l in range(fx.L): emit(l, 23, coll[l][0])
        emit(fx.L, 25, lg); emit(fx.L, 26, [tk])
        lh.append(hashlib.sha256(np.asarray(lg, dtype='<i8').tobytes()).hexdigest())
        print('step', s, 'token in', tok, 'out', tk, 'logits sha256(int64 LE)', lh[-1], flush=True)
    assert not fx.sat, fx.sat
    open(os.path.join(out, 'trace.txt'), 'w').write('\n'.join(seg) + '\n')
    open(os.path.join(out, 'meta.txt'), 'w').write('\n'.join(['PROMPT ' + ' '.join(map(str, ids)), 'STEPS %d' % steps,
        'TOKENS_IN ' + ' '.join(map(str, tin)), 'TOKENS_OUT ' + ' '.join(map(str, tout)), 'LOGITS_SHA256 ' + ' '.join(lh)]) + '\n')
main()
