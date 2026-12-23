"""Check: float64-BLAS matmul path == pure int64 matmul path (bit-identical logits), 40 tokens, default and recommended cfg."""
import sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import numpy as np
from fref import *; from fxref import *
W, H = parse(sys.argv[1] + '/model_packed.bin'); ids = torch_ids(os.path.join(os.path.dirname(os.path.abspath(__file__)), '../evidence/tiecheck_torch2.11.txt'))[1]
seq = (ids[1] + ids[2])[:int(os.environ.get('VERIFY_EXACT_TOKENS', '40'))]
class FXi(FX):
    def mm(s, key, v): return s.WN[key].astype(np.int64) @ v.astype(np.int64) + int(os.environ.get('VERIFY_EXACT_PERTURB', '0'))   # PERTURB only for the negative control
ok = True
for nm, c in (('default', Cfg()), ('rec', rec_cfg())):
    a, b = FX(W, H, c), FXi(W, H, c); same = all(np.array_equal(a.step(t), b.step(t)) for t in seq)
    print(nm, 'bit-identical logits over', len(seq), 'tokens:', same); ok = ok and same
if not ok: print('verify_exact: MISMATCH', file=sys.stderr); sys.exit(1)
