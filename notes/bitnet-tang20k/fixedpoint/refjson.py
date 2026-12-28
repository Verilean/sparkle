"""Sanity: the 8-token reference.json case (last-position logits) for float numpy ref and fixed-point ref. usage: refjson.py INPUT_DIR"""
import sys, os, json
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import numpy as np
from fref import *; from fxref import *
I = sys.argv[1]; W, H = parse(I + '/model_packed.bin'); R = json.load(open(I + '/dl/model/reference.json'))
ids = R['input_ids']; ref = np.array(R['logits_last'], np.float64)
f = Float(W, H)
for t in ids: lf = f.step(t).astype(np.float64)
print('reference.json ids', ids)
print('float numpy vs reference.json: max|d| %.2e relL2 %.2e argmax %d/%d' % (np.abs(lf - ref).max(), np.linalg.norm(lf - ref) / np.linalg.norm(ref), lf.argmax(), ref.argmax()))
for nm, c in (('default', Cfg()), ('rec', rec_cfg())):
    x = FX(W, H, c)
    for t in ids: l = x.step(t).astype(np.float64) / 2.0 ** c.FL
    print('fixed %-7s vs reference.json: max|d| %.2e relL2 %.2e argmax %d/%d' % (nm, np.abs(l - ref).max(), np.linalg.norm(l - ref) / np.linalg.norm(ref), l.argmax(), ref.argmax()))
