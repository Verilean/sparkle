"""Build an fxref.FX instance WITHOUT model weights: synthetic seeded ternary embedding and synthetic seeded norm weights
with the shapes and value ranges (scalars only) of the real model's quantised norm weights wq = round(w*sqrt(D)*2^WF)."""
import sys, os
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'fixedpoint'))
import math
import numpy as np
from fxref import FX, rec_cfg, Cfg

# (min, max, mean, std) of wq per norm kind, as scalars read from the real model (value ranges only; no weights).
NORM_RANGE = {'attn_norm': (59291, 74849, 66862, 2367), 'subln': (45973, 101587, 64601, 6492),
              'ffn_norm': (50409, 75758, 63907, 3218), 'ffn_subln': (71995, 169793, 130647, 6980),
              'final_norm': (92736, 116323, 105418, 3779)}
NORM_LEN = {'attn_norm': 320, 'subln': 320, 'ffn_norm': 320, 'ffn_subln': 1280, 'final_norm': 320}

def synth_norm(kind, seed):
    lo, hi, mu, sd = NORM_RANGE[kind]
    r = np.random.default_rng(seed)
    return np.clip(np.rint(r.normal(mu, sd, NORM_LEN[kind])), lo, hi).astype(np.int64)

def build_fx(cfg: Cfg, seed=1):
    r = np.random.default_rng(seed)
    D = 320; WF = cfg.WF
    W = {'embed.weight': (r.integers(-1, 2, (8, D)).astype(np.int8), 0.05)}
    for kind in NORM_RANGE:
        wq = synth_norm(kind, seed * 1000 + len(kind))
        w = wq.astype(np.float64) / (math.sqrt(len(wq)) * (1 << WF))
        name = 'final_norm.weight' if kind == 'final_norm' else 'blocks.0.%s.weight' % kind
        W[name] = w
    H = {'config': {'d': D, 'n_head': 8, 'n_layer': 1}}
    fx = FX(W, H, cfg)
    for kind in NORM_RANGE:   # the float round trip must reproduce the integers
        name = 'final_norm.weight' if kind == 'final_norm' else 'blocks.0.%s.weight' % kind
        assert (fx.WM[name] == synth_norm(kind, seed * 1000 + len(kind))).all(), kind
    return fx
