"""Golden vectors for the tiled ternary linear engine, produced with fxref.py (the bit-exact reference).
usage: python3 -I gen_golden.py INPUT_DIR OUT_DIR [full|synth]
'synth' (the committed golden): every ternary tensor of the model is replaced by a seeded random ternary matrix of the
same shape and zero fraction (numpy default_rng(SEED)), so the committed files hold no model weights; only the
per-tensor fp32 scales and norm vectors of the pinned model enter through the scale/shift arithmetic. The forward
and capture are unchanged. 'full' / default use the real weights (local evidence only, not committed).
Real weights of block 0 (q, up, down), real activations: tokens TOKS run through the recommended-setting fixed-point
model; the BitLinear calls of the LAST token in block 0 are captured (xq int8, a = absmax, expected output).
Per layer NAME it writes   NAME.meta  (text: N K a M k outW rows_in_file_note)
                           NAME.w     packed weights, little-endian u32 words, row-major (see packing below)
                           NAME.x     K int8 (the quantised input vector)
                           NAME.y     N little-endian int32 (expected output, already clamped to outW bits)
Packing: word j of row n holds weights k=16j..16j+15; weight k=16j+i sits in bits [2i+1:2i]; code 10=+1, 01=0, 00=-1.
Without 'full' only the first ROWS[name] rows of each layer are written (size limit of the committed golden)."""
import sys, os, struct
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'fixedpoint'))
import numpy as np
from fref import parse
import fxref
from fxref import FX, rec_cfg

TOKS = [1, 17, 500]
SEED = 20261222
ROWS = {'q': 320, 'up': 256, 'down': 64}          # rows kept in the committed (reduced) golden
KINDS = {'q': 'blocks.0.q.weight', 'up': 'blocks.0.up.weight', 'down': 'blocks.0.down.weight'}

def pack(Wt):                                      # Wt (N,K) int8 in {-1,0,1} -> uint32 words, row-major
    N, K = Wt.shape; assert K % 16 == 0
    code = np.where(Wt == 1, 2, np.where(Wt == 0, 1, 0)).astype(np.uint64).reshape(N, K // 16, 16)
    sh = (2 * np.arange(16)).astype(np.uint64)
    return (code << sh).sum(-1).astype(np.uint32).reshape(-1)

class Rec(FX):
    def blin(s, h, name, kind, outW):
        xq, a = s.quantv(h, s.qA); out = super().blin(h, name, kind, outW)
        s.cap = getattr(s, 'cap', {}); s.cap[name] = (xq.copy(), a, out.copy(), outW); return out

def main():
    I, O = sys.argv[1:3]; mode = sys.argv[3] if len(sys.argv) > 3 else ''; full = mode == 'full'
    W, H = parse(os.path.join(I, 'model_packed.bin'))
    if mode == 'synth':
        rng = np.random.default_rng(SEED)
        for key in sorted(W):
            if isinstance(W[key], tuple):
                Wt, sc = W[key]; z = float((Wt == 0).mean())
                r = rng.random(Wt.shape); sgn = np.where(rng.random(Wt.shape) < 0.5, -1, 1)
                W[key] = (np.where(r < z, 0, sgn).astype(np.int8), sc)
    fx = Rec(W, H, rec_cfg())
    for t in TOKS: fx.cap = {}; fx.step(t)
    os.makedirs(O, exist_ok=True)
    for nm, key in KINDS.items():
        xq, a, out, outW = fx.cap[key]; Wt = W[key][0]; N, K = Wt.shape; M, k = fx.WM[key]
        n = N if full else ROWS[nm]
        open(f'{O}/{nm}.w', 'wb').write(pack(Wt[:n]).astype('<u4').tobytes())
        open(f'{O}/{nm}.x', 'wb').write(xq.astype(np.int8).tobytes())
        open(f'{O}/{nm}.y', 'wb').write(out[:n].astype('<i4').tobytes())
        acc = Wt.astype(np.int64) @ xq.astype(np.int64)
        open(f'{O}/{nm}.meta', 'w').write(f'{n} {K} {a} {M} {k} {outW}\n')
        print(nm, 'N_file', n, 'N_layer', N, 'K', K, 'a', a, 'M', M, 'k', k, 'outW', outW, 'max|acc|', int(np.abs(acc).max()),
              'max|out|', int(np.abs(out).max()), 'sat_hits', int((np.abs(out) >= (1 << (outW - 1)) - 1).sum()))
main()
