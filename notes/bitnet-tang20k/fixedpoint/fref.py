"""Float reference (numpy fp32 only; torch is NOT used). This is the intpath.py forward (per-token absmax int8
activation quantisation + ternary weights, fp32 everything else, fp32 KV) with probes added.
Also: packed-file parser and the torch greedy token IDs read from the committed tie-check log."""
import json, struct, numpy as np
f32 = np.float32

def parse(path):
    b = open(path, 'rb').read(); assert b[:8] == b'BITNET1\0'
    hl = struct.unpack('<I', b[8:12])[0]; H = json.loads(b[12:12+hl]); blob = b[12+hl:]; W = {}
    for t in H['tensors']:
        raw = np.frombuffer(blob[t['offset']:t['offset']+t['nbytes']], dtype=np.uint8)
        if t['kind'] == 'ternary':
            x = raw.astype(np.int32); d = np.empty((x.size, 5), np.int8)
            for i in range(5): d[:, i] = x % 3; x //= 3
            W[t['name']] = ((d.reshape(-1)[:t['n']] - 1).astype(np.int8).reshape(t['shape']), f32(t['scale']))
        else: W[t['name']] = np.frombuffer(raw, dtype=np.float32).reshape(t['shape']).copy()
    return W, H

def torch_ids(tiecheck_txt):
    """prompts: list of (prompt_ids, torch_greedy_ids) from the torch 2.11 tie-check log."""
    out = []
    for ln in open(tiecheck_txt):
        if ln.startswith('{"prompt"'):
            j = json.loads(ln); out.append((j['prompt'], j['prompt_ids'], j['torch_greedy_ids']))
    return out

class Float:
    def __init__(s, W, H, probe=None):
        s.W = W; C = H['config']; s.D, s.NH, s.L = C['d'], C['n_head'], C['n_layer']; s.HD = s.D // s.NH
        s.half = s.HD // 2
        inv = (1.0 / (10000.0 ** (np.arange(s.half, dtype=f32) / f32(s.half)))).astype(f32)
        ang = np.outer(np.arange(1024, dtype=f32), inv).astype(f32)
        s.COS, s.SIN = np.cos(ang).astype(f32), np.sin(ang).astype(f32)
        s.probe = probe if probe is not None else {}
        s.t = 0; s.K = [[] for _ in range(s.L)]; s.V = [[] for _ in range(s.L)]
    def P(s, k, a):
        a = np.abs(a).max(); s.probe[k] = max(s.probe.get(k, 0.0), float(a))
    def rms(s, x, w): return (x * (1 / np.sqrt((x * x).mean(-1, keepdims=True) + f32(1e-6)))).astype(f32) * w
    def bitlin(s, x, name, kind):
        st, sc = s.W[name]
        a = max(np.abs(x).max(), f32(1e-5))
        xq = np.clip(np.round(x * f32(127) / a), -127, 127).astype(np.int8)
        acc = st.astype(np.int32) @ xq.astype(np.int32)
        s.P('acc_' + kind, acc); out = acc.astype(f32) * (a / f32(127) * sc); s.P('out_' + kind, out); return out
    def step(s, tok, collect=None):
        W, NH, HD, D, half = s.W, s.NH, s.HD, s.D, s.half
        x = W['embed.weight'][0][tok].astype(f32) * W['embed.weight'][1]
        c, sn = s.COS[s.t], s.SIN[s.t]
        for l in range(s.L):
            p = f'blocks.{l}.'
            h = s.rms(x, W[p+'attn_norm.weight']); s.P('h_attn', h)
            q = s.bitlin(h, p+'q.weight', 'q').reshape(NH, HD); k = s.bitlin(h, p+'k.weight', 'k').reshape(NH, HD); v = s.bitlin(h, p+'v.weight', 'v').reshape(NH, HD)
            rot = lambda a: np.concatenate([a[:, :half]*c - a[:, half:]*sn, a[:, half:]*c + a[:, :half]*sn], -1).astype(f32)
            q, k = rot(q), rot(k)
            s.K[l].append(k); s.V[l].append(v); Kc = np.stack(s.K[l]); Vc = np.stack(s.V[l])
            sc = np.einsum('hd,thd->ht', q, Kc) / f32(np.sqrt(HD)); s.P('score', sc)
            sc = sc - sc.max(-1, keepdims=True); s.P('score_minus_max', sc); pr = np.exp(sc); pr = (pr / pr.sum(-1, keepdims=True)).astype(f32)
            y = np.einsum('ht,thd->hd', pr, Vc).reshape(D).astype(f32); s.P('attn_y', y)
            x = x + s.bitlin(s.rms(y, W[p+'subln.weight']), p+'o.weight', 'o'); s.P('x', x)
            h = s.rms(x, W[p+'ffn_norm.weight']); u = s.bitlin(h, p+'up.weight', 'up'); u = np.maximum(u, 0) ** 2; s.P('u2', u)
            x = x + s.bitlin(s.rms(u.astype(f32), W[p+'ffn_subln.weight']), p+'down.weight', 'down'); s.P('x', x)
            if collect is not None: collect[l].append(x.copy())
        h = s.rms(x, W['final_norm.weight']); st, sc_ = W['embed.weight']
        lg = (st.astype(f32) @ h) * sc_; s.P('logit', lg); s.t += 1; return lg
