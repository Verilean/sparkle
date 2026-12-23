"""Seeded SYNTHETIC test of the placement generator and the image packer (no model weights).
usage: python3 -I test_synth.py            (exit 1 on any failure)
Builds a small config (d=64, 4 heads, 2 layers, ffn=128, vocab=32, ctx=16) with seeded random ternary tensors and norm vectors, makes an fxref.FX
from it, lays it out, packs the SDRAM image, decodes every tensor back and compares with the fxref arrays; checks the packing against
the TiledLinear golden packer; runs negative controls on the mechanical checks; checks the committed Lean table is regenerated verbatim."""
import sys, os, math, hashlib, subprocess
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE); sys.path.insert(0, os.path.join(HERE, '..', 'fixedpoint'))
import numpy as np
import memmap as mm
from fxref import FX, rec_cfg

SEED = 20261223
fails = []
def ok(name, cond, detail=''):
    print(('PASS: ' if cond else 'FAIL: ') + name + (f' ({detail})' if detail and not cond else ''))
    if not cond: fails.append(name)

def synth_fx(m, seed=SEED):
    r = np.random.default_rng(seed); WF = m.c.WF
    W = {'embed.weight': (r.integers(-1, 2, (m.vocab, m.d)).astype(np.int8), 0.05)}
    for l in range(m.layers):
        for k in 'qkvo': W[f'blocks.{l}.{k}.weight'] = (r.integers(-1, 2, (m.d, m.d)).astype(np.int8), float(r.uniform(0.016, 0.035)))
        W[f'blocks.{l}.up.weight'] = (r.integers(-1, 2, (m.ffn, m.d)).astype(np.int8), float(r.uniform(0.02, 0.03)))
        W[f'blocks.{l}.down.weight'] = (r.integers(-1, 2, (m.d, m.ffn)).astype(np.int8), float(r.uniform(0.017, 0.028)))
    for name, n in mm.norm_shapes(m).items():
        wq = r.integers(45000, 170000, n); W[name] = wq.astype(np.float64) / (math.sqrt(n) * (1 << WF))
    H = {'config': {'d': m.d, 'n_head': m.nh, 'n_layer': m.layers}}
    return FX(W, H, m.c), W

def unexpected(res, allow_budget=False):
    """failed checks; with allow_budget the one expected failure (BSRAM block budget shortfall, matched by check name) is set aside, every other check must pass"""
    return [x for x in res if not x[1] and not (allow_budget and x[0].startswith('BSRAM blocks'))]

def main():
    c = rec_cfg(); c.MAXPOS = 16
    m = mm.Model(d=64, nh=4, layers=2, ffn=128, vocab=32, ctx=16, fcfg=c)
    fx, W = synth_fx(m)
    for kv in ('sdram', 'bsram'):
        rows, init_end, end = mm.build(m, kv, 'sdram'); mems = mm.bsram_mems(m, kv, 'sdram')
        res = mm.check(m, rows, mems, init_end, end)
        if os.environ.get('SYNTH_CORRUPT') and kv == 'bsram':    # negative control of this test itself: corrupt the bsram-mode placement
            next(r for r in rows if r.name == 'blocks.1.k.weight')['addr'] -= 32
            res = mm.check(m, rows, mems, init_end, end)
        ok(f'all mechanical checks pass (kv={kv})', not unexpected(res), str(unexpected(res)))
        tight = mm.check(m, rows, mems, init_end, end, bsram_blocks_avail=1)     # budget shortfall is the only failure, and it is present
        ok(f'tight BSRAM budget (kv={kv}): only the budget check fails', any(x[0].startswith('BSRAM blocks') for x in tight if not x[1]) and not unexpected(tight, True), str(unexpected(tight, True)))
    rows, init_end, end = mm.build(m); mems = mm.bsram_mems(m)
    res = mm.check(m, rows, mems, init_end, end)
    ok('all mechanical checks pass (small config)', all(x[1] for x in res), str([x for x in res if not x[1]]))
    # names the layout covers == names fxref holds
    cover = {x for r in rows for x in r.covers}
    ok('layout covers exactly the fxref tensors', {k for k in cover if '#' not in k and k not in ('EMBS', 'HEADM', 'COS', 'SIN')} == set(fx.WN) | {k for k in fx.WM if k not in fx.WN},
       str(sorted(cover ^ (set(fx.WN) | set(fx.WM)))[:5]))
    img = mm.build_image(m, rows, init_end, fx)
    ok('image length = init_end, burst multiple', len(img) == init_end and init_end % mm.BURST_BYTES == 0)
    ok('read-back of every tensor equals fxref arrays', mm.read_back(m, rows, img, fx) == [])
    img2 = mm.build_image(m, rows, init_end, synth_fx(m)[0])
    ok('image is deterministic (same seed -> same sha256)', hashlib.sha256(img).digest() == hashlib.sha256(img2).digest())
    fx3, _ = synth_fx(m, SEED + 1)
    ok('different seed -> different image', hashlib.sha256(mm.build_image(m, rows, init_end, fx3)).digest() != hashlib.sha256(img).digest())
    # negative control of the read-back: corrupt one byte inside a ternary tensor
    r0 = next(r for r in rows if r.name == 'blocks.1.up.weight'); bad = bytearray(img); bad[r0.addr + 5] ^= 0x03
    ok('NEG corrupted image byte detected by read-back', mm.read_back(m, rows, bytes(bad), fx) == ['blocks.1.up.weight'])
    # pack format = TiledLinear golden packer
    import ast                      # gen_golden.py runs main() on import: take only its `pack` function
    src = open(os.path.join(HERE, '..', 'tiledlinear', 'gen_golden.py')).read()
    fn = next(n for n in ast.parse(src).body if isinstance(n, ast.FunctionDef) and n.name == 'pack')
    ns = {'np': np}; exec(compile(ast.Module([fn], []), 'gen_golden.pack', 'exec'), ns); g = type('G', (), {'pack': staticmethod(ns['pack'])})
    st = fx.WN['blocks.0.q.weight']
    ok('packer == TiledLinear gen_golden.pack', np.array_equal(mm.pack_ternary(st), g.pack(st)))
    ok('code 10 = +1, 01 = 0, 00 = -1, word j holds k = 16j..16j+15 (bit 2i)', int(mm.pack_ternary(np.array([[1] + [0] * 15], np.int8))[0]) == (2 | sum(1 << (2 * i) for i in range(1, 16))))
    # negative controls of the mechanical checks
    import copy
    def mutate(f):
        rr = copy.deepcopy(rows); f(rr); return mm.check(m, rr, mems, init_end, end)
    def rejected(name, f, key): res = mutate(f); ok(f'NEG {name} rejected', any((not x[1]) and x[0].startswith(key) for x in res))
    def d_overlap(rr): next(r for r in rr if r.name == 'blocks.1.k.weight')['addr'] -= 32
    def d_mis(rr): next(r for r in rr if r.name == 'blocks.1.k.weight')['addr'] += 4
    def d_cap(rr): rr[-1]['addr'] = mm.SDRAM_BYTES
    def d_dup(rr): next(r for r in rr if r.name == 'blocks.1.o.weight')['name'] = 'blocks.1.q.weight'
    def d_miss(rr): rr.remove(next(r for r in rr if r.name == 'blocks.0.v.weight'))
    def d_twice(rr): next(r for r in rr if r.name == 'blocks.0.o.weight')['covers'].append('blocks.0.q.weight')
    def d_row(rr): r = next(r for r in rr if r.name == 'blocks.0.q.weight'); r['addr'] = (r['addr'] // mm.ROW_BYTES + 1) * mm.ROW_BYTES - 16
    rejected('overlap', d_overlap, 'no overlap'); rejected('misaligned', d_mis, 'alignment'); rejected('beyond capacity', d_cap, 'SDRAM capacity')
    rejected('duplicate name', d_dup, 'unique names'); rejected('missing tensor', d_miss, 'every fxref tensor present exactly once')
    rejected('tensor present twice', d_twice, 'every fxref tensor present exactly once'); rejected('burst crossing a row', d_row, 'alignment')
    res = mm.check(m, rows, mems, init_end, end, bsram_blocks_avail=1)
    ok('NEG BSRAM budget exceeded rejected', any((not x[1]) and x[0].startswith('BSRAM') for x in res))
    # the budget exemption does not hide corruption: overlap in a bsram-mode placement is still an unexpected failure under a tight budget
    rb, ib, eb = mm.build(m, 'bsram', 'sdram'); mb = mm.bsram_mems(m, 'bsram', 'sdram'); next(r for r in rb if r.name == 'blocks.1.k.weight')['addr'] -= 32
    ok('NEG corrupted bsram-mode placement is an unexpected failure', any(x[0].startswith('no overlap') for x in unexpected(mm.check(m, rb, mb, ib, eb, 1), True)))
    # CLI negative controls: must exit non-zero and write nothing to stdout
    def cli(*args, env=None):
        p = subprocess.run([sys.executable, '-I', os.path.join(HERE, 'memmap.py'), *args], capture_output=True, text=True, env=env); return p.returncode, p.stdout
    for name, args in (('over-budget BSRAM (lean)', ['lean', '--bsram-blocks', '1']), ('over-budget BSRAM (table)', ['table', '--bsram-blocks', '1']),
                       ('KV in bsram over budget (lean)', ['lean', '--kv', 'bsram']), ('bad --kv', ['table', '--kv', 'typo']), ('bad --rope', ['table', '--rope', 'typo']),
                       ('ctx 0', ['table', '--ctx', '0']), ('ctx negative', ['lean', '--ctx', '-5']), ('bsram-blocks 0', ['table', '--bsram-blocks', '0']),
                       ('injected overlap (lean)', ['lean', '--inject-fault', 'overlap']), ('injected misalignment (table)', ['table', '--inject-fault', 'misalign']),
                       ('injected missing tensor (table)', ['table', '--inject-fault', 'missing'])):
        rc, out = cli(*args); ok(f'NEG CLI {name}: non-zero exit, no output', rc != 0 and out == '', f'rc={rc} stdout={len(out)} B')
    rc, out = cli('summary', '--inject-fault', 'overlap'); ok('NEG CLI summary with failing check exits non-zero', rc != 0 and 'FAIL: no overlap' in out)
    rc, out = cli('lean'); ok('CLI lean with defaults exits 0 and equals committed table', rc == 0 and out == open(os.path.join(HERE, '..', '..', '..', 'IP', 'BitNet', 'Placement', 'Table.lean')).read())
    if not os.environ.get('SYNTH_CORRUPT'):
        rc = subprocess.run([sys.executable, '-I', os.path.abspath(__file__)], env={'SYNTH_CORRUPT': '1'}, capture_output=True, text=True).returncode
        ok('NEG this test exits non-zero when the bsram-mode placement is corrupted', rc != 0, f'rc={rc}')
    # Lean table is regenerated verbatim from the committed generator
    import emit_lean
    full = mm.Model(); fr, fi, fe = mm.build(full); fm = mm.bsram_mems(full)
    txt = emit_lean.emit(full, fr, fm, fi, fe, mm.BSRAM_BLOCKS, 'sdram', 'sdram')
    path = os.path.join(HERE, '..', '..', '..', 'IP', 'BitNet', 'Placement', 'Table.lean')
    ok('committed IP/BitNet/Placement/Table.lean == generator output', open(path).read() == txt)
    sm = mm.Model(d=80, nh=2, layers=2, ffn=160, vocab=64, ctx=16); sr, si, se = mm.build(sm); smm = mm.bsram_mems(sm)
    stxt = emit_lean.emit(sm, sr, smm, si, se, mm.BSRAM_BLOCKS, 'sdram', 'sdram', 'TableSmall')
    ok('committed IP/BitNet/Placement/TableSmall.lean == generator output (small sequencer configuration)',
       open(os.path.join(HERE, '..', '..', '..', 'IP', 'BitNet', 'Placement', 'TableSmall.lean')).read() == stxt)
    print('SYNTH IMAGE sha256', hashlib.sha256(img).hexdigest(), 'bytes', len(img))
    print('ALL PASS' if not fails else f'{len(fails)} FAILED: {fails}')
    sys.exit(1 if fails else 0)
main()
