"""SDRAM image of the SEEDED SYNTHETIC small model of the layer sequencer test (no model weights anywhere).
usage: python3 -I gen_sdram_fixture.py OUT_DIR
Runs ../layerseq/gen_golden.py (seed 7, through fxref.py) into a scratch directory to obtain the fxref object of the synthetic model,
lays the model out with ../memmap/memmap.py (small configuration, the SAME generator that produced IP/BitNet/Placement/TableSmall.lean),
packs the SDRAM image with the placement packer and checks it by read-back.  Writes
  OUT_DIR/image.txt   u32 words, hex, 8 per line (little-endian words of the byte image; length = imageBytes / 4)
  OUT_DIR/meta.txt    imageBytes, sha256 of the byte image, placement digest
The sequencer golden (meta.txt / trace.txt of ../../../Tests/BitNet/golden/layer_seq) is NOT rewritten.
"""
import sys, os, hashlib, runpy, tempfile
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, '..', 'memmap')); sys.path.insert(0, os.path.join(HERE, '..', 'fixedpoint'))
import numpy as np
import memmap as mm

def main():
    out = sys.argv[1]; os.makedirs(out, exist_ok=True)
    with tempfile.TemporaryDirectory() as tmp:
        sys.argv = ['gen_golden.py', tmp]
        g = runpy.run_path(os.path.join(HERE, '..', 'layerseq', 'gen_golden.py'), run_name='gen_golden')
    fx = g['fx']
    m = mm.Model(d=80, nh=2, layers=2, ffn=160, vocab=64, ctx=16)
    rows, init_end, end = mm.build(m); mems = mm.bsram_mems(m)
    res = mm.check(m, rows, mems, init_end, end)
    assert all(x[1] for x in res), [x for x in res if not x[1]]
    img = mm.build_image(m, rows, init_end, fx)
    assert mm.read_back(m, rows, img, fx) == []
    # consistency with the sequencer's abstract word image (golden weights.txt): every tensor must decode to the same words
    words = g['words']; by = {r.name: r for r in rows}
    def u32at(a, n): return [int(x) for x in np.frombuffer(img, dtype='<u4', count=n, offset=a)]
    L0 = g['LAYER_BASE']; LW = g['LAYER_WORDS']
    assert u32at(by['global.scales'].addr, 2) == words[g['G_BASE']:g['G_BASE'] + 2]
    assert [x & 0x7FFFF for x in u32at(by['final_norm.weight'].addr, m.d)] == words[g['FN_BASE']:g['FN_BASE'] + m.d]
    assert u32at(by['embed.weight'].addr, m.vocab * m.d // 16) == words[g['EMB_BASE']:g['EMB_BASE'] + m.vocab * m.d // 16]
    for l in range(m.layers):
        p = 'blocks.%d.' % l; sc = u32at(by[p + 'scales'].addr, 6)
        for i, nm in enumerate(('q', 'k', 'v', 'o', 'up', 'down')):
            n, k = {'up': (m.ffn, m.d), 'down': (m.d, m.ffn)}.get(nm, (m.d, m.d))
            off = L0 + l * LW + {'q': 80, 'k': 481, 'v': 882, 'o': 1363, 'up': 1844, 'down': 2805}[nm]
            assert words[off] == sc[i], (p, nm)
            assert u32at(by[p + nm + '.weight'].addr, n * k // 16) == words[off + 1:off + 1 + n * k // 16], (p, nm)
    ws = np.frombuffer(img, dtype='<u4')
    with open(os.path.join(out, 'image.txt'), 'w') as f:
        f.write('\n'.join(' '.join('%08x' % int(w) for w in ws[i:i + 8]) for i in range(0, len(ws), 8)) + '\n')
    sha = hashlib.sha256(img).hexdigest()
    with open(os.path.join(out, 'meta.txt'), 'w') as f:
        f.write('IMAGE_BYTES %d\nIMAGE_SHA256 %s\nSEED %d\n' % (len(img), sha, g['SEED']))
    print('image bytes', len(img), 'sha256', sha)

main()
