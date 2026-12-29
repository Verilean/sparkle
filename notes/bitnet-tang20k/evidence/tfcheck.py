import sys, torch
I, CODE = sys.argv[1], sys.argv[2]
sys.path.insert(0, CODE)
from bitllm.pack import load_packed_model
from tokenizers import Tokenizer
m, _ = load_packed_model(I + '/model_packed.bin'); tok = Tokenizer.from_file(I + '/dl/tok/tokenizer.json')
torch.set_num_threads(4)
print('torch', torch.__version__)
for p in ["Once upon a time", "One day, a little girl named Lily found a", "The big dog and the small cat were"]:
    ids = tok.encode(p).ids; x = torch.tensor([ids]); gaps = []
    with torch.no_grad():
        for _ in range(128):
            lg, _ = m(x); l = lg[0, -1]; t2 = l.topk(2).values; gaps.append(float(t2[0] - t2[1]))
            x = torch.cat([x, l.argmax().view(1, 1)], 1)
        seq = x[0].tolist(); full, _ = m(x)
    top = full[0].argmax(-1).tolist(); g0 = len(ids) - 1
    bad = [j for j in range(g0, len(seq) - 1) if top[j] != seq[j + 1]]
    print(repr(p), 'prompt len', len(ids), 'full-forward argmax vs incremental greedy disagree at generated idx', [j - g0 for j in bad],
          'min top1-top2 gap during greedy', round(min(gaps), 5), 'at idx', gaps.index(min(gaps)))
    for j in bad:
        print('   idx', j - g0, 'incremental gap', round(gaps[j - g0], 6), 'full-forward top2', full[0, j].topk(2).values.tolist())
