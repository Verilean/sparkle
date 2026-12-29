"""PC reproduction: packed loader (no pickle) + candidate LM class. Usage: repro.py INPUT_DIR CODE_DIR"""
import sys, json, torch, tokenizers, numpy as np, hashlib
I, CODE = sys.argv[1], sys.argv[2]
sys.path.insert(0, CODE)
from bitllm.pack import load_packed_model
from tokenizers import Tokenizer
print('torch',torch.__version__,'tokenizers',tokenizers.__version__,'numpy',np.__version__,'threads',torch.get_num_threads())
torch.set_num_threads(4)
m,H = load_packed_model(I+'/model_packed.bin')
tok = Tokenizer.from_file(I+'/dl/tok/tokenizer.json')
ref = json.load(open(I+'/dl/model/reference.json'))
# ---- reference.json comparison
ids = torch.tensor([ref['input_ids']])
with torch.no_grad(): lg,_ = m(ids)
print('reference prompt decoded:', repr(tok.decode(ref['input_ids'])))
am = lg[0].argmax(-1).tolist()
print('argmax per pos  ours:',am); print('argmax per pos  ref :',ref['argmax_per_pos'], 'agree', sum(a==b for a,b in zip(am,ref['argmax_per_pos'])),'/',len(am))
ll = lg[0,-1].numpy(); rl = np.array(ref['logits_last'],dtype=np.float32)
print('last logits max|diff| %.3e  mean|diff| %.3e  max|ref| %.3f  rel(max|d|/max|ref|) %.3e'%(np.abs(ll-rl).max(),np.abs(ll-rl).mean(),np.abs(rl).max(),np.abs(ll-rl).max()/np.abs(rl).max()))
print('top1 last ours',int(ll.argmax()),'ref',int(rl.argmax()),' top10 overlap',len(set(np.argsort(-ll)[:10])&set(np.argsort(-rl)[:10])),'/10')
# ---- generation
def run(prompt, seed, temperature, top_k, n, label):
    x = torch.tensor([tok.encode(prompt).ids])
    if seed is not None: torch.manual_seed(seed)
    out = m.generate(x, n, temperature, top_k)
    ids_ = out[0].tolist()
    print(f'\n=== {label}: prompt={prompt!r} seed={seed} temperature={temperature} top_k={top_k} new_tokens={n}')
    print('ids:',ids_[len(x[0]):][:20],'...'); print(tok.decode(ids_)); return ids_
PROMPTS=["Once upon a time","One day, a little girl named Lily found a"]
for p in PROMPTS: run(p,1337,0.8,100,128,'sampled')
g=[run(PROMPTS[0],None,1e-5,1,128,'greedy (run 1)') for _ in range(1)]
g2=run(PROMPTS[0],None,1e-5,1,128,'greedy (run 2)'); print('greedy deterministic:',g[0]==g2)
run(PROMPTS[1],None,1e-5,1,128,'greedy')
