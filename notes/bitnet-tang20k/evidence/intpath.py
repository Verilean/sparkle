"""Independent numpy forward: int8 activations x ternary weights, int32 accumulate, one dequant multiply per output.
Own packed-file parser (no bitllm import for the numpy path). Torch reference via candidate code only for comparison.
Usage: intpath.py INPUT_DIR CODE_DIR"""
import sys, json, struct, numpy as np, torch
I, CODE = sys.argv[1], sys.argv[2]
f32=np.float32
# ---------- own parser
def parse(path):
    b=open(path,'rb').read(); assert b[:8]==b'BITNET1\0'
    hl=struct.unpack('<I',b[8:12])[0]; H=json.loads(b[12:12+hl]); blob=b[12+hl:]; W={}
    for t in H['tensors']:
        raw=np.frombuffer(blob[t['offset']:t['offset']+t['nbytes']],dtype=np.uint8)
        if t['kind']=='ternary':
            x=raw.astype(np.int32); d=np.empty((x.size,5),np.int8)
            for i in range(5): d[:,i]=x%3; x//=3
            W[t['name']]=(d.reshape(-1)[:t['n']]-1).astype(np.int8).reshape(t['shape']),f32(t['scale'])
        else: W[t['name']]=np.frombuffer(raw,dtype=np.float32).reshape(t['shape']).copy()
    return W,H
W,H=parse(I+'/model_packed.bin'); C=H['config']; D,NH,L=C['d'],C['n_head'],C['n_layer']; HD=D//NH
# rope tables (same formula as reference, fp32)
half=HD//2; inv=(1.0/(10000.0**(np.arange(half,dtype=f32)/f32(half)))).astype(f32)
ang=np.outer(np.arange(1024,dtype=f32),inv).astype(f32); COS,SIN=np.cos(ang).astype(f32),np.sin(ang).astype(f32)
STAT={}
def rms(x,w): return (x*(1/np.sqrt((x*x).mean(-1,keepdims=True)+f32(1e-6)))).astype(f32)*w
def bitlin(x,name):
    st,sc=W[name]
    s=max(np.abs(x).max(),f32(1e-5))                      # per-token absmax
    xq=np.clip(np.round(x*f32(127)/s),-127,127).astype(np.int8)
    acc=st.astype(np.int32)@xq.astype(np.int32)           # integer accumulate
    k=name.split('.')[-2]; m=np.abs(acc).max(); STAT[k]=max(STAT.get(k,0),int(m))
    return acc.astype(f32)*(s/f32(127)*sc)                # ONE dequant multiply (scalar) per output
def q8(v):  # per-token-per-head int8 for KV; v: (NH,HD)
    s=np.maximum(np.abs(v).max(-1,keepdims=True),f32(1e-5))
    return np.clip(np.round(v*f32(127)/s),-127,127).astype(np.int8),(s/f32(127)).astype(f32)
class Run:
    def __init__(s,kv8): s.kv8=kv8; s.t=0; s.K=[[] for _ in range(L)]; s.V=[[] for _ in range(L)]
    def step(s,tok,collect=None):
        x=(W['embed.weight'][0][tok].astype(f32)*W['embed.weight'][1])
        pos=s.t; c,sn=COS[pos],SIN[pos]
        for l in range(L):
            p=f'blocks.{l}.'
            h=rms(x,W[p+'attn_norm.weight'])
            q=bitlin(h,p+'q.weight').reshape(NH,HD); k=bitlin(h,p+'k.weight').reshape(NH,HD); v=bitlin(h,p+'v.weight').reshape(NH,HD)
            rot=lambda a: np.concatenate([a[:,:half]*c-a[:,half:]*sn, a[:,half:]*c+a[:,:half]*sn],-1).astype(f32)
            q,k=rot(q),rot(k)
            if s.kv8: s.K[l].append(q8(k)); s.V[l].append(q8(v))
            else: s.K[l].append(k); s.V[l].append(v)
            if s.kv8:
                Kc=np.stack([a*b for a,b in [(kk[0].astype(f32),kk[1]) for kk in s.K[l]]]); Vc=np.stack([a*b for a,b in [(vv[0].astype(f32),vv[1]) for vv in s.V[l]]])
            else: Kc=np.stack(s.K[l]); Vc=np.stack(s.V[l])
            sc=np.einsum('hd,thd->ht',q,Kc)/f32(np.sqrt(HD)); sc=sc-sc.max(-1,keepdims=True); pr=np.exp(sc); pr=(pr/pr.sum(-1,keepdims=True)).astype(f32)
            y=np.einsum('ht,thd->hd',pr,Vc).reshape(D).astype(f32)
            x=x+bitlin(rms(y,W[p+'subln.weight']),p+'o.weight')
            h=rms(x,W[p+'ffn_norm.weight']); u=bitlin(h,p+'up.weight'); u=np.maximum(u,0)**2
            x=x+bitlin(rms(u.astype(f32),W[p+'ffn_subln.weight']),p+'down.weight')
            if collect is not None: collect[l].append(x.copy())
        h=rms(x,W['final_norm.weight']); st,sc_=W['embed.weight']
        lg=(st.astype(f32)@h)*sc_                         # head: unquantized fp32 activations
        s.t+=1; return lg
# ---------- torch reference
sys.path.insert(0,CODE)
from bitllm.pack import load_packed_model
from tokenizers import Tokenizer
m,_=load_packed_model(I+'/model_packed.bin'); tok=Tokenizer.from_file(I+'/dl/tok/tokenizer.json')
torch.set_num_threads(4)
outs={}
for i,b in enumerate(m.blocks): b.register_forward_hook(lambda mod,inp,out,i=i: outs.__setitem__(i,out[0].detach().numpy()))
def tgreedy(ids,n):
    x=torch.tensor([ids])
    with torch.no_grad():
        for _ in range(n):
            lg,_=m(x); x=torch.cat([x,lg[:,-1].argmax(-1,keepdim=True)],1)
    return x[0].tolist()
PROMPTS=["Once upon a time","One day, a little girl named Lily found a","The big dog and the small cat were"]
N=128
print('torch',torch.__version__,'numpy',np.__version__)
for kv8 in (False,True):
    print(f'\n######## variant: int8 act x ternary int32-acc, {"int8 KV (per token per head scale)" if kv8 else "fp32 KV"}')
    for p in PROMPTS:
        ids=tok.encode(p).ids; seq=tgreedy(ids,N)       # torch greedy sequence (prompt+128)
        with torch.no_grad(): lg_t,_=m(torch.tensor([seq]))   # teacher-forced reference, fills outs
        lg_t=lg_t[0].numpy(); blk_t={i:outs[i].copy() for i in range(L)}
        # teacher-forced numpy
        r=Run(kv8); col=[[] for _ in range(L)]; lg_n=np.stack([r.step(t,col) for t in seq])
        n_pos=len(seq); top_t=lg_t.argmax(-1); top_n=lg_n.argmax(-1)
        # only positions whose next token is a model prediction after prompt count for generation agreement
        g0=len(ids)-1
        agree=(top_t==top_n); agree_gen=agree[g0:n_pos-1]
        print(f'\nprompt {p!r}  seq_len {n_pos}')
        print(' per-layer block output (all positions):  max|d|   rel L2 (||d||/||ref||)')
        for l in range(L):
            a=np.stack(col[l]); b=blk_t[l]; d=a-b
            print(f'   L{l}: {np.abs(d).max():.3e}  {np.linalg.norm(d)/np.linalg.norm(b):.3e}   (max|ref| {np.abs(b).max():.2f})')
        d=lg_n-lg_t
        print(f' final logits: max|d| {np.abs(d).max():.3e}  mean|d| {np.abs(d).mean():.3e}  rel L2 {np.linalg.norm(d)/np.linalg.norm(lg_t):.3e} (max|ref| {np.abs(lg_t).max():.2f})')
        print(f' teacher-forced top-1 agreement over generated positions: {int(agree_gen.sum())}/{len(agree_gen)}  (all positions {int(agree.sum())}/{n_pos})')
        # free-running numpy greedy
        r=Run(kv8)
        for t in ids[:-1]: r.step(t)
        cur=ids[-1]; gen=[]
        for _ in range(N): cur=int(r.step(cur).argmax()); gen.append(cur)
        ref=seq[len(ids):]; match=next((i for i,(a,b) in enumerate(zip(gen,ref)) if a!=b),N)
        print(f' free-running greedy {N} tokens: identical to torch for first {match}/{N} tokens; positionwise equal {sum(a==b for a,b in zip(gen,ref))}/{N}')
        if match<N: print('   torch:',repr(tok.decode(ref[match-3:match+6])),'numpy:',repr(tok.decode(gen[match-3:match+6])))
    print('\n int32 accumulator max |acc| per matrix kind (all prompts, this variant):',STAT); STAT.clear()
