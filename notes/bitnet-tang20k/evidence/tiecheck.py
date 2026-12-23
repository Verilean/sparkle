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

import json
N=128
print('torch',torch.__version__,'numpy',np.__version__)
for p in ["Once upon a time","One day, a little girl named Lily found a","The big dog and the small cat were"]:
    ids=tok.encode(p).ids; g0=len(ids)-1
    # torch incremental greedy (full recompute of the prefix each step, as the candidate generate path does without a cache)
    x=torch.tensor([ids]); inc=[]
    with torch.no_grad():
        for _ in range(N):
            lg,_=m(x); l=lg[0,-1].numpy(); inc.append(l); x=torch.cat([x,torch.tensor([[int(l.argmax())]])],1)
        seq=x[0].tolist(); full,_=m(x)
    full=full[0].numpy()
    r=Run(False); tf=np.stack([r.step(t) for t in seq])
    r2=Run(False)
    for t in ids[:-1]: r2.step(t)
    cur=ids[-1]; fr=[]; frtok=[]
    for i in range(N):
        l=r2.step(cur); fr.append(l); cur=int(l.argmax()); frtok.append(cur)
    gen=seq[len(ids):]
    rows=[]
    for i in range(N):
        j=g0+i
        rows.append((int(inc[i].argmax()),int(full[j].argmax()),int(tf[j].argmax()),gen[i]))
    tf_vs_full=sum(a[1]==a[2] for a in rows); tf_vs_next=sum(a[2]==a[3] for a in rows); inc_vs_full=sum(a[0]==a[1] for a in rows)
    split=next((i for i in range(N) if frtok[i]!=gen[i]),None)
    print(json.dumps({"prompt":p,"prompt_ids":ids,"torch_greedy_ids":gen,"numpy_freerun_ids":frtok,
      "torch_incremental_vs_full_argmax":inc_vs_full,"numpy_tf_vs_torch_full_argmax":tf_vs_full,"numpy_tf_vs_torch_next_token":tf_vs_next,
      "first_freerun_split":split,
      "tf_disagree_idx":[i for i,a in enumerate(rows) if a[2]!=a[1]]}))
    for i in sorted(set(([split] if split is not None else [])+[i for i,a in enumerate(rows) if a[2]!=a[1]])):
        j=g0+i
        def top(v): o=np.argsort(v)[::-1][:3]; return [(int(t),round(float(v[t]),5)) for t in o]
        print(json.dumps({"idx":i,"torch_incremental_top3":top(inc[i]),"torch_full_top3":top(full[j]),"numpy_tf_top3":top(tf[j]),
                          "numpy_freerun_top3":top(fr[i]),"history_identical_up_to_idx":frtok[:i]==gen[:i]}))
