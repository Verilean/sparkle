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

p="One day, a little girl named Lily found a"; N=128
ids=tok.encode(p).ids; seq=tgreedy(ids,N); g0=len(ids)-1
with torch.no_grad(): lg_t,_=m(torch.tensor([seq]))
lg_t=lg_t[0].numpy()
r=Run(False); lg_n=np.stack([r.step(t) for t in seq])
r2=Run(False)
for t in ids[:-1]: r2.step(t)
cur=ids[-1]; fr=[]
for i in range(N):
    l=r2.step(cur); fr.append(l); cur=int(l.argmax())
    if cur!=seq[len(ids)+i]: print('free-run diverges at generated idx',i); break
k=len(fr)-1; j=g0+k
print('torch',torch.__version__,'numpy',np.__version__)
print('idx',k,'torch next token',seq[j+1],'torch-full top2',np.sort(lg_t[j])[-2:], 'argmax',lg_t[j].argmax())
print('numpy TF argmax',lg_n[j].argmax(),'top2',np.sort(lg_n[j])[-2:])
print('numpy FR argmax',fr[k].argmax(),'top2',np.sort(fr[k])[-2:])
print('max|TF-FR| logits over the free-run prefix', max(np.abs(lg_n[g0+i]-fr[i]).max() for i in range(len(fr))))
agree=(lg_t.argmax(-1)==lg_n.argmax(-1))[g0:len(seq)-1]
print('TF agree (numpy argmax == torch-full argmax)',int(agree.sum()),len(agree))
nxt=(lg_n.argmax(-1)[g0:len(seq)-1]==np.array(seq[g0+1:]))
print('TF numpy argmax == actual next token of torch greedy seq',int(nxt.sum()),len(nxt))
