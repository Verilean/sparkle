import sys, json, struct, hashlib, numpy as np, torch
I=sys.argv[1]
code=sys.argv[2]; sys.path.insert(0,code)
from bitllm.pack import load_packed, unpack_base3, MAGIC
# header
with open(I+'/model_packed.bin','rb') as f:
    assert f.read(8)==MAGIC
    hl=struct.unpack('<I',f.read(4))[0]; H=json.loads(f.read(hl)); blob=f.read()
print('header keys',list(H.keys())); print('config',H['config']); print('inference_config',H['inference_config']); print('meta',H['meta']); print('counts',H['counts'],'format',H['format_version'],'tied',H['tied_head'],'full_dtype',H['full_dtype'])
print('header bytes',hl,'blob bytes',len(blob))
ck=torch.load(I+'/qat_ternary_embed.pt',map_location='cpu',weights_only=True)
print('pt top keys',list(ck.keys()))
for k,v in ck.items():
    if not isinstance(v,dict) and not torch.is_tensor(v): print(' ',k,repr(v)[:200])
sd=ck['model'] if 'model' in ck else ck
print('%-28s %-14s %-8s %9s | %-8s %9s %9s %9s %10s %s'%('name','shape','dtype','count','kind','-1','0','+1','scale','pt-vs-packed'))
tot_t=tot_f=0; rows=[]
ptn=set(sd.keys())
for t in H['tensors']:
    n=t['name']; shape=tuple(t['shape']); cnt=int(np.prod(shape))
    raw=blob[t['offset']:t['offset']+t['nbytes']]
    w=sd[n].float()
    if t['kind']=='ternary':
        st=unpack_base3(np.frombuffer(raw,dtype=np.uint8),t['n']).reshape(shape)
        h=[(st==v).sum() for v in(-1,0,1)]
        g=w.abs().mean().clamp(min=1e-5)
        ref=(w/g).round().clamp(-1,1).numpy().astype(np.int8)
        same=(ref==st).all(); sc_diff=abs(float(g)-t['scale'])
        s='states_equal=%s scale_pt=%.9g diff=%.2e'%(same,float(g),sc_diff)
        print('%-28s %-14s %-8s %9d | %-8s %9d %9d %9d %10.6f %s'%(n,shape,'uint8x5',cnt,'ternary',*h,t['scale'],s)); tot_t+=cnt
        rows.append((n,shape,cnt,'ternary',h,t['scale'],bool(same),sc_diff,str(sd[n].dtype)))
    else:
        a=np.frombuffer(raw,dtype=np.float32).reshape(shape)
        d=float(np.abs(a-w.numpy()).max())
        print('%-28s %-14s %-8s %9d | %-8s %9s %9s %9s %10s maxabsdiff=%.2e'%(n,shape,'float32',cnt,'fp32','','','','',d)); tot_f+=cnt
        rows.append((n,shape,cnt,'fp32',None,None,d==0,d,str(sd[n].dtype)))
print('packed tensors',len(H['tensors']),'ternary elems',tot_t,'fp32 elems',tot_f,'total',tot_t+tot_f)
print('pt tensors not in packed:',sorted(ptn-{t['name'] for t in H['tensors']}))
print('pt tensor dtypes:',sorted({str(v.dtype) for v in sd.values() if torch.is_tensor(v)}))
print('pt shapes of extra', {k:(tuple(v.shape),str(v.dtype)) for k,v in sd.items() if k not in {t['name'] for t in H['tensors']} and torch.is_tensor(v)})
# histogram totals
tern=[r for r in rows if r[3]=='ternary']
print('total hist -1/0/+1', [sum(r[4][i] for r in tern) for i in range(3)], 'zero frac %.4f'%(sum(r[4][1] for r in tern)/tot_t))
print('pt-state scale vs file scale max diff',max(r[7] for r in tern))
