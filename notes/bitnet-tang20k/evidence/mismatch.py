import sys,json,struct,numpy as np,torch
I=sys.argv[1]; sys.path.insert(0,sys.argv[2])
from bitllm.pack import unpack_base3, MAGIC
f=open(I+'/model_packed.bin','rb'); f.read(8); hl=struct.unpack('<I',f.read(4))[0]; H=json.loads(f.read(hl)); blob=f.read()
sd=torch.load(I+'/qat_ternary_embed.pt',map_location='cpu',weights_only=True)['model']
t=[x for x in H['tensors'] if x['name']=='blocks.1.down.weight'][0]
st=unpack_base3(np.frombuffer(blob[t['offset']:t['offset']+t['nbytes']],dtype=np.uint8),t['n']).reshape(t['shape'])
w=sd[t['name']]; g=w.abs().mean().clamp(min=1e-5); r=(w/g)
ref=r.round().clamp(-1,1).numpy().astype(np.int8)
idx=np.argwhere(ref!=st); print('n differing',len(idx))
for i,j in idx: print(i,j,'w/g=%.9f'%r[i,j].item(),'packed',st[i,j],'ref',ref[i,j])
# also float64 requant
r64=(w.double()/g.double()); ref64=np.rint(r64.numpy()).clip(-1,1).astype(np.int8); print('float64 mismatch',int((ref64!=st).sum()))
