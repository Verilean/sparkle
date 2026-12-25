"""Tables (markdown) from main.jsonl / sweep_*.jsonl."""
import json, sys
def load(f): return [json.loads(l) for l in open(f)]
def row(a):
    gaps = [g for p in a['prompts'] for _, g in p['tf_miss_gaps']]
    return (f"| {a['name']} | {a['layers'][3]:.4f} | {a['layers'][7]:.4f} | {a['logit_maxabs']:.3f} | {max(a['logit_rel']):.4f} | "
            f"{a['tf_vs_float']}/{a['tf_total']} | {a['tf_vs_torch']}/{a['tf_total']} | {'/'.join(map(str,a['fr_vs_float']))} | {'/'.join(map(str,a['fr_vs_torch']))} | "
            f"{max(gaps) if gaps else 0:.3f} | {sum(a['sat'].values())} |")
H = ("| config | L3 relL2 | L7 relL2 | logit max abs | logit rel L2 (worst prompt) | TF vs float | TF vs torch ids | FR prefix vs float (p0/p1/p2) | FR prefix vs torch ids | largest float top1-top2 gap among TF misses | saturation events |\n"
     "|---|---|---|---|---|---|---|---|---|---|---|")
for f in ('main.jsonl', 'sweep_rec.jsonl', 'sweep_default.jsonl'):
    try: rows = load(f)
    except FileNotFoundError: continue
    print(f'### {f}\n{H}'); [print(row(a)) for a in rows]; print()
m = {a['name']: a for a in load('main.jsonl')}
print('### per-layer relL2 (block output, all positions, rms over the 3 prompts)\n| config | ' + ' | '.join(f'L{l}' for l in range(8)) + ' |\n|---|' + '---|' * 8)
for n in ('default', 'rec@rec', 'hiprec'): print(f'| {n} | ' + ' | '.join(f'{x:.4f}' for x in m[n]['layers']) + ' |')
