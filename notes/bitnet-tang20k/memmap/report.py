"""Summary report (markdown on stdout): checks, BSRAM list, per-token traffic and time (estimates), context limits."""
from memmap import *

def summary(m, rows, mems, init_end, end, res, a):
    p = print
    p(f'## Checks (config d={m.d} heads={m.nh} layers={m.layers} ffn={m.ffn} vocab={m.vocab} ctx={m.ctx}, kv={a.kv}, rope={a.rope})\n')
    for n, ok, d in res: p(f'- {"PASS" if ok else "FAIL"}: {n}' + (f' ({d})' if d else ''))
    sd = [r for r in rows if r.region == 'SDRAM']
    p(f'\nSDRAM: image (initialised) {init_end} B, end incl. KV {end} B of {SDRAM_BYTES} ({100*end/SDRAM_BYTES:.1f}%), free {SDRAM_BYTES-end} B')
    by_kind = {}
    for r in sd: by_kind[r.kind] = by_kind.get(r.kind, 0) + r.bytes
    p('bytes by kind: ' + ', '.join(f'{k} {v}' for k, v in by_kind.items()))
    p('\n## BSRAM / small memories\n\n| memory | class | depth | width | bits | where | blocks | note |\n|---|---|---|---|---|---|---|---|')
    for x in mems: p(f'| {x["name"]} | {x["cls"]} | {x["depth"]} | {x["width"]} | {x["bits"]} | {x["where"]} | {x["blocks"]} | {x["note"]} |')
    tot = sum(x['blocks'] for x in mems)
    p(f'\ntotal BSRAM blocks {tot} of {a.bsram_blocks} (class arch {sum(x["blocks"] for x in mems if x["cls"]=="arch")}, unit {sum(x["blocks"] for x in mems if x["cls"]=="unit")}); '
      f'const ROM (logic): ' + ', '.join(f'{c["name"]} {c["entries"]}x{c["width"]}b' for c in const_rows(m)))
    p('\n## Per-token SDRAM traffic (ESTIMATE: arithmetic on the table, burst-rounded)\n')
    p('| cache length t | bytes read | bytes written | bursts | time @ ' + ' | time @ '.join(BW_MBPS) + ' |\n|---|---|---|---|' + '---|' * len(BW_MBPS))
    pts = [1, m.ctx // 2, m.ctx]
    for t in pts:
        r = per_token(m, rows, t); tot_b = r['read'] + r['write']
        p(f'| {t} | {r["read"]} | {r["write"]} | {tot_b // BURST_BYTES} | ' + ' | '.join(f'{1e3*tot_b/bw:.2f} ms ({bw/tot_b:.1f} tok/s)' for bw in BW_MBPS.values()) + ' |')
    avg = sum(per_token(m, rows, t)['read'] + per_token(m, rows, t)['write'] for t in range(1, m.ctx + 1)) / m.ctx
    p(f'\nmean over t=1..{m.ctx}: {avg:.0f} B/token -> ' + ', '.join(f'{1e3*avg/bw:.2f} ms ({bw/avg:.1f} tok/s) @ {k}' for k, bw in BW_MBPS.items()))
    p('\nread parts at t=%d (bytes): ' % m.ctx + str(per_token(m, rows, m.ctx)['parts']))
    fixed_end = init_end
    blocks_nokv = sum(x['blocks'] for x in mems if x['cls'] != 'kv')
    sd_ctx, (bs_ctx, bs_ideal, bits_tok) = ctx_limits(m, a.bsram_blocks - blocks_nokv, fixed_end)
    p(f'\n## Context limits from the KV budget (arithmetic)\n\n- KV in SDRAM: after the {fixed_end} B image, largest ctx = {sd_ctx} (fxref MAXPOS {m.c.MAXPOS}, trained 256)')
    p(f'- KV in BSRAM: {a.bsram_blocks} - {blocks_nokv} (blocks used by everything else) = {a.bsram_blocks-blocks_nokv} blocks free -> per-array allocation (4 memories per layer, whole blocks): ctx = {bs_ctx}; ideal bit packing upper bound ({bits_tok} bit/token over all layers): ctx = {bs_ideal} tokens')
