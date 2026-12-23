#!/usr/bin/env bash
# RTL simulation (Icarus) of the whole signer demo top (fpga/tangNano20k/pqc_sign_top.v, tb_sign_top.sv) as a `--sim` runner
# of scripts/pqc/sign_demo.py:   run_sign_top.sh REQ.hex RESP.hex       (REQ: request frames, one hex byte per line)
# Environment (all required unless noted; nothing is written into the source tree):
#   SIGN_GEN   directory with the generated Verilog: pqc_uart_rx.v pqc_uart_tx.v (Tests/PQC/PqcBoardVerilog.lean) and
#              pqc_signer_profile.sv (Tests/PQC/SignerTopHWVerilog.lean)
#   SIGN_WORK  work directory (the vvp binary, warm_names.svh, logs)
#   SIGN_WARM  optional: a kept image (kept_image.py): warm run, the keygen is NOT run (backdoor). Without it the first KEYGEN
#              runs the real keygen (about 75 M cycles).
#   SIGN_BD    optional serial bit period - 1 in clk_div cycles (default 16)
#   SIGN_NFR   number of response frames (default: 2 when REQ holds a KEYGEN and a SIGN frame, else 1; counted by the cmd bytes)
# Needs iverilog and vvp (pinned flake: nix develop path:fpga/tangNano20k/nix -c ...).
set -euo pipefail
H=$(cd "$(dirname "$0")" && pwd); F=$H/../../../fpga/tangNano20k
REQ=$(realpath "$1"); RESP=$(realpath -m "$2")
: "${SIGN_GEN:?}" "${SIGN_WORK:?}"; BD=${SIGN_BD:-16}
SV=$SIGN_GEN/pqc_signer_profile.sv; mkdir -p "$SIGN_WORK"
TOP=$(grep -nE "^module signerProfile " "$SV" | cut -d: -f1)
KEPT=$(tail -n +"$TOP" "$SV" | grep -E "logic \[7:0\] [A-Za-z0-9_]+ \[0:65535\];" | sed -E 's/.*\] ([A-Za-z0-9_]+) \[0:65535\];.*/\1/')
KV=$(tail -n +"$TOP" "$SV" | grep -E "assign keyValid = " | sed -E 's/.*= ([A-Za-z0-9_]+);.*/\1/')
for _ in 1 2 3 4; do
  if tail -n +"$TOP" "$SV" | grep -qE "^\s*$KV <= "; then break; fi
  KV=$(tail -n +"$TOP" "$SV" | grep -E "assign $KV = [A-Za-z0-9_]+;" | head -1 | sed -E 's/.*= ([A-Za-z0-9_]+);.*/\1/')
done
KGB=$(tail -n +"$TOP" "$SV" | python3 -I -c '
import re, sys
t = sys.stdin.read()
regs = re.findall(r"logic \[3:0\] (_tmp_a_\d+) = 4.h0;", t)
hits = []
for r in regs:
    m = re.search(r"_tmp_a_\d+ <= (_tmp_reg_input_\d+);", t[t.index(r + " <= ") :]) if (r + " <= ") in t else None
    if not m: continue
    d = re.search(r"assign " + m.group(1) + r" = \((_tmp_\w+) \? (_tmp_\w+) : (_tmp_\w+)\);", t)
    if d: hits.append(r)
print(hits[0] if len(hits) == 1 else "")
')
[ -n "$KEPT" ] && [ -n "$KV" ] && [ -n "$KGB" ] || { echo "run_sign_top: warm names not found" >&2; exit 2; }
printf '`define KEPT %s\n`define KVALID %s\n`define KGB %s\n' "$KEPT" "$KV" "$KGB" > "$SIGN_WORK/warm_names.svh"
iverilog -g2012 -I "$SIGN_WORK" -Ptb.BD=$BD -o "$SIGN_WORK/top.vvp" "$H/tb_sign_top.sv" "$F/pqc_sign_top.v" "$F/pqc_sign_frame.v" \
    "$SIGN_GEN/pqc_uart_rx.v" "$SIGN_GEN/pqc_uart_tx.v" "$SV" > "$SIGN_WORK/iverilog.log" 2>&1 || { cat "$SIGN_WORK/iverilog.log" >&2; exit 2; }
REQN=$(wc -l < "$REQ")
NFR=${SIGN_NFR:-$(python3 -I -c '
import sys
b = [int(x, 16) for x in open(sys.argv[1]).read().split()]; i = n = 0
while i + 3 <= len(b): n += 1; i += 3 + (b[i+1] << 8 | b[i+2])
print(n)' "$REQ")}
args=(+REQ="$REQ" +REQN=$REQN +RESP="$RESP" +NFRAMES=$NFR ${SIGN_MAXCYC:++MAXCYC=$SIGN_MAXCYC})
[ -n "${SIGN_WARM:-}" ] && args+=(+KEPT="$SIGN_WARM")
vvp -n "$SIGN_WORK/top.vvp" "${args[@]}" 2>&1 </dev/null | tee "$SIGN_WORK/sim.log" | grep --line-buffered -E "reset released|signer idle|WARM|request of|response|RESULT|ERROR|FAIL|frame state"
cp "$RESP" "$SIGN_WORK/resp.hex" 2>/dev/null || true   # kept for inspection (the --sim caller deletes its own copy)
grep -q "RESULT DONE" "$SIGN_WORK/sim.log"
