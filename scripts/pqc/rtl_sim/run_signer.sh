#!/usr/bin/env bash
# RTL simulation (Icarus) of the generated whole-signature top (IP.PQC.SignerTopHW) against the reference stream
# (pqc-signer-ref dump) and the verifier reference (pqc-signer-ref verify).
#   1. kjob lake build Tests.PQC.SignerTopHWVerilog && kjob lake env lean Tests/PQC/SignerTopHWVerilog.lean
#        writes /tmp/pqc_signer_hw.sv (reduction ports) and /tmp/pqc_signer_profile.sv (profile tied)
#   2. run_signer.sh OUTDIR [--sv FILE] [--profile] [--b B --bd BD --h H --nt NT] [--warm] [--stall] [--mutate]
#                    [--msgflip K] [--ref DIR] [--dumpkept FILE] [--lake "kjob lake"]
# OUTDIR gets everything of the run (outside the source tree): ref/ (seed, msg, exp, pk, kept hex), sim.log, verify.log,
# sha256.txt (of the Verilog and of the reference files), iverilog.txt, times.txt (wall time), warm_names.svh.
#   --profile   the profile top (b = bDig = 10, h = 5, nT = 17 tied), 6,772 bytes; default SV /tmp/pqc_signer_profile.sv
#   otherwise   the reduction top (default b 1, bd 14, h 1, nt 1), default SV /tmp/pqc_signer_hw.sv
#   --warm      load the kept memory from ref/kept.hex (b = 10 only) by $readmemh and force keyValid (no keygen)
#   --stall     a back-pressure pattern on the stream      --mutate   corrupt the first expected byte: must FAIL
#   --seedcheck after the stream: a changed seed byte drops keyValid and a sign is refused (err code 3)
#   --inject N  negative control N of the bench (1 done suppressed, 2 outLast early, 3 outLast never, 4 sweep stall, 5 late
#               output, 6 stale key after a seed load (needs --seedcheck), 7 data flip under stall (needs --stall), 8 done delayed past 200 cycles after the last byte): must FAIL
#   --msgflip K flips one bit of message byte K in the reference and the bench input (negative control, with --mutate absent)
#   --dumpkept F  (cold) write the kept memory after the keygen to F (reusable as ref/kept.hex of a warm run)
#   --ref DIR   reuse a reference directory made by `pqc-signer-ref dump` (default: made in OUTDIR/ref)
# Environment LIM / KLIM override the sign / keygen cycle limits (default 60000000 / 100000000; with --profile
# 300000000 / 600000000, since the shared-sponge profile top needs about 124.9 M keygen and 18.5 M sign cycles).
# Needs iverilog and vvp on PATH. Exit status 0 only if RESULT PASS and the verifier reference accepts (profile).
set -euo pipefail
HERE=$(cd "$(dirname "$0")" && pwd)
ROOT=$(cd "$HERE/../../.." && pwd)
die() { echo "run_signer: $*" >&2; exit 1; }
[ $# -ge 1 ] || { sed -n '2,20p' "$0"; exit 2; }
O=$1; shift
INJ=0; SEEDCHK=0; SV=; PROFILE=0; B=1; BD=14; H=1; NT=1; WARM=0; STALL=0; MUT=0; FLIP=; REF=; DUMPKEPT=; LAKE=${LAKE:-"kjob lake"}
while [ $# -gt 0 ]; do
  case "$1" in
    --sv) SV=$2; shift 2 ;; --profile) PROFILE=1; shift ;;
    --b) B=$2; shift 2 ;; --bd) BD=$2; shift 2 ;; --h) H=$2; shift 2 ;; --nt) NT=$2; shift 2 ;;
    --warm) WARM=1; shift ;; --stall) STALL=1; shift ;; --mutate) MUT=1; shift ;;
    --inject) INJ=$2; shift 2 ;; --seedcheck) SEEDCHK=1; shift ;;
    --msgflip) FLIP=$2; shift 2 ;; --ref) REF=$2; shift 2 ;; --dumpkept) DUMPKEPT=$2; shift 2 ;; --lake) LAKE=$2; shift 2 ;;
    *) die "unknown argument $1" ;;
  esac
done
if [ $PROFILE = 1 ]; then B=10; BD=10; H=5; NT=17; : "${SV:=/tmp/pqc_signer_profile.sv}"; : "${KLIM:=600000000}"; : "${LIM:=300000000}"; else : "${SV:=/tmp/pqc_signer_hw.sv}"; fi
command -v iverilog >/dev/null || die "iverilog not on PATH"; command -v vvp >/dev/null || die "vvp not on PATH"
[ -s "$SV" ] || die "no Verilog $SV"
mkdir -p "$O"; rm -f "$O/sim.log" "$O/verify.log" "$O/got.hex" "$O/tb.vvp" "$O/times.txt"
git -C "$ROOT" rev-parse HEAD > "$O/head.txt"
if [ -z "$REF" ]; then
  REF=$O/ref; rm -rf "$REF"
  ( cd "$ROOT" && $LAKE exe pqc-signer-ref dump "$REF" $B $BD $H $NT ${FLIP:+msgflip $FLIP} ) > "$O/refdump.log" 2>&1 || die "reference dump failed ($O/refdump.log)"
fi
[ -s "$REF/exp.hex" ] || die "no $REF/exp.hex"
EXP=$REF/exp.hex
if [ $MUT = 1 ]; then EXP=$O/exp_mut.hex; { echo "ff"; tail -n +2 "$REF/exp.hex"; } > "$EXP"; fi
# the hierarchical names in the generated Verilog (auto-named temporaries: found, not assumed)
TOP=$(grep -nE "^module (signerTop|signerProfile) " "$SV" | cut -d: -f1)
[ -n "$TOP" ] || die "top module not found in $SV"
KEPT=$(tail -n +"$TOP" "$SV" | grep -E "logic \[7:0\] [A-Za-z0-9_]+ \[0:65535\];" | sed -E 's/.*\] ([A-Za-z0-9_]+) \[0:65535\];.*/\1/') || true
# the banked kept memory (keygen --kept3: three 16,384 x 8 arrays): cold runs only; KEPT then names one bank so the bench compiles
# (+KEPT / +DUMPKEPT need the single 65,536-line array and are refused for a banked top)
BANKED=0
if [ -z "$KEPT" ]; then
  KB=$(tail -n +"$TOP" "$SV" | grep -E "logic \[7:0\] [A-Za-z0-9_]+ \[0:16383\];" | sed -E 's/.*\] ([A-Za-z0-9_]+) \[0:16383\];.*/\1/') || true
  if [ "$(echo "$KB" | grep -c .)" = 3 ]; then KEPT=$(echo "$KB" | head -1); BANKED=1; fi
fi
if [ $BANKED = 1 ]; then { [ $WARM = 0 ] && [ -z "$DUMPKEPT" ]; } || die "banked kept memory: --warm and --dumpkept are not supported"; fi
# keyValid is a wire of the top module: follow the assign chain to the register written with <=
KV=$(tail -n +"$TOP" "$SV" | grep -E "assign keyValid = " | sed -E 's/.*= ([A-Za-z0-9_]+);.*/\1/')
for _ in 1 2 3 4; do
  if tail -n +"$TOP" "$SV" | grep -qE "^\s*$KV <= "; then break; fi
  NX=$(tail -n +"$TOP" "$SV" | grep -E "assign $KV = [A-Za-z0-9_]+;" | head -1 | sed -E 's/.*= ([A-Za-z0-9_]+);.*/\1/')
  [ -n "$NX" ] || die "cannot follow keyValid chain at $KV"
  KV=$NX
done
tail -n +"$TOP" "$SV" | grep -qE "^\s*$KV <= " || die "keyValid register not found"
[ -n "$KEPT" ] && [ "$(echo "$KEPT" | wc -l)" = 1 ] || die "kept array not found in $SV"
# the keygen's own latched b (the read-port address map of kept depends on it): the 4-bit register of the top module whose
# next value is a plain two-way mux (start ? bIn : hold), found by this pattern (a warm run has to set it as the keygen would)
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
[ -n "$KGB" ] || die "keygen b register not found uniquely in $SV"
# the top's own b register (bkR: latched at kgStart only, read by layer 2): the 4-bit register whose next value is
# (cond ? bIn-port-or-constant : itself); a warm run has to set it as the keygen start would
KGB2=$(tail -n +"$TOP" "$SV" | python3 -I -c '
import re, sys
t = sys.stdin.read()
hits = []
for r in re.findall(r"logic \[3:0\] (_tmp_a_\d+) = 4.h0;", t):
    m = re.search(re.escape(r) + r" <= (_tmp_reg_input_\d+);", t)
    if not m: continue
    d = re.search(r"assign " + m.group(1) + r" = \(\w+ \? (_gen_bIn|4.d\d+) : (\w+)\);", t)
    if d: hits.append(r)
print(hits[0] if len(hits) == 1 else "")
')
[ -n "$KGB2" ] || die "top b register not found uniquely in $SV"
printf '`define KEPT %s\n`define KVALID %s\n`define KGB %s\n`define KGB2 %s\n' "$KEPT" "$KV" "$KGB" "$KGB2" > "$O/warm_names.svh"
{ sha256sum "$SV"; ( cd "$REF" && sha256sum *.hex ); } > "$O/sha256.txt"
{ iverilog -V 2>&1 || true; } | head -1 > "$O/iverilog.txt"
DEF=; [ $PROFILE = 1 ] && DEF=-DPROFILE
iverilog -g2012 $DEF -I "$O" -o "$O/tb.vvp" "$HERE/tb_signer.sv" "$SV" > "$O/iverilog.log" 2>&1 || die "iverilog failed ($O/iverilog.log)"
args=(+SEED="$REF/seed.hex" +MSG="$REF/msg.hex" +EXP="$EXP" +PK="$REF/pk.hex" +B=$B +BD=$BD +H=$H +NT=$NT +OUT="$O/got.hex" +STALL=$STALL +LIM=${LIM:-60000000} +KLIM=${KLIM:-100000000} +INJ=$INJ +SEEDCHK=$SEEDCHK)
[ $WARM = 1 ] && args+=(+KEPT="$REF/kept.hex")
[ -n "$DUMPKEPT" ] && args+=(+DUMPKEPT="$DUMPKEPT")
cp "$REF/pk.hex" "$O/pk.hex" 2>/dev/null || true
start=$(date +%s)
set +e
vvp -n "$O/tb.vvp" "${args[@]}" 2>&1 </dev/null | tee "$O/sim.log"
rc=${PIPESTATUS[0]}
set -e
echo "wall seconds $(( $(date +%s) - start ))" | tee "$O/times.txt"
grep -E "RESULT|ERROR" "$O/sim.log" | head -5 || true
ok=0; grep -q "RESULT PASS" "$O/sim.log" && [ $rc = 0 ] && ok=1
if [ $ok = 1 ] && [ -s "$O/got.hex" ]; then
  mkdir -p "$O/vf"; cp "$REF/pk.hex" "$REF/msg.hex" "$REF/exp.hex" "$O/got.hex" "$O/vf/"
  ( cd "$ROOT" && $LAKE exe pqc-signer-ref verify "$O/vf" ) 2>&1 | tee "$O/verify.log"
  grep -q "equals the reference stream: true" "$O/verify.log" || ok=0
fi
[ $ok = 1 ] && echo "RTL SignerTopHW: PASS" || { echo "RTL SignerTopHW: FAIL"; exit 1; }
