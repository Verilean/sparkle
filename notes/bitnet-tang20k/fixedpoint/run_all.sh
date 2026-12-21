#!/bin/bash
# usage: run_all.sh INPUT_DIR   (run from this directory; python3 with numpy only; writes *.jsonl and *.txt here)
set -e
I=$1; PY="python3 -I"; TIE=../evidence/tiecheck_torch2.11.txt; C=${CACHE:-/tmp/fxref_float_cache.npz}
sha256sum "$I/model_packed.bin" | grep -q 48083ec5aac44ff28dbc50525802ce90740b3bc42eafd7e792e3609fae2075da && echo "model sha256 ok"
$PY refjson.py "$I" > refjson.txt
rm -f main.jsonl sweep_default.jsonl sweep_rec.jsonl
WIDE="XW=40,HW=40,QKW=40,UW=40,U2W=40,YW=40,SW=40,LW=40"
HI="RS_T=10,RS_O=22,RC_T=10,RC_O=22,EX_T=10,EX_O=20,FR=18,FH=16,FQ=14,FU=16,FU2=16,FY=16,FS=12,ZB=24,WF=16,CB=16,$WIDE"
$PY evalfx.py "$I" $TIE $C main.jsonl default: rec@rec: hiprec:$HI hiprec_exactdiv:RC_EXACT=1,$HI rec_exactdiv@rec:RC_EXACT=1 > main.txt
a=()
for t in 2 3 4 6 8; do a+=(exp_T$t:EX_T=$t); done; for o in 8 10 12 14 20; do a+=(exp_O$o:EX_O=$o); done
a+=(exp_nointerp_T6:EX_I=0 exp_nointerp_T8:EX_I=0,EX_T=8 exp_nointerp_T10:EX_I=0,EX_T=10)
for t in 2 3 4 5 8; do a+=(rs_T$t:RS_T=$t); done; for o in 8 10 12 14 20; do a+=(rs_O$o:RS_O=$o); done
a+=(rs_nointerp_T6:RS_I=0 rs_nointerp_T8:RS_I=0,RS_T=8 rs_nointerp_T10:RS_I=0,RS_T=10)
for t in 3 4 8; do a+=(rc_T$t:RC_T=$t); done; a+=(rc_O10:RC_O=10 rc_nointerp_T8:RC_I=0,RC_T=8)
for f in 8 10 12 14 18; do a+=(FR$f:FR=$f); done; for f in 8 10 12 16; do a+=(FH$f:FH=$f); done
for f in 6 8 10 14; do a+=(FQ$f:FQ=$f); done; for f in 6 8 12 14; do a+=(FS$f:FS=$f); done
for f in 10 12 16; do a+=(FU$f:FU=$f,FU2=$f); done; for f in 10 12 16; do a+=(FY$f:FY=$f); done
a+=(QB6:QB=6 QB12:QB=12 KVB6:KVB=6 KVB12:KVB=12 QKV12:QB=12,KVB=12 CB10:CB=10 CB12:CB=12 CB16:CB=16 ZB14:ZB=14 ZB16:ZB=16 WF8:WF=8 WF16:WF=16 WS8:WS=8 WS16:WS=16 GB12:GB=12 GB16:GB=16)
# (default-base sweeps run with wide registers so that saturation does not confound the width under test)
w=(); for s in "${a[@]}"; do w+=("${s},$WIDE"); done
$PY evalfx.py "$I" $TIE $C sweep_default.jsonl "${w[@]}" > sweep_default.txt
# focused sweeps around the recommended setting (registers = recommended widths, so saturation would show up in 'sat')
b=()
for o in 6 8 10 12 16; do b+=(exp_O$o@rec:EX_O=$o); done; for t in 1 2 3 4 6; do b+=(exp_T$t@rec:EX_T=$t); done
for o in 6 8 10 12 16; do b+=(rs_O$o@rec:RS_O=$o); done; for t in 1 2 3 4 6; do b+=(rs_T$t@rec:RS_T=$t); done
for f in 4 6 8 10 12; do b+=(FQ$f@rec:FQ=$f); done; for f in 6 8 10 12; do b+=(FH$f@rec:FH=$f); done
for f in 8 10 12 14; do b+=(FR$f@rec:FR=$f,XW=$((19+f-12))); done
for k in 5 6 7 8 10; do b+=(KVB$k@rec:KVB=$k); done; for k in 5 6 7 8 10; do b+=(QB$k@rec:QB=$k); done
for f in 6 8 10 12; do b+=(FS$f@rec:FS=$f); done
$PY evalfx.py "$I" $TIE $C sweep_rec.jsonl "${b[@]}" > sweep_rec.txt
$PY summarise.py > summary.txt
