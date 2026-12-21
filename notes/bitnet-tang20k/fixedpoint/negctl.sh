#!/bin/bash
# Negative controls for input identity / fail-closed behaviour. usage: negctl.sh INPUT_DIR   (run from this directory; fast, no sweep)
# Each control must be REFUSED (non-zero exit); the positive control must pass. Exits non-zero if any control behaves wrongly.
set -uo pipefail
I=${1:?usage: negctl.sh INPUT_DIR}; D=$(pwd); T=$(mktemp -d); trap 'rm -rf "$T"' EXIT; fail=0
expect() { # expect WANT_NONZERO(1|0) NAME CMD...
  local want=$1 name=$2; shift 2; "$@" >"$T/out" 2>"$T/err"; local rc=$?
  { [ "$want" = 1 ] && [ $rc -ne 0 ]; } || { [ "$want" = 0 ] && [ $rc -eq 0 ]; } && r=PASS || { r=WRONG; fail=1; }
  echo "[$r] $name: exit=$rc (wanted $([ $want = 1 ] && echo non-zero || echo zero)); stderr: $(head -c 300 "$T/err" | tr '\n' ' ')"
}
# scratch copy of the code + evidence so the controls can alter inputs without touching the repo
mkdir -p "$T/w/fixedpoint" "$T/w/evidence"; cp *.py *.sh "$T/w/fixedpoint/"; cp ../evidence/SHA256SUMS ../evidence/tiecheck_torch2.11.txt "$T/w/evidence/"
# 1. run_all.sh: wrong model / missing model / altered tie-check log must stop before any computation
mkdir "$T/badmodel" "$T/emptydir"; head -c 1000 /dev/urandom > "$T/badmodel/model_packed.bin"
(cd "$T/w/fixedpoint" && expect 1 "run_all wrong model hash" bash run_all.sh "$T/badmodel"; ls refjson.txt main.jsonl 2>/dev/null | sed 's/^/  (output file present after refusal: /;s/$/)/')
(cd "$T/w/fixedpoint" && expect 1 "run_all missing model file" bash run_all.sh "$T/emptydir")
echo "tampered" >> "$T/w/evidence/tiecheck_torch2.11.txt"
(cd "$T/w/fixedpoint" && expect 1 "run_all tie-check log hash != evidence/SHA256SUMS" bash run_all.sh "$I")
(cd "$T/w/fixedpoint" && ls refjson.txt main.jsonl >/dev/null 2>&1 && echo "[WRONG] outputs were written before the check" && fail=1 || echo "[PASS] no output file written by any refused run_all")
cp ../evidence/tiecheck_torch2.11.txt "$T/w/evidence/"
# 2. evalfx.py float cache fingerprint (FX_CACHE_STRICT=1: refuse instead of recompute; no spec given, so nothing is computed after the cache check)
mkcache() { # mkcache DIR PATH [nofp]: dummy cache carrying the fingerprint of the code in DIR
  (cd "$1/fixedpoint" && python3 -I -c "
import sys; sys.path.insert(0,'.'); sys.argv=['evalfx.py','$I','../evidence/tiecheck_torch2.11.txt','$2','$T/o.jsonl']
import numpy as np, evalfx
kw = {} if '${3:-}' == 'nofp' else {'fingerprint': np.array(evalfx.fingerprint())}
np.savez('$2', lg0=np.zeros(1), **kw)")
}
ev() { (cd "$T/w/fixedpoint" && FX_CACHE_STRICT=1 python3 -I evalfx.py "$I" ../evidence/tiecheck_torch2.11.txt "$1" "$T/o.jsonl"); }
mkcache "$T/w" "$T/c_good.npz"; expect 0 "evalfx cache with matching fingerprint accepted (positive control)" ev "$T/c_good.npz"
mkcache "$T/w" "$T/c_old.npz" nofp; expect 1 "evalfx legacy cache without fingerprint" ev "$T/c_old.npz"
cp "$T/c_good.npz" "$T/c_stale.npz"; echo "# edited" >> "$T/w/fixedpoint/fref.py"; expect 1 "evalfx cache built before fref.py changed (stale code)" ev "$T/c_stale.npz"
cp ../evidence/tiecheck_torch2.11.txt /dev/null; cp "$D/fref.py" "$T/w/fixedpoint/fref.py"
mkdir "$T/badmodel2"; cp "$I/model_packed.bin" "$T/badmodel2/"; printf 'x' >> "$T/badmodel2/model_packed.bin"
(cd "$T/w/fixedpoint" && FX_CACHE_STRICT=1 python3 -I evalfx.py "$T/badmodel2" ../evidence/tiecheck_torch2.11.txt "$T/c_good.npz" "$T/o.jsonl" >"$T/out" 2>"$T/err"; rc=$?; { [ $rc -ne 0 ] && echo "[PASS] evalfx cache from a different model file: exit=$rc; $(head -c 120 "$T/err"| tr '\n' ' ')"; } || { echo "[WRONG] accepted cache of other model"; exit 9; }) || fail=1
# 3. verify_exact.py: forced mismatch (perturbed integer path) must exit non-zero; unperturbed must exit zero
(cd "$D" && VERIFY_EXACT_TOKENS=2 VERIFY_EXACT_PERTURB=1 expect 1 "verify_exact with a deliberately perturbed int64 path" python3 -I verify_exact.py "$I")
(cd "$D" && VERIFY_EXACT_TOKENS=2 expect 0 "verify_exact unperturbed, 2 tokens (positive control)" python3 -I verify_exact.py "$I")
echo; [ $fail = 0 ] && echo "negctl: ALL CONTROLS BEHAVED AS REQUIRED" || echo "negctl: SOME CONTROL WRONG"; exit $fail
