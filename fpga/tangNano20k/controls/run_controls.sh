#!/usr/bin/env bash
# Controls of the I/O boundary checker on real netlists (notes/fpga/io-boundary-plan.md §3).
# Needs the pinned tools: nix develop path:fpga/tangNano20k/nix -c fpga/tangNano20k/controls/run_controls.sh
# Reads fpga/tangNano20k/build/matvec.v (lake env lean fpga/tangNano20k/GenMatVecSynth.lean).
set -euo pipefail
cd "$(dirname "$0")"
B=../build; S=../io/matvec_top.spec.json; CHK=../../../scripts/fpga/io_boundary.py
mkdir -p $B/controls
synth() {  # $1 = wrapper file, $2 = output json
  yosys -q -p "read_verilog -sv $B/matvec.v; read_verilog -sv $1; synth_gowin -top matvec_top -json $2" > /dev/null
}
expect() {  # $1 = name, $2 = json, $3 = rule, $4 = expected status, $5 = spec
  local got
  got=$( { python3 -I $CHK "$2" "$5" || true; } | grep "^$3 " | head -1 | sed -E 's/^[^ ]+ \[[a-z]+\] ([A-Z]+):.*/\1/')
  if [ "$got" = "$4" ]; then echo "  ok   $1: $3 $got"; else echo "  FAIL $1: $3 $got (expected $4)"; FAILED=1; fi
}
FAILED=0
synth ../matvec_top.v $B/controls/as_is.json
synth matvec_top_rx1.v $B/controls/rx1.json
synth matvec_top_txlogic.v $B/controls/txlogic.json
synth matvec_top_fixed.v $B/controls/fixed.json
python3 - "$S" "$B/controls/fixed.spec.json" <<'PY'
import json, sys
s = json.load(open(sys.argv[1]))
s["rules"]["C4"].update({"button_sync_net": "btn_s[1]", "button_active": "low"})
json.dump(s, open(sys.argv[2], "w"), indent=2)
PY
FS=$B/controls/fixed.spec.json
expect "as is" $B/controls/as_is.json C1 PASS $S
expect "as is" $B/controls/as_is.json C2 PASS $S
expect "as is" $B/controls/as_is.json C3 FAIL $S
expect "as is" $B/controls/as_is.json C4 FAIL $S
expect "one RX stage" $B/controls/rx1.json C1 FAIL $S
expect "TX through logic" $B/controls/txlogic.json C2 FAIL $S
expect "fixed reset" $B/controls/fixed.json C1 PASS $FS
expect "fixed reset" $B/controls/fixed.json C2 PASS $FS
expect "fixed reset" $B/controls/fixed.json C3 PASS $FS
expect "fixed reset" $B/controls/fixed.json C4 PASS $FS
# bounded functional control of the fixed wrapper's reset (stubs for the PLL and the core)
iverilog -g2012 -o $B/controls/reset_tb.vvp reset_tb.v stubs.v matvec_top_fixed.v
for r in 0 1 2 3 4 5; do
  out=$(vvp -n $B/controls/reset_tb.vvp +RUN=$r | grep -E "^run ")
  echo "  $out"; case "$out" in *PASS*) ;; *) FAILED=1 ;; esac
done
# negative control of the functional check: the as-is wrapper does not follow the template
iverilog -g2012 -o $B/controls/reset_tb_asis.vvp reset_tb.v stubs.v ../matvec_top.v
out=$(vvp -n $B/controls/reset_tb_asis.vvp +RUN=1 | grep -E "^run ")
case "$out" in *FAIL*) echo "  ok   as-is wrapper fails the reset model: $out" ;; *) echo "  FAIL as-is wrapper passed the reset model: $out"; FAILED=1 ;; esac
[ $FAILED = 0 ] && echo "controls: ALL PASS" || { echo "controls: FAIL"; exit 1; }
