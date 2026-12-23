#!/usr/bin/env bash
# I/O boundary checker on the synthesised netlists of the PQC board tops, with negative controls
# (notes/pqc/io-boundary-top.md). Pinned tools:
#   nix develop path:fpga/tangNano20k/nix -c fpga/tangNano20k/controls/run_pqc_controls.sh GEN OUT
# GEN = directory with the Sparkle-generated pqc_*.v and pqc_narrow_*.v (Tests/PQC/PqcBoard[Narrow]Verilog.lean
#       write them to fpga/tangNano20k/build), OUT = a directory for the netlists (not in the source tree).
# Flow as in pqc_build.sh / pqc_narrow_build.sh: read_verilog, synth_gowin -nowidelut -top TOP -json.
set -euo pipefail
cd "$(dirname "$0")"
GEN=$(realpath "${1:?GEN dir}"); OUT=$(realpath -m "${2:?OUT dir}"); mkdir -p "$OUT"
CHK=../../../scripts/fpga/io_boundary.py
FAILED=0
synth() {  # $1 wrapper file, $2 top, $3 prefix (pqc | pqc_narrow), $4 json
  yosys -q -p "read_verilog -sv $GEN/$3_frame.v $GEN/$3_uart_rx.v $GEN/$3_uart_tx.v; read_verilog -sv $1; \
               synth_gowin -nowidelut -top $2 -json $4" > "$4.log" 2>&1
}
expect() {  # $1 label, $2 json, $3 spec, $4 rule, $5 expected status
  local got
  got=$( { python3 -I $CHK "$2" "$3" || true; } | grep "^$4 " | head -1 | sed -E 's/^[^ ]+ \[[a-z]+\] ([A-Z]+):.*/\1/')
  if [ "$got" = "$5" ]; then echo "  ok   $1: $4 $got"; else echo "  FAIL $1: $4 ${got:-none} (expected $5)"; FAILED=1; fi
}
variant() {  # $1 name, $2 sed script, $3 source wrapper, $4 out wrapper
  sed -E "$2" "$3" > "$4"
  cmp -s "$3" "$4" && { echo "  FAIL variant $1 changed nothing"; FAILED=1; } || true
}
for T in pqc_top:pqc pqc_narrow_top:pqc_narrow; do
  TOP=${T%%:*}; PFX=${T##*:}; SRC=../$TOP.v; SPEC=../io/$TOP.spec.json
  echo "== $TOP"
  echo "  source sha256 $(sha256sum "$SRC" | cut -d' ' -f1)  generated: $(cat $GEN/${PFX}_frame.v $GEN/${PFX}_uart_rx.v $GEN/${PFX}_uart_tx.v | sha256sum | cut -d' ' -f1)"
  synth "$SRC" "$TOP" "$PFX" "$OUT/$TOP.json"
  echo "  netlist sha256 $(sha256sum "$OUT/$TOP.json" | cut -d' ' -f1)"
  for r in C1 C2 C5 C6; do expect "as committed" "$OUT/$TOP.json" "$SPEC" $r PASS; done
  # the committed (asynchronous-assert) netlist must NOT satisfy the fully synchronous rules C3/C4: they are not relaxed
  python3 -I - "$SPEC" "$OUT/${TOP}_legacy.spec.json" <<'PY'
import json, sys
s = json.load(open(sys.argv[1])); r = s["rules"]
r["C3"] = {"level": "required", "reset_net": "rst_core"}
r["C4"] = {"level": "required", "reset_net": "rst_core", "pll_type": "rPLL", "por_net": "dcnt[0]", "button_sync_net": "p2_DFFP_Q", "button_active": "high"}
del r["C6"]; r["C5"] = {"level": "required"}
json.dump(s, open(sys.argv[2], "w"))
PY
  for r in C3 C4 C5; do expect "async-assert netlist under the fully synchronous rules" "$OUT/$TOP.json" "$OUT/${TOP}_legacy.spec.json" $r FAIL; done
  # negative controls: each variant of the wrapper must fail the listed rules
  ctl() {  # $1 name, $2 sed script, $3 label, rest: rules that must FAIL
    local n=$1 sedscr=$2 label=$3; shift 3
    variant "$n" "$sedscr" "$SRC" "$OUT/${TOP}_$n.v"
    synth "$OUT/${TOP}_$n.v" "$TOP" "$PFX" "$OUT/${TOP}_$n.json"
    for r in "$@"; do expect "$label" "$OUT/${TOP}_$n.json" "$SPEC" $r FAIL; done
  }
  ctl syncassert "s/or posedge press\\) if \\(press\\) begin r1/) if (press) begin r1/" "press reaches the reset register synchronously through logic (no async assert)" C5 C6
  ctl nolock "s/ & \\(lcnt == LKN\\)//" "release gate without the LOCK count" C6
  ctl nodebounce "s/\\(dcnt == DBN\\) & //" "release gate without the debounce count" C6
  ctl nocapture "s/ & ~p2;/;/" "release gate without the press-capture term" C6
  ctl onestage "s/wire rst_core = r2;/wire rst_core = r1;/" "one release stage" C6
  ctl rawbutton "s/wire rst_core = r2;/wire rst_core = ~rst;/" "raw button as the core reset (old wrapper)" C5 C6
  ctl lockraw "s/if \\(!lock_s\\[1\\]\\) lcnt/if (!lock) lcnt/" "LOCK read directly by the counter" C5 C6
  variant rx-one-stage "s/rxsync <= \\{rxsync\\[0\\], uart_rx_line\\}/rxsync <= {uart_rx_line, uart_rx_line}/" "$SRC" "$OUT/${TOP}_rx1.v"
  synth "$OUT/${TOP}_rx1.v" "$TOP" "$PFX" "$OUT/${TOP}_rx1.json"
  expect "one RX stage" "$OUT/${TOP}_rx1.json" "$SPEC" C1 FAIL
done
[ $FAILED = 0 ] && echo "pqc controls: ALL PASS" || { echo "pqc controls: FAIL"; exit 1; }
