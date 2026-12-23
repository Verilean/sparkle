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
  for r in C1 C2 C3 C4 C5; do expect "as committed" "$OUT/$TOP.json" "$SPEC" $r PASS; done
  # negative controls
  variant unsync-reset "s/^    reg rst_core = 1'b1;/    wire rst_core = por | ~rst;/; /rst_core <= /d" "$SRC" "$OUT/${TOP}_unsync.v"
  synth "$OUT/${TOP}_unsync.v" "$TOP" "$PFX" "$OUT/${TOP}_unsync.json"
  for r in C3 C4 C5; do expect "unsynchronised reset button (rst_core = por | ~rst)" "$OUT/${TOP}_unsync.json" "$SPEC" $r FAIL; done
  variant lock-unused "s/rst_core <= ~lock_s\[1\] \| por/rst_core <= por/" "$SRC" "$OUT/${TOP}_nolock.v"
  synth "$OUT/${TOP}_nolock.v" "$TOP" "$PFX" "$OUT/${TOP}_nolock.json"
  expect "LOCK unused" "$OUT/${TOP}_nolock.json" "$SPEC" C4 FAIL
  variant lock-raw "s/rst_core <= ~lock_s\[1\] \| por/rst_core <= ~lock | por/" "$SRC" "$OUT/${TOP}_lockraw.v"
  synth "$OUT/${TOP}_lockraw.v" "$TOP" "$PFX" "$OUT/${TOP}_lockraw.json"
  for r in C3 C4 C5; do expect "LOCK straight into the reset logic" "$OUT/${TOP}_lockraw.json" "$SPEC" $r FAIL; done
  variant rx-one-stage "s/rxsync <= \{rxsync\[0\], uart_rx_line\}/rxsync <= {uart_rx_line, uart_rx_line}/" "$SRC" "$OUT/${TOP}_rx1.v"
  synth "$OUT/${TOP}_rx1.v" "$TOP" "$PFX" "$OUT/${TOP}_rx1.json"
  expect "one RX stage" "$OUT/${TOP}_rx1.json" "$SPEC" C1 FAIL
done
[ $FAILED = 0 ] && echo "pqc controls: ALL PASS" || { echo "pqc controls: FAIL"; exit 1; }
