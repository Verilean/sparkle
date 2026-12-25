#!/usr/bin/env bash
# I/O boundary checker on the BitNet board top, with negative controls (notes/bitnet-tang20k/board-top.md).  Pinned tools:
#   nix develop path:fpga/tangNano20k/nix -c fpga/tangNano20k/controls/run_bitnet_controls.sh GEN OUT
# GEN = directory with the Sparkle-generated bitnet_gen_realkv.v, bitnet_uart_rx.v, bitnet_uart_tx.v (Tests/BitNet/BoardVerilog.lean), OUT = scratch directory
# outside the source tree.  Part A: the real top (board configuration (real model, KV cache in the SDRAM)) as committed.  Part B: negative controls on a STAND-IN for the generated
# sequencer (scripts/bitnet/gen_stub.v: same ports, registers only) because every control changes the wrapper only and the full netlist takes minutes.
# Flow: read_verilog, synth_gowin -nowidelut -top bitnet_top -json (as the PQC flow of pqc_narrow_build.sh).
set -euo pipefail
cd "$(dirname "$0")"
GEN=$(realpath "${1:?GEN dir}"); OUT=$(realpath -m "${2:?OUT dir}"); mkdir -p "$OUT"
CHK=../../../scripts/fpga/io_boundary.py; STUB=../../../scripts/bitnet/gen_stub.v
SRC=../bitnet_top.v; LINK=../bitnet_link.v; SPEC=../io/bitnet_top.spec.json
FAILED=0
synth() {  # $1 wrapper, $2 json, $3 full|stub
  local g="$GEN/bitnet_gen_realkv.v"; [ "$3" = stub ] && g="$STUB"
  yosys -q -p "read_verilog -sv $g $GEN/bitnet_uart_rx.v $GEN/bitnet_uart_tx.v; read_verilog -sv $LINK; read_verilog -sv $1; \
               synth_gowin -nowidelut -top bitnet_top -json $2" > "$2.log" 2>&1
}
expect() {  # $1 label, $2 json, $3 spec, $4 rule, $5 expected status
  local got
  got=$( { python3 -I $CHK "$2" "$3" || true; } | grep "^$4 " | head -1 | sed -E 's/^[^ ]+ \[[a-z]+\] ([A-Z]+):.*/\1/')
  if [ "$got" = "$5" ]; then echo "  ok   $1: $4 $got"; else echo "  FAIL $1: $4 ${got:-none} (expected $5)"; FAILED=1; fi
}
echo "== bitnet_top (full netlist, board configuration (real model, KV cache in the SDRAM))"
echo "  wrapper sha256 $(sha256sum "$SRC" | cut -d' ' -f1)  link sha256 $(sha256sum "$LINK" | cut -d' ' -f1)"
echo "  generated: $(cat $GEN/bitnet_gen_realkv.v $GEN/bitnet_uart_rx.v $GEN/bitnet_uart_tx.v | sha256sum | cut -d' ' -f1)"
synth "$SRC" "$OUT/bitnet_top.json" full
echo "  netlist sha256 $(sha256sum "$OUT/bitnet_top.json" | cut -d' ' -f1)"
python3 -I $CHK "$OUT/bitnet_top.json" "$SPEC" || true
for r in C1 C2 C5 C6; do expect "as committed" "$OUT/bitnet_top.json" "$SPEC" $r PASS; done
echo "== negative controls (stand-in sequencer)"
synth "$SRC" "$OUT/stub.json" stub
for r in C1 C2 C5 C6; do expect "stand-in, as committed" "$OUT/stub.json" "$SPEC" $r PASS; done
variant() { sed -E "$2" "$3" > "$4"; cmp -s "$3" "$4" && { echo "  FAIL variant $1 changed nothing"; FAILED=1; } || true; }
ctl() {  # $1 name, $2 sed script, $3 label, rest: rules that must FAIL
  local n=$1 sedscr=$2 label=$3; shift 3
  variant "$n" "$sedscr" "$SRC" "$OUT/bitnet_top_$n.v"
  synth "$OUT/bitnet_top_$n.v" "$OUT/$n.json" stub
  for r in "$@"; do expect "$label" "$OUT/$n.json" "$SPEC" $r FAIL; done
}
ctl syncassert "s/or posedge press\\) if \\(press\\) begin r1/) if (press) begin r1/" "press reaches the reset register synchronously through logic (no async assert)" C5 C6
ctl nolock "s/ & \\(lcnt == LKN\\)//" "release gate without the LOCK count" C6
ctl nodebounce "s/\\(dcnt == DBN\\) & //" "release gate without the debounce count" C6
ctl nocapture "s/ & ~p2;/;/" "release gate without the press-capture term" C6
ctl onestage "s/wire rst_core = r2;/wire rst_core = r1;/" "one release stage" C6
ctl rawbutton "s/wire rst_core = r2;/wire rst_core = ~rst;/" "raw button as the core reset" C5 C6
ctl lockraw "s/if \\(!lock_s\\[1\\]\\) lcnt/if (!lock) lcnt/" "LOCK read directly by the counter" C5 C6
ctl lockled "s/lk_busy, lock_s\\[1\\]\\}/lk_busy, lock}/" "LOCK also drives an LED pin directly (not behind the synchroniser)" C5
ctl rx1 "s/rxsync <= \\{rxsync\\[0\\], uart_rx_line\\}/rxsync <= {uart_rx_line, uart_rx_line}/" "one RX stage" C1
[ $FAILED = 0 ] && echo "bitnet controls: ALL PASS" || { echo "bitnet controls: FAIL"; exit 1; }
