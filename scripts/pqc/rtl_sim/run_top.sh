#!/usr/bin/env bash
# RTL simulation of the whole PQC board top (UART RX -> frame -> UART TX) with reset and LOCK sequencing
# (scripts/pqc/rtl_sim/tb_top.sv, notes/pqc/io-boundary-top.md).
#   1. lake build Tests.PQC.PqcBoardVerilog Tests.PQC.PqcBoardNarrowVerilog      # writes fpga/tangNano20k/build/pqc[_narrow]_{frame,uart_rx,uart_tx}.v
#   2. nix develop path:fpga/tangNano20k/nix -c scripts/pqc/rtl_sim/run_top.sh GENDIR [pqc_top|pqc_narrow_top] [short|full]
# short: serial line at BD=16 (17 cycles per bit) for the VERIFY accept and reject; full: BD=116 as on the board.
# The reset, LOCK, error-frame and glitch sections always run at BD=116. RXV=<file> uses another UART RX module
# (control: the receiver without the start-bit re-check; the glitch section must then fail).
set -euo pipefail
GEN=$(realpath "${1:?generated Verilog dir}"); TOP=${2:-pqc_top}; MODE=${3:-short}
H=$(cd "$(dirname "$0")" && pwd); W=$H/../../../fpga/tangNano20k
case "$TOP" in pqc_top) P=pqc ;; pqc_narrow_top) P=pqc_narrow ;; *) echo "unknown top $TOP" >&2; exit 2 ;; esac
D=$(mktemp -d); trap 'rm -rf "$D"' EXIT
python3 -I "$H/make_vectors.py" "$D"
RX=${RXV:-$GEN/${P}_uart_rx.v}
iverilog -g2012 -DTOP="$TOP" -o "$D/short.vvp" "$H/tb_top.sv" "$W/$TOP.v" "$GEN/${P}_frame.v" "$RX" "$GEN/${P}_uart_tx.v"
fail=0
run() { out=$(vvp -n "$@" 2>&1); echo "$out" | grep -E "^(ok|FAIL|RESULT|accept|reject|reset released)" ; case "$out" in *"RESULT PASS"*) ;; *) fail=1 ;; esac; }
echo "== $TOP: reset, LOCK, error frames, glitches (BD=116)"; run "$D/short.vvp"
# controls: the bench must FAIL on a top that ignores LOCK and on one that uses the raw button (the old wrapper)
ctl() {  # $1 label, $2 sed script
  sed -E "$2" "$W/$TOP.v" > "$D/ctl_$TOP.v"; cmp -s "$W/$TOP.v" "$D/ctl_$TOP.v" && { echo "FAIL control $1 changed nothing"; fail=1; return; }
  iverilog -g2012 -DTOP="$TOP" -o "$D/ctl.vvp" "$H/tb_top.sv" "$D/ctl_$TOP.v" "$GEN/${P}_frame.v" "$RX" "$GEN/${P}_uart_tx.v"
  case "$(vvp -n "$D/ctl.vvp" 2>&1)" in *"RESULT FAIL"*) echo "ok   control $1: the bench fails it" ;; *) echo "FAIL control $1: the bench passed it"; fail=1 ;; esac
}
ctl "LOCK unused" "s/rst_core <= ~lock_s\\[1\\] \\| por/rst_core <= por/"
ctl "raw button, no LOCK (old wrapper)" "s/^    reg rst_core = 1'b1;/    wire rst_core = por | ~rst;/; /rst_core <= /d"
BD=116; [ "$MODE" = short ] && BD=16
iverilog -g2012 -DTOP="$TOP" -Ptb.BD=$BD -o "$D/ver.vvp" "$H/tb_top.sv" "$W/$TOP.v" "$GEN/${P}_frame.v" "$RX" "$GEN/${P}_uart_tx.v"
echo "== $TOP: VERIFY accept and reject at BD=$BD"; run "$D/ver.vvp" +ACC="$D/accept_std.hex" +REJ="$D/reject_reversed.hex"
[ $fail = 0 ] && echo "RTL top $TOP: ALL PASS" || { echo "RTL top $TOP: FAIL"; exit 1; }
