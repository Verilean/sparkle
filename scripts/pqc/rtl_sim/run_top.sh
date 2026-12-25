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
# probe: one register of the Keccak core (generated submodule) that has an asynchronous clear (always_ff @(posedge clk or posedge rst))
KR=$(awk '/always_ff @\(posedge clk or posedge rst\)/{f=1;next} f&&/<=/{print $1; exit}' "$GEN/${P}_frame.v")
KI=$(grep -o '_tmp_inst_[A-Za-z0-9_]*_[0-9]*' "$GEN/${P}_frame.v" | grep -E 'wKeccak' | head -1)
[ -n "$KR" ] && [ -n "$KI" ] || { echo "no asynchronous-clear probe register found" >&2; exit 2; }
KP="-DKPROBE=$KI.$KR"
iverilog -g2012 -DTOP="$TOP" $KP -o "$D/short.vvp" "$H/tb_top.sv" "$W/$TOP.v" "$GEN/${P}_frame.v" "$RX" "$GEN/${P}_uart_tx.v"
fail=0
run() { out=$(vvp -n "$@" 2>&1); echo "$out" | grep -E "^(ok|FAIL|RESULT|accept|reject|reset released|S[0-9]+ (last|glitch|clock|note|LOCK)|M[12] )" ; case "$out" in *"RESULT PASS"*) ;; *) fail=1 ;; esac; }
echo "== $TOP: reset, LOCK, error frames, glitches (BD=116)"; run "$D/short.vvp"
# controls: the bench must FAIL on a top that ignores LOCK and on one that uses the raw button (the old wrapper)
ctl() {  # $1 label, $2 sed script
  sed -E "$2" "$W/$TOP.v" > "$D/ctl_$TOP.v"; cmp -s "$W/$TOP.v" "$D/ctl_$TOP.v" && { echo "FAIL control $1 changed nothing"; fail=1; return; }
  iverilog -g2012 -DTOP="$TOP" $KP -o "$D/ctl.vvp" "$H/tb_top.sv" "$D/ctl_$TOP.v" "$GEN/${P}_frame.v" "$RX" "$GEN/${P}_uart_tx.v"
  case "$(vvp -n "$D/ctl.vvp" +TMO=40000000 2>&1)" in *"RESULT FAIL"*) echo "ok   control $1: the bench fails it" ;; *) echo "FAIL control $1: the bench passed it"; fail=1 ;; esac
}
ctl "LOCK count removed from the release gate" "s/wire gate = \\(dcnt == DBN\\) & \\(lcnt == LKN\\) & ~p2;/wire gate = (dcnt == DBN) \& ~p2;/"
ctl "debounce removed from the release gate" "s/wire gate = \\(dcnt == DBN\\) & \\(lcnt == LKN\\) & ~p2;/wire gate = (lcnt == LKN) \& ~p2;/"
ctl "press is synchronous (no asynchronous assert)" "s/always @\\(posedge clk_div or posedge press\\) if \\(press\\) begin r1/always @(posedge clk_div) if (press) begin r1/"
ctl "raw button as the core reset (old wrapper)" "s/wire rst_core = r2;/wire rst_core = ~rst;/"
# controls of the bench itself: unknown values must fail (check(X), check(Z), X / Z injected into a sampled UART data bit)
xctl() {  # $1 label, rest: plusargs
  l=$1; shift
  case "$(vvp -n "$D/short.vvp" +TMO=40000000 "$@" 2>&1)" in *"RESULT FAIL"*) echo "ok   control $l: the bench fails it" ;; *) echo "FAIL control $l: the bench passed it"; fail=1 ;; esac
}
xctl "check(X)" +CHECKX; xctl "check(Z)" +CHECKZ; xctl "X in a UART data bit" +INJ=x; xctl "Z in a UART data bit" +INJ=z
BD=116; [ "$MODE" = short ] && BD=16
iverilog -g2012 -DTOP="$TOP" $KP -Ptb.BD=$BD -o "$D/ver.vvp" "$H/tb_top.sv" "$W/$TOP.v" "$GEN/${P}_frame.v" "$RX" "$GEN/${P}_uart_tx.v"
echo "== $TOP: VERIFY accept and reject at BD=$BD"; run "$D/ver.vvp" +ACC="$D/accept_std.hex" +REJ="$D/reject_reversed.hex" +EXPECT_KSTATE
[ $fail = 0 ] && echo "RTL top $TOP: ALL PASS" || { echo "RTL top $TOP: FAIL"; exit 1; }
