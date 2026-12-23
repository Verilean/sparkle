#!/usr/bin/env bash
# Whole-top RTL test of the BitNet board top (notes/bitnet-tang20k/board-top.md).  Pinned tools: nix develop path:fpga/tangNano20k/nix -c scripts/bitnet/rtl_sim/run_top.sh GEN OUT [short|full|load|controls]
#   GEN : directory with the Sparkle-generated bitnet_gen_smallkv.v (`bitnetGenSmallKv`: the board's structure, KV cache in the SDRAM), bitnet_uart_rx.v, bitnet_uart_tx.v (Tests/BitNet/BoardVerilog.lean)
#   OUT : a scratch directory outside the source tree
#   controls: four runs of the first case that must each END WITH FAIL (inverted weight words in the image, corrupted expected response, SDRAM model stricter by one tRCD cycle, expected tokens of another prompt length)
#   load: the whole synthetic image loaded over the UART (LOAD frames) into an EMPTY SDRAM model (no $readmemh), CHECKSUM of the whole image, READBACK, then the generation of the first case
#   (bit period 8 cycles); controls also run a 64-word load (ok / one corrupted byte / one frame not written) whose checksum must match / must not match
#   short: bit period 16 clock cycles, all cases, reset/LOCK/glitch sections;  full: bit period of the board (115200 baud at the board clock), two cases
set -euo pipefail
HERE=$(cd "$(dirname "$0")" && pwd); ROOT=$(cd "$HERE/../../.." && pwd)
GEN=$(realpath "${1:?GEN dir}"); OUT=$(realpath -m "${2:?OUT dir}"); MODE=${3:-short}
mkdir -p "$OUT/vec"
IMG="$ROOT/Tests/BitNet/golden/layer_seq_sdram/image.txt"
python3 -I "$HERE/make_vectors.py" "$ROOT/notes/bitnet-tang20k/generate/pc_host.py" "$OUT/vec" "$IMG" 48
if [ "$MODE" = full ]; then BD=859; FULL=1; PRE=1; elif [ "$MODE" = load ]; then BD=7; FULL=3; PRE=0; else BD=15; FULL=0; PRE=1; fi
build() {  # $1 name, $2 FULL, $3 image, $4 extra iverilog args
  iverilog -g2012 -DBITNET_SMALLKV -Ptb_top.MAXP=48 -o "$OUT/sim_$1.vvp" -I "$OUT/vec" -DIMAGE="\"$3\"" -DLCFILE="\"$OUT/vec/cases_lc_ok.svh\"" -Ptb_top.BD=$BD -Ptb_top.FULL=$2 $4 \
    "$HERE/tb_top.sv" "$HERE/sdram_model.v" "$ROOT/fpga/tangNano20k/bitnet_top.v" "$ROOT/fpga/tangNano20k/bitnet_link.v" "$HERE/gowin_ram_sim.v" \
    "$GEN/bitnet_gen_smallkv.v" "$GEN/bitnet_uart_rx.v" "$GEN/bitnet_uart_tx.v"
}
if [ "$MODE" = controls ]; then
  BD=15; ok=1
  # 0: the unmodified one-case run must PASS (so a FAIL below is the control's doing)
  build c0 2 "$IMG" ""; vvp -n "$OUT/sim_c0.vvp" | tee "$OUT/run_c0.log" | grep -E "^(PASS|FAIL|SUMMARY)"; grep -q "ALL PASS" "$OUT/run_c0.log" || { echo "control baseline did not pass"; exit 1; }
  # 1: every weight word of layer 0 / q (words 416..815) and layer 0 / up (words 2176..2975) of the image inverted (TableSmall addresses 1664 and 8704 bytes);
  #    one flipped word is not enough: the bench compares the 6 generated tokens, not every intermediate vector (the Lean test does)
  python3 -I - "$IMG" "$OUT/image_bad.txt" <<'PY'
import sys
w = open(sys.argv[1]).read().split()
for i in list(range(416, 816)) + list(range(2176, 2976)): w[i] = "%08x" % (int(w[i], 16) ^ 0xFFFFFFFF)
open(sys.argv[2], "w").write("\n".join(w) + "\n")
PY
  build c1 2 "$OUT/image_bad.txt" ""; vvp -n "$OUT/sim_c1.vvp" > "$OUT/run_c1.log"; grep -E "^(FAIL|SUMMARY)" "$OUT/run_c1.log" | head -2; grep -q "SUMMARY.*FAIL" "$OUT/run_c1.log" && echo "control 1 (inverted weight words): detected" || { echo "control 1 NOT detected"; ok=0; }
  # 2: the expected response of the PC reference corrupted by one bit
  rm -rf "$OUT/vec_bad"; cp -r "$OUT/vec" "$OUT/vec_bad"; python3 -I - "$OUT/vec_bad/c00.exp.hex" <<'PY'
import sys
l = open(sys.argv[1]).read().split(); l[6] = "%02x" % (int(l[6], 16) ^ 1); open(sys.argv[1], "w").write("\n".join(l) + "\n")
PY
  sed -i "s#$OUT/vec/#$OUT/vec_bad/#g" "$OUT/vec_bad/"*.svh
  iverilog -g2012 -DBITNET_SMALLKV -Ptb_top.MAXP=48 -o "$OUT/sim_c2.vvp" -I "$OUT/vec_bad" -DIMAGE="\"$IMG\"" -DLCFILE="\"$OUT/vec/cases_lc_ok.svh\"" -Ptb_top.BD=$BD -Ptb_top.FULL=2 "$HERE/tb_top.sv" "$HERE/sdram_model.v" \
    "$ROOT/fpga/tangNano20k/bitnet_top.v" "$ROOT/fpga/tangNano20k/bitnet_link.v" "$HERE/gowin_ram_sim.v" "$GEN/bitnet_gen_smallkv.v" "$GEN/bitnet_uart_rx.v" "$GEN/bitnet_uart_tx.v"
  vvp -n "$OUT/sim_c2.vvp" > "$OUT/run_c2.log"; grep -q "SUMMARY.*FAIL" "$OUT/run_c2.log" && echo "control 2 (corrupted expected response): detected" || { echo "control 2 NOT detected"; ok=0; }
  # 3: SDRAM model stricter than the controller by one cycle (tRCD 3; the controller at 40.5 MHz assumes 2): must flag tRCD violations
  build c3 2 "$IMG" "-Ptb_top.TRCD_M=3"; vvp -n "$OUT/sim_c3.vvp" > "$OUT/run_c3.log"
  grep -q "VIOLATION tRCD" "$OUT/run_c3.log" && grep -q "SUMMARY.*FAIL" "$OUT/run_c3.log" && echo "control 3 (tRCD 3 in the model, controller assumes 2): detected" || { echo "control 3 NOT detected"; ok=0; }
  # 4: loader: 64 words loaded over the UART into an empty SDRAM: the unmodified load must pass; a data byte corrupted before the frame CRC (a valid frame with
  #    wrong data), and a frame that is not sent, must make the FPGA's checksum differ from the host's (expected) one
  build l0 4 "$IMG" "-Ptb_top.PRELOAD=0"; vvp -n "$OUT/sim_l0.vvp" | tee "$OUT/run_l0.log" | grep -E "^(FAIL|SUMMARY)"
  grep -q "ALL PASS" "$OUT/run_l0.log" || { echo "loader baseline did not pass"; exit 1; }
  for v in flip drop; do
    iverilog -g2012 -DBITNET_SMALLKV -Ptb_top.MAXP=48 -o "$OUT/sim_l$v.vvp" -I "$OUT/vec" -DIMAGE="\"$IMG\"" -DLCFILE="\"$OUT/vec/cases_lc_$v.svh\"" -Ptb_top.BD=$BD -Ptb_top.FULL=4 -Ptb_top.PRELOAD=0 \
      "$HERE/tb_top.sv" "$HERE/sdram_model.v" "$ROOT/fpga/tangNano20k/bitnet_top.v" "$ROOT/fpga/tangNano20k/bitnet_link.v" "$HERE/gowin_ram_sim.v" "$GEN/bitnet_gen_smallkv.v" "$GEN/bitnet_uart_rx.v" "$GEN/bitnet_uart_tx.v"
    vvp -n "$OUT/sim_l$v.vvp" > "$OUT/run_l$v.log"; grep -E "^FAIL" "$OUT/run_l$v.log" | head -2
    grep -q "SUMMARY.*FAIL" "$OUT/run_l$v.log" && echo "control loader-$v (corrupted / missing load data): detected" || { echo "control loader-$v NOT detected"; ok=0; }
  done
  [ $ok = 1 ] && echo "controls: ALL DETECTED" || { echo "controls: NOT ALL DETECTED"; exit 1; }
  exit 0
fi
iverilog -g2012 -DBITNET_SMALLKV -Ptb_top.MAXP=48 -o "$OUT/sim_$MODE.vvp" -I "$OUT/vec" -DIMAGE="\"$ROOT/Tests/BitNet/golden/layer_seq_sdram/image.txt\"" \
  -DLCFILE="\"$OUT/vec/cases_lc_ok.svh\"" -Ptb_top.BD=$BD -Ptb_top.FULL=$FULL -Ptb_top.PRELOAD=$PRE \
  "$HERE/tb_top.sv" "$HERE/sdram_model.v" "$ROOT/fpga/tangNano20k/bitnet_top.v" "$ROOT/fpga/tangNano20k/bitnet_link.v" "$HERE/gowin_ram_sim.v" \
  "$GEN/bitnet_gen_smallkv.v" "$GEN/bitnet_uart_rx.v" "$GEN/bitnet_uart_tx.v"
time vvp -n "$OUT/sim_$MODE.vvp" | tee "$OUT/run_$MODE.log"
grep -q "ALL PASS" "$OUT/run_$MODE.log"
