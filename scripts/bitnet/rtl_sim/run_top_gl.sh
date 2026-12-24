#!/usr/bin/env bash
# GATE-LEVEL run of the whole-top bench (tb_top.sv, the same cases as run_top.sh): the board top (fpga/tangNano20k/bitnet_top.v + the Sparkle-generated sequencer /
# UART + bitnet_link.v) is synthesised by the SAME yosys flow that produced the bitstream (scripts/bitnet/synth_fit.sh, DSP mapping, -nolutram), the netlist is
# written back as Verilog (yosys write_verilog from the synthesis json) and simulated with Icarus Verilog and the yosys Gowin simulation models
# (techlibs/gowin/cells_sim.v, without its rPLL (the bench's stub is used as in the RTL run) and with its IOBUF corrected: the yosys 0.55 model drives I instead of O) + scripts/bitnet/mult18x18_sim.v (MULT18X18) + scripts/bitnet/gowin_bsram_sim.v (DPX9B / SDPX9B).
# The netlist is the SMALL synthetic configuration (bitnetGenSmallKv, the only one the bench's synthetic image fits), with the bench's top parameters
# (bit period, debounce count) written into the defaults of bitnet_top before synthesis: the flow is the board's, the design is not the board's (real configuration).
# environment: GL_SYNTH_MODE = dsp (default, the bitstream flow) | nodsp (diagnostic: multipliers as logic);  GL_SYNTH_OPTS = options of the yosys synth_gowin flow (default -nolutram, the bitstream flow; e.g. "-nolutram -nobram" is a diagnostic variant)
# environment: GL_TIMEOUT = wall-time cap of the final simulation in seconds (default 7200)
# usage (pinned tools on PATH: yosys 0.55, iverilog 12): run_top_gl.sh GEN OUT [short|load|controls]     GEN as for run_top.sh;  OUT: scratch directory outside the source tree
set -euo pipefail
HERE=$(cd "$(dirname "$0")" && pwd); ROOT=$(cd "$HERE/../../.." && pwd); B=$ROOT/fpga/tangNano20k
GEN=$(realpath "${1:?GEN dir}"); OUT=$(realpath -m "${2:?OUT dir}"); MODE=${3:-short}
case $MODE in short) BD=15; FULL=0; PRE=1;; load) BD=7; FULL=3; PRE=0;; controls) BD=15; FULL=2; PRE=1;; *) echo "mode short|load|controls"; exit 2;; esac
DBN=400
mkdir -p "$OUT/vec"
IMG="$ROOT/Tests/BitNet/golden/layer_seq_sdram/image.txt"
python3 -I "$HERE/make_vectors.py" "$ROOT/notes/bitnet-tang20k/generate/pc_host.py" "$OUT/vec" "$IMG" 48
# 1. the synthesis input: the generated modules + link + top, the small KV configuration, the bench's parameters as defaults
{ echo '`define BITNET_SMALLKV'; cat "$GEN/bitnet_gen_smallkv.v" "$GEN/bitnet_uart_rx.v" "$GEN/bitnet_uart_tx.v" "$B/bitnet_link.v" "$B/bitnet_top.v"; } |
  sed -E "s/parameter \[15:0\] BITDIV = 16'd351/parameter [15:0] BITDIV = 16'd$BD/; s/parameter \[19:0\] DBN = 20'd405000/parameter [19:0] DBN = 20'd$DBN/; s/parameter MAXPOS = 256/parameter MAXPOS = 48/; s/parameter \[15:0\] VOCAB = 16'd4096/parameter [15:0] VOCAB = 16'd64/" > "$OUT/in.v"
grep -q "BITDIV = 16'd$BD," "$OUT/in.v" && grep -q "MAXPOS = 48," "$OUT/in.v" || { echo "parameter substitution failed"; exit 1; }
# 2. the synthesis of the bitstream flow, 3. the netlist as Verilog
SYNTH_OPTS=${GL_SYNTH_OPTS:--nolutram} "$HERE/../synth_fit.sh" "$OUT/in.v" bitnet_top "$OUT/syn" ${GL_SYNTH_MODE:-dsp} | tee "$OUT/syn.stat"
yosys -q -p "read_json $OUT/syn.json; write_verilog -noattr $OUT/gl.v"
# 4. simulation models: cells_sim.v without its rPLL (the bench has the stub that drives CLKOUT / LOCK)
CS=$(dirname "$(dirname "$(command -v yosys)")")/share/yosys/gowin/cells_sim.v
# and with the IOBUF model corrected: in yosys 0.55 it reads `assign I = IO;` (drives the INPUT from the pad, O stays undriven: the SDRAM read data would be X); it must be `assign O = IO;`
awk '/^module rPLL /{skip=1} !skip{print} skip && /^endmodule/{skip=0}' "$CS" | awk '/^module IOBUF/{f=1} f && /assign I = IO;/{sub(/assign I = IO;/, "assign O = IO;"); n++} /^endmodule/{f=0} {print} END{if (n != 1) exit 1}' > "$OUT/cells_sim_norpll.v" || { echo "IOBUF model patch failed"; exit 1; }
# 5. the bench with the hierarchical names of the flattened netlist (\u_link.x ) and without parameter overrides of the top
sed -E 's/dut\.u_link\.([A-Za-z_]+)/dut.\\u_link.\1 /g; s/bitnet_top #\(.*\) dut\(/bitnet_top dut(/' "$HERE/tb_top.sv" > "$OUT/tb_top_gl.sv"
# yosys recodes the link's gst state register (one-hot, 7 bits, idle is not 0): compare it with the value it has in idle at the start of case R1 instead of with 0
sed -i -E 's/(\$display\("INFO  R1: key pressed during a generation"\);)/\1 gst_idle0 = dut.\\u_link.gst ;/; s/dut\.\\u_link\.gst  == 0/dut.\\u_link.gst  == gst_idle0/; s/^(\s*)(integer cyc = 0;)/\1reg [31:0] gst_idle0; \2/' "$OUT/tb_top_gl.sv"
grep -q 'gst_idle0 = ' "$OUT/tb_top_gl.sv" && grep -q '== gst_idle0' "$OUT/tb_top_gl.sv" && grep -q 'reg \[31:0\] gst_idle0' "$OUT/tb_top_gl.sv" || { echo "gst patch of the bench failed"; exit 1; }
grep -q "bitnet_top dut(" "$OUT/tb_top_gl.sv" || { echo "bench substitution failed"; exit 1; }
gl() {  # $1 name, $2 vec dir, $3 image
  iverilog -g2012 -Ptb_top.MAXP=48 -o "$OUT/sim_gl_$1.vvp" -I "$2" -DIMAGE="\"$3\"" -DLCFILE="\"$OUT/vec/cases_lc_ok.svh\"" -Ptb_top.BD=$BD -Ptb_top.DBNP=$DBN -Ptb_top.FULL=$FULL -Ptb_top.PRELOAD=$PRE \
    "$OUT/tb_top_gl.sv" "$HERE/sdram_model.v" "$OUT/gl.v" "$OUT/cells_sim_norpll.v" "$HERE/../mult18x18_sim.v" "$HERE/../gowin_bsram_sim.v"
}
if [ "$MODE" = controls ]; then
  # the one-case run (FULL=2) must pass; the same run with every weight word of layer 0 / q and / up inverted in the image (as run_top.sh controls, 1), and with one bit
  # of the expected response corrupted (controls, 2), must each end with FAIL: the gate-level bench is not vacuous
  gl c0 "$OUT/vec" "$IMG"; vvp -n "$OUT/sim_gl_c0.vvp" > "$OUT/run_gl_c0.log"; grep -E "^(SUMMARY)" "$OUT/run_gl_c0.log"; grep -q "ALL PASS" "$OUT/run_gl_c0.log" || { echo "baseline did not pass"; exit 1; }
  python3 -I - "$IMG" "$OUT/image_bad.txt" <<'PY'
import sys
w = open(sys.argv[1]).read().split()
for i in list(range(416, 816)) + list(range(2176, 2976)): w[i] = "%08x" % (int(w[i], 16) ^ 0xFFFFFFFF)
open(sys.argv[2], "w").write("\n".join(w) + "\n")
PY
  gl c1 "$OUT/vec" "$OUT/image_bad.txt"; vvp -n "$OUT/sim_gl_c1.vvp" > "$OUT/run_gl_c1.log"; grep -E "^(FAIL|SUMMARY)" "$OUT/run_gl_c1.log" | head -2
  rm -rf "$OUT/vec_bad"; cp -r "$OUT/vec" "$OUT/vec_bad"
  python3 -I - "$OUT/vec_bad/c00.exp.hex" <<'PY'
import sys
l = open(sys.argv[1]).read().split(); l[6] = "%02x" % (int(l[6], 16) ^ 1); open(sys.argv[1], "w").write("\n".join(l) + "\n")
PY
  sed -i "s#$OUT/vec/#$OUT/vec_bad/#g" "$OUT/vec_bad/"*.svh
  gl c2 "$OUT/vec_bad" "$IMG"; vvp -n "$OUT/sim_gl_c2.vvp" > "$OUT/run_gl_c2.log"; grep -E "^(FAIL|SUMMARY)" "$OUT/run_gl_c2.log" | head -2
  ok=1; grep -q "SUMMARY.*FAIL" "$OUT/run_gl_c1.log" || ok=0; grep -q "SUMMARY.*FAIL" "$OUT/run_gl_c2.log" || ok=0
  [ $ok = 1 ] && echo "gate-level controls: ALL DETECTED" || { echo "gate-level controls: NOT ALL DETECTED"; exit 1; }
  exit 0
fi
gl "$MODE" "$OUT/vec" "$IMG"
time timeout "${GL_TIMEOUT:-7200}" stdbuf -oL vvp -n "$OUT/sim_gl_$MODE.vvp" | tee "$OUT/run_gl_$MODE.log"
grep -q "ALL PASS" "$OUT/run_gl_$MODE.log"
