#!/usr/bin/env bash
# Lightweight controls of pnr_top.sh's exit handling with stub tools (no yosys / nextpnr / packer needed):
#   (1) nextpnr fails while an OLD pnr.json is present  -> non-zero exit, no bitstream (the old design is not packed)
#   (2) nextpnr exceeds PNR_TIMEOUT                       -> exit 124, no bitstream
#   (3) nextpnr exits 0 but prints no Max frequency       -> non-zero exit, no bitstream
#   (4) nextpnr succeeds                                  -> exit 0, bitstream written from THIS run's pnr.json
set -u
R=$(cd "$(dirname "$0")" && pwd); T=$(mktemp -d); trap 'rm -rf "$T"' EXIT
mkdir -p "$T/gen" "$T/bin"; for f in bitnet_gen_realkv.v bitnet_uart_rx.v bitnet_uart_tx.v; do echo "// stub" > "$T/gen/$f"; done
cat > "$T/bin/synth" <<'S'
#!/usr/bin/env bash
echo '{}' > "$3.json"
S
cat > "$T/bin/pnr_fail" <<'S'
#!/usr/bin/env bash
echo "ERROR: Unable to find legal placement"; exit 1
S
cat > "$T/bin/pnr_slow" <<'S'
#!/usr/bin/env bash
sleep 30
S
cat > "$T/bin/pnr_noroute" <<'S'
#!/usr/bin/env bash
echo "Program finished normally."; exit 0
S
cat > "$T/bin/pnr_ok" <<'S'
#!/usr/bin/env bash
while [ $# -gt 0 ]; do [ "$1" = --write ] && out=$2; shift; done
echo '{"design":"NEW"}' > "$out"; echo "Info: Max frequency for clock 'clk': 51.24 MHz (PASS at 40.50 MHz)"; exit 0
S
cat > "$T/bin/pack" <<'S'
#!/usr/bin/env bash
while [ $# -gt 0 ]; do [ "$1" = -o ] && out=$2; last=$1; shift; done
cp "$last" "$out"
S
chmod +x "$T"/bin/*
fail=0
run() { SYNTH_FIT="$T/bin/synth" NEXTPNR="$T/bin/$1" GOWIN_PACK="$T/bin/pack" PNR_TIMEOUT="${2:-60}" bash "$R/pnr_top.sh" "$T/gen" "$T/out" >/dev/null 2>&1; echo $?; }
expect() { if [ "$2" = "$3" ]; then echo "PASS: $1"; else echo "FAIL: $1 (got $2, want $3)"; fail=1; fi; }
mkdir -p "$T/out"; echo '{"design":"OLD"}' > "$T/out/pnr.json"; echo OLDFS > "$T/out/bitnet.fs"
rc=$(run pnr_fail); expect "failed nextpnr with an old pnr.json: non-zero exit" "$([ "$rc" -ne 0 ] && echo y || echo n)" y
expect "failed nextpnr: no bitstream" "$([ -e "$T/out/bitnet.fs" ] && echo y || echo n)" n
rc=$(run pnr_slow 1); expect "timeout: exit 124" "$rc" 124
expect "timeout: no bitstream" "$([ -e "$T/out/bitnet.fs" ] && echo y || echo n)" n
rc=$(run pnr_noroute); expect "exit 0 without Max frequency: non-zero exit" "$([ "$rc" -ne 0 ] && echo y || echo n)" y
rc=$(run pnr_ok); expect "success: exit 0" "$rc" 0
expect "success: bitstream from this run" "$(cat "$T/out/bitnet.fs" 2>/dev/null)" '{"design":"NEW"}'
[ $fail = 0 ] && echo "pnr_top controls: ALL PASS" || { echo "pnr_top controls: FAIL"; exit 1; }
