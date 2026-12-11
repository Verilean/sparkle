#!/usr/bin/env bash
# Control for run.sh: with stub sv-roundtrip / sv-cosim binaries the gate
# must pass on a valid summary and fail on every silent-failure shape.
# usage: test_run_gate.sh   (needs no iverilog, no Lean build)
set -uo pipefail
here="$(cd "$(dirname "$0")" && pwd)"
tmp="$(mktemp -d)"; trap 'rm -rf "$tmp"' EXIT
mkdir -p "$tmp/dest/split/c1"; echo "module m; endmodule" > "$tmp/dest/split/c1/m.v"
cat > "$tmp/rt" <<'S'
#!/usr/bin/env bash
echo "=== sv-roundtrip ==="; echo "  OK                   : 1"; exit "${STUB_RT_EXIT:-0}"
S
cat > "$tmp/cosim" <<'S'
#!/usr/bin/env bash
case "${STUB_MODE:-ok}" in
  ok)        printf '\n=== sv-cosim (3-way: iverilog-orig = golden) ===\n  OK (all three agree) : 1\n  RT mismatch          : 0\n  JIT mismatch         : 0\n  tool failures        : 0\n  skipped              : 0\n';;
  crash)     echo "worker: boom" >&2; exit 1;;                       # non-zero, no marker
  nosummary) echo "[sv-cosim] 1 candidates"; exit 0;;               # exit 0, no summary
  novalid)   printf '\n=== sv-cosim (3-way: iverilog-orig = golden) ===\n  OK (all three agree) : 0\n  RT mismatch          : 0\n  JIT mismatch         : 0\n  tool failures        : 0\n  skipped              : 1\n';;
esac
S
chmod +x "$tmp/rt" "$tmp/cosim"
status=0
run() { # name expected(0|1) env...
  local name="$1" want="$2"; shift 2
  env SV_ROUNDTRIP_BIN="$tmp/rt" SV_COSIM_BIN="$tmp/cosim" "$@" "$here/run.sh" "$tmp/dest" >"$tmp/out" 2>&1
  local got=$?; [ $got -ne 0 ] && got=1
  if [ $got -eq $want ]; then echo "ok   $name (exit $got)"; else echo "FAIL $name: expected $want, got $got"; sed 's/^/     /' "$tmp/out"; status=1; fi
}
run "valid summary passes"               0 STUB_MODE=ok
run "cosim exits non-zero, no marker"    1 STUB_MODE=crash
run "cosim prints no summary"            1 STUB_MODE=nosummary
run "cosim compares nothing"             1 STUB_MODE=novalid
run "roundtrip exits non-zero"           1 STUB_MODE=ok STUB_RT_EXIT=1
exit $status
