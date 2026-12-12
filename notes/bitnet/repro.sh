#!/usr/bin/env bash
# Reproduce the BitNet boot-ROM selftest without Linux. Run inside a kjob Pod from the repo root:
#   kjob lake env bash notes/bitnet/repro.sh [cycles]
# OpenSBI and the kernel are replaced by /dev/null: the boot ROM selftest runs before the jump to DRAM.
set -u
CYC=${1:-20000}
lake build IP.RV32.SoCVerilog bitnet-linux-test bitnet-mmio-probe || exit 1
echo "=== bitnet-mmio-probe (JIT.eval + JIT.tick per cycle) ==="
timeout 900 lake exe bitnet-mmio-probe verilator/generated_soc_jit.c 4000 2>&1 | grep -E 'aiInputReg-CHANGE|busRdataRaw|LW-OBS|Summary|events' | head -60
echo "=== bitnet-linux-test, boot ROM only (JIT.runOptimized) ==="
SPARKLE_OPENSBI_BIN=/dev/null SPARKLE_KERNEL_IMAGE=/dev/null SPARKLE_TRACE=0 \
  timeout 900 lake exe bitnet-linux-test verilator/generated_soc_jit.c "$CYC" 2>&1 | tail -30
exit 0
