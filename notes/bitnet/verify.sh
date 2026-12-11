#!/usr/bin/env bash
# Run inside a kjob Pod from the repo root: kjob lake env bash notes/bitnet/verify.sh
# Wide-mul JIT test, then the boot-ROM selftest (no Linux) and the probe on the regenerated SoC.
set -u
lake build wide-mul-jit-test IP.RV32.SoCVerilog bitnet-linux-test bitnet-mmio-probe bitnet-soc-test 2>&1 | grep -E 'error|Build completed' | head -20
echo "=== wide-mul-jit-test"; lake exe wide-mul-jit-test; echo "rc=$?"
echo "=== bitnet-linux-test, boot ROM only"
SPARKLE_OPENSBI_BIN=/dev/null SPARKLE_KERNEL_IMAGE=/dev/null SPARKLE_TRACE=0 \
  timeout 900 lake exe bitnet-linux-test verilator/generated_soc_jit.c 20000 2>&1 | grep -E 'in=0x|BITNET|registered' | head -14
echo "=== bitnet-soc-test"; timeout 900 lake exe bitnet-soc-test 2>&1 | tail -6
exit 0
