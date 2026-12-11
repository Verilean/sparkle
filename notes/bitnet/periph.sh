#!/usr/bin/env bash
# Run inside a kjob Pod from the repo root: bash notes/bitnet/periph.sh
set -u
kjob lake build Sparkle IP.RV32.BitNetPeripheral || exit 1
kjob lake env lean notes/bitnet/PeriphProbe.lean 2>&1 | grep -v '^warning' | tail -5
grep -n 'accExt\|scaleExt\|_gen_prod\b\|_gen_prod =' /tmp/bitnet-pp/pp_jit.c | head -40
gcc -O0 -I/tmp/bitnet-pp notes/bitnet/pp_main.c -o /tmp/bitnet-pp/pp && /tmp/bitnet-pp/pp
