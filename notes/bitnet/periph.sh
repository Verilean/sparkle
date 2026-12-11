#!/usr/bin/env bash
# Run inside a kjob Pod from the repo root: bash notes/bitnet/periph.sh
set -u
kjob lake build Sparkle IP.RV32.BitNetPeripheral || exit 1
kjob lake env lean notes/bitnet/PeriphProbe.lean 2>&1 | grep -v '^warning' | tail -6
for v in a b; do
  echo "=== $v ==="
  gcc -O0 -I/tmp/bitnet-pp -DJITC="\"${v}_jit.c\"" notes/bitnet/pp_main.c -o /tmp/bitnet-pp/pp_$v && /tmp/bitnet-pp/pp_$v
done
echo "=== b: lines with the 80-bit names ==="
grep -n 'accExt\|scaleExt\|_gen_prod\b' /tmp/bitnet-pp/b_jit.c | cut -c1-300 | head -30
exit 0
