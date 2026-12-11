#!/usr/bin/env bash
# Run inside a kjob Pod from the repo root: bash notes/bitnet/periph.sh
set -u
kjob lake build Sparkle IP.RV32.BitNetPeripheral || exit 1
kjob lake env lean notes/bitnet/PeriphProbe.lean 2>&1 | head -400
