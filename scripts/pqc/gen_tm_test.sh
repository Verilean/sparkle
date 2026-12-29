#!/bin/sh
# Derives the JIT test, the Verilog test and the driver of the "Tm" variant of the whole-signature top from the committed
# SharedAllKept3 ones (module, namespace and #sim names get the suffix Tm; the Verilog goes to /tmp/pqc_signer_sharedallk3tm_*.sv).
# Usage: scripts/pqc/gen_tm_test.sh
set -e
cd "$(dirname "$0")/../.."
for f in Tests/PQC/SignerTopHWSharedAllKept3JIT.lean Tests/PQC/SignerTopHWSharedAllKept3Verilog.lean Tests/Drivers/PqcSignerTopHWSharedAllKept3JITMain.lean; do
  o=$(echo "$f" | sed 's/Kept3/Kept3Tm/')
  sed -e 's/SharedAllKept3/SharedAllKept3Tm/g' -e 's/sharedallk3_/sharedallk3tm_/g' "$f" > "$o"
done
