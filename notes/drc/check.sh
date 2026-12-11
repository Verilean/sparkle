set -e
# The tutorial notebooks are generated first in CI (xlean-convert); CI builds them.
kjob lake build --wfail Sparkle.Compiler.DRC
kjob lake build Tests.DRCTest Tests.DRCEntryTest
kjob lake exe test > /tmp/alltests.log 2>&1 || { tail -60 /tmp/alltests.log; exit 1; }
grep -E 'DRC|boundary' /tmp/alltests.log | tail -30
tail -5 /tmp/alltests.log
