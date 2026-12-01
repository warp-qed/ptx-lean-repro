#!/usr/bin/env bash
# Run on hina after bootstrap.sh. All dependencies/caches stay in this project.
set -euo pipefail
source "$(dirname -- "$0")/env.sh"
cd -- "$PTX_REPRO_ROOT"
test "$(hostname -s)" = hina || { echo "Run this bootstrap on hina." >&2; exit 1; }
ulimit -n 65536
lake update </dev/null
# Documented Mathlib fallback: the public endpoint returned HTTP 403 on hina.
# This selects the official Azure cache, preserving pinned source hashes.
MATHLIB_CACHE_DEBUG_USE_LEGACY=1 lake exe cache get Mathlib.Basic.Real.Basic </dev/null
# Cache absence is not success; build the actual dependent modules as well.
lake build Common.PTX </dev/null
