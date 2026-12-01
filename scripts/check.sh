#!/usr/bin/env bash
set -euo pipefail
source "$(dirname -- "$0")/env.sh"
cd -- "$PTX_REPRO_ROOT"
test "$(command -v lean)" = "$PTX_REPRO_ROOT/.toolchain/lean-4.35.0-linux/bin/lean"
test "$(command -v python)" = "$PTX_REPRO_ROOT/.venv/bin/python"
python -I Frontend/audit_sources.py
python -I Frontend/export_kernel.py --check
python -I Frontend/test_frontend.py
lake build 2>&1 | tee "$TMPDIR/last-check.log"
if grep -q "sorryAx" "$TMPDIR/last-check.log"; then
  echo "Rejected: proof depends on sorryAx." >&2
  exit 1
fi
