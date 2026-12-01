#!/usr/bin/env bash
set -euo pipefail
source "$(dirname -- "$0")/env.sh"
cd -- "$PTX_REPRO_ROOT"
test "$(command -v lean)" = "$PTX_REPRO_ROOT/.toolchain/lean-4.35.0-linux/bin/lean"
test "$(command -v python)" = "$PTX_REPRO_ROOT/.venv/bin/python"
python -I Frontend/audit_sources.py
for kernel_dir in "$PTX_REPRO_ROOT"/Kernels/*/; do
  if test -f "$kernel_dir/export_kernel.py"; then
    python -I "$kernel_dir/export_kernel.py" --check
  fi
  if test -f "$kernel_dir/test_frontend.py"; then
    python -I "$kernel_dir/test_frontend.py"
  fi
  if test -f "$kernel_dir/audit.py"; then
    python -I "$kernel_dir/audit.py" --check
  fi
done
{
  lake build </dev/null
  lake env python -I Frontend/test_source_export.py </dev/null
  lake env python -I scripts/check_proofs.py </dev/null
} 2>&1 | tee "$TMPDIR/last-check.log"
if grep -q "sorryAx" "$TMPDIR/last-check.log"; then
  echo "Rejected: proof depends on sorryAx." >&2
  exit 1
fi
