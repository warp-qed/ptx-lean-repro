#!/usr/bin/env bash
set -euo pipefail
source "$(dirname -- "$0")/env.sh"
cd -- "$PTX_REPRO_ROOT"
log="$TMPDIR/last-check.log"
record_result() {
  result=$?
  trap - EXIT
  python -I scripts/generate_report.py --exit-code "$result" --log "$log" || {
    if test "$result" -eq 0; then result=1; fi
  }
  exit "$result"
}
trap record_result EXIT
test "$(command -v lean)" = "$PTX_REPRO_ROOT/.toolchain/lean-4.35.0-linux/bin/lean"
test "$(command -v python)" = "$PTX_REPRO_ROOT/.venv/bin/python"
{
  python -I scripts/check_repository.py
  python -I -m unittest discover -s scripts/tests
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
  lake build </dev/null
  lake env python -I Frontend/test_source_export.py </dev/null
  lake env python -I scripts/check_proofs.py </dev/null
} 2>&1 | tee "$log"
if grep -q "sorryAx" "$log"; then
  echo "Rejected: proof depends on sorryAx." >&2
  exit 1
fi
