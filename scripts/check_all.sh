#!/usr/bin/env bash
set -euo pipefail
case "${1:-}" in
  --structure-only)
    exec bash "$(dirname -- "$0")/run.sh" python -I scripts/check_repository.py ;;
  --source-only)
    bash "$(dirname -- "$0")/run.sh" python -I scripts/check_repository.py
    exec bash "$(dirname -- "$0")/run.sh" python -I Frontend/audit_sources.py ;;
  "") exec bash "$(dirname -- "$0")/check.sh" ;;
  *) echo "usage: scripts/check_all.sh [--structure-only|--source-only]" >&2; exit 2 ;;
esac
