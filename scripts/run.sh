#!/usr/bin/env bash
set -euo pipefail
source "$(dirname -- "$0")/env.sh"
cd -- "$PTX_REPRO_ROOT"
exec "$@"
