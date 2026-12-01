#!/usr/bin/env bash
# Run only on hina. No sudo, elan installation, pip or global profile edits.
set -euo pipefail
source "$(dirname -- "$0")/env.sh"
cd -- "$PTX_REPRO_ROOT"
test "$(hostname -s)" = hina || { echo "Run this bootstrap on hina." >&2; exit 1; }
if ! test -x .toolchain/lean-4.35.0-linux/bin/lean; then
  mkdir -p .toolchain
  archive="$PTX_REPRO_ROOT/.toolchain/lean-4.35.0-linux.tar.zst"
  curl -fL --retry 2 --connect-timeout 15 \
    https://github.com/leanprover/lean4/releases/download/v4.35.0/lean-4.35.0-linux.tar.zst \
    -o "$archive"
  printf '%s  %s\n' 7289597a44543246c9227b8cae501767e095ce17f6d448b95fc4a8dc97268f6d "$archive" | sha256sum -c -
  tar --zstd -xf "$archive" -C .toolchain
fi
if ! test -x .venv/bin/python; then
  /usr/bin/python3 -m venv --without-pip .venv
fi
lean --version
.venv/bin/python -I -c 'import sys; print("Python:", sys.version.split()[0], "venv:", sys.prefix)'
