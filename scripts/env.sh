#!/usr/bin/env bash
# Source this file only in a child shell; do not add it to shell profiles.
PTX_REPRO_ROOT="$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/.." && pwd)"
export PTX_REPRO_ROOT
export ELAN_HOME="$PTX_REPRO_ROOT/.isolation/elan"
export LAKE_HOME="$PTX_REPRO_ROOT/.isolation/lake"
export XDG_CACHE_HOME="$PTX_REPRO_ROOT/.isolation/cache"
export XDG_CONFIG_HOME="$PTX_REPRO_ROOT/.isolation/config"
export XDG_DATA_HOME="$PTX_REPRO_ROOT/.isolation/data"
export TMPDIR="$PTX_REPRO_ROOT/.isolation/tmp"
export PYTHONPYCACHEPREFIX="$PTX_REPRO_ROOT/.isolation/pycache"
export LEAN_NUM_THREADS=1
# Avoid eager arena commitment during Lean startup on hina.
export MIMALLOC_ARENA_EAGER_COMMIT=0
export MATHLIB_NO_CACHE_ON_UPDATE=1
export PYTHONNOUSERSITE=1
export PYTHONPATH=
export LEAN_PATH=
export LEAN_SRC_PATH=
export PATH="$PTX_REPRO_ROOT/.venv/bin:$PTX_REPRO_ROOT/.toolchain/lean-4.35.0-linux/bin:/usr/bin:/bin"
mkdir -p "$ELAN_HOME" "$LAKE_HOME" "$XDG_CACHE_HOME" "$XDG_CONFIG_HOME" "$XDG_DATA_HOME" "$TMPDIR" "$PYTHONPYCACHEPREFIX"
