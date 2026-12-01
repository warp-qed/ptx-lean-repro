"""Fetch official Mathlib artifacts for the pinned revision, inside this project.

Some cache-client runs finish transfers but leave valid .ltar.<pid>.part files
and report them as missing. Promote only files created by a completed invocation,
after checking their format and embedded pinned-revision metadata, then let the
official client unpack them. Never modify Mathlib sources or share caches.
"""
from pathlib import Path
import datetime
import hashlib
import json
import os
import re
import resource
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
CACHE = ROOT / ".isolation/cache/mathlib"
LOCK = ROOT / ".isolation/mathlib-cache-fetch.lock"
DEFAULT_MODULES = [
    "Mathlib.Basic.Real.Basic",
    "Mathlib.Analysis.SpecialFunctions.Log.Basic",
    "Mathlib.Analysis.SpecialFunctions.Exp",
    "Mathlib.Analysis.Real.Sqrt",
]


def run_cache(modules, environment):
    result = subprocess.run(
        ["lake", "exe", "cache", "get", *modules], cwd=ROOT,
        env=environment, stdin=subprocess.DEVNULL,
    )
    if result.returncode:
        raise RuntimeError(f"Official Mathlib cache command failed: {result.returncode}")


def main():
    if not sys.platform.startswith("linux"):
        raise RuntimeError("Run the isolated cache bootstrap on hina")
    manifest = json.loads((ROOT / "lake-manifest.json").read_text())
    pin = next(p["rev"] for p in manifest["packages"] if p["name"] == "mathlib")
    checkout = subprocess.check_output(
        ["git", "rev-parse", "HEAD"], cwd=ROOT / ".lake/packages/mathlib", text=True
    ).strip()
    if checkout != pin:
        raise RuntimeError("Mathlib checkout does not match lake-manifest.json")
    modules = sys.argv[1:] or DEFAULT_MODULES
    if not all(re.fullmatch(r"Mathlib(?:\.[A-Za-z0-9_]+)+", m) for m in modules):
        raise RuntimeError("Expected fully qualified Mathlib module names")
    CACHE.mkdir(parents=True, exist_ok=True)
    LOCK.parent.mkdir(parents=True, exist_ok=True)
    descriptor = os.open(LOCK, os.O_CREAT | os.O_EXCL | os.O_WRONLY, 0o600)
    os.write(descriptor, str(os.getpid()).encode())
    os.close(descriptor)
    promoted = []
    try:
        soft, hard = resource.getrlimit(resource.RLIMIT_NOFILE)
        resource.setrlimit(resource.RLIMIT_NOFILE, (min(max(soft, 65536), hard), hard))
        before = set(CACHE.glob("*.ltar.*.part"))
        environment = os.environ.copy()
        environment["MATHLIB_CACHE_DEBUG_USE_LEGACY"] = "1"
        run_cache(modules, environment)
        binary = ROOT / ".toolchain/lean-4.35.0-linux/bin/leantar"
        for part in sorted(set(CACHE.glob("*.ltar.*.part")) - before):
            match = re.fullmatch(r"([0-9a-f]+\.ltar)\.\d+\.part", part.name)
            if not match:
                raise RuntimeError(f"Unexpected partial artifact name: {part.name}")
            data = part.read_bytes()
            if not data.startswith(b"LTR3"):
                raise RuntimeError(f"Invalid artifact header: {part.name}")
            metadata = subprocess.check_output(
                [str(binary), "-k", str(part)], stdin=subprocess.DEVNULL, text=True
            ).strip()
            if metadata != f"git=mathlib4@{pin}":
                raise RuntimeError(f"Artifact revision mismatch: {part.name}")
            target = CACHE / match.group(1)
            if target.exists():
                if target.read_bytes() != data:
                    raise RuntimeError(f"Conflicting cached artifact: {target.name}")
            else:
                part.rename(target)
            promoted.append({
                "file": part.name, "sha256": hashlib.sha256(data).hexdigest(),
                "metadata": metadata,
            })
        if promoted:
            run_cache(modules, environment)
        library = ROOT / ".lake/packages/mathlib/.lake/build/lib/lean"
        missing = [m for m in modules if not (library / (m.replace(".", "/") + ".olean")).is_file()]
        if missing:
            raise RuntimeError(f"Cache command completed without requested modules: {missing}")
        receipt = {
            "checked_at_utc": datetime.datetime.now(datetime.timezone.utc).isoformat(),
            "mathlib_revision": pin, "modules": modules, "promoted": promoted,
        }
        (ROOT / ".isolation/mathlib-cache-fetch-receipt.json").write_text(
            json.dumps(receipt, indent=2) + "\n"
        )
        print(f"Official pinned Mathlib cache ready; promoted {len(promoted)} completed transfers.")
    finally:
        LOCK.unlink()


if __name__ == "__main__":
    main()
