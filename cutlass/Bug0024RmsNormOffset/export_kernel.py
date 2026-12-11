"""Keep BuggyPtx.lean and FixedPtx.lean synchronized with buggy.ptx and fixed.ptx."""
from pathlib import Path
import argparse
import sys

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "Frontend"))
from export_source import export

TARGETS = [
    ("buggy.ptx", "BuggyPtx.lean", "Cutlass.Bug0024RmsNormOffset.BuggySource"),
    ("fixed.ptx", "FixedPtx.lean", "Cutlass.Bug0024RmsNormOffset.FixedSource"),
]


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    directory = Path(__file__).resolve().parent
    for ptx_name, lean_name, namespace in TARGETS:
        generated = export(
            (directory / ptx_name).read_bytes().decode("utf-8"), namespace
        ).encode("utf-8")
        target = directory / lean_name
        if args.check:
            if not target.is_file() or target.read_bytes() != generated:
                raise SystemExit(f"Bug0024RmsNormOffset PTX/source AST mismatch: {lean_name}")
            print(f"Bug0024RmsNormOffset ({lean_name}): full PTX/source AST matches.")
        else:
            target.write_bytes(generated)
            print(f"wrote {target}")


if __name__ == "__main__":
    main()
