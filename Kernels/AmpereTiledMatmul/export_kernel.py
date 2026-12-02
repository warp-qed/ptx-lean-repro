"""Keep this kernel's full source AST synchronized with its local PTX."""
from pathlib import Path
import argparse
import sys

ROOT=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(ROOT/"Frontend/vendor/tx_verify"))
from export_lean import export

def main():
    parser=argparse.ArgumentParser()
    parser.add_argument("--check",action="store_true")
    args=parser.parse_args()
    directory=Path(__file__).resolve().parent
    generated=export((directory/"kernel.ptx").read_bytes().decode("utf-8"),
        "Kernels.AmpereTiledMatmul.Source").encode("utf-8")
    target=directory/"Ptx.lean"
    if args.check:
        if not target.is_file() or target.read_bytes()!=generated:
            raise SystemExit("AmpereTiledMatmul PTX/source AST mismatch")
        print("AmpereTiledMatmul: full PTX/source AST matches.")
    else:
        target.write_bytes(generated)

if __name__=="__main__":
    main()
