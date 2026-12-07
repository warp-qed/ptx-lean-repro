"""Export preserved PTX source syntax using pinned tx-verify utilities.

This is syntax serialization only. Lean instruction decoding and launch/ABI
validation are separate; no supported-opcode or consistency claim is made here.
"""
from pathlib import Path
import argparse
import sys

VENDOR = Path(__file__).resolve().parent / "vendor" / "tx_verify"
sys.path.insert(0, str(VENDOR))
from export_lean import export as export_syntax
sys.path.insert(0, str(Path(__file__).resolve().parent))
from storage_parser import parse as parse_storage_source


def export(source: str, namespace: str) -> str:
    return export_syntax(source, namespace, parse_source=parse_storage_source)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("ptx", type=Path)
    parser.add_argument("-o", "--output", type=Path, required=True)
    parser.add_argument("--namespace", required=True)
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    # Preserve CRLF and all original UTF-8 bytes in sourceSha256.
    source = args.ptx.read_bytes().decode("utf-8")
    generated = export(source, args.namespace).encode("utf-8")
    if args.check:
        if not args.output.is_file() or args.output.read_bytes() != generated:
            raise SystemExit(f"stale/missing source AST: {args.output}")
        print(f"source AST matches {args.ptx}")
    else:
        args.output.write_bytes(generated)
        print(f"wrote {args.output}")


if __name__ == "__main__":
    main()
