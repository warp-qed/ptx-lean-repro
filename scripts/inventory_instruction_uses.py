"""Index actual registered PTX uses,not the paper's unpublished81-form catalog.

The pinned syntax parser and unchanged source exporter are reused. This file
does not decode instructions,run Lean,or certify ISA semantic coverage.
"""
from pathlib import Path
import argparse
import hashlib
import json
import sys

ROOT = Path(__file__).resolve().parents[1]
OUTPUT = ROOT / "References/instruction-uses.json"


def sha(data):
    return hashlib.sha256(data).hexdigest()


def generate():
    vendor = ROOT / "Frontend/vendor/tx_verify"
    pin = json.loads((vendor / "UPSTREAM.json").read_text(encoding="utf-8"))
    assert sha((vendor / "parse_ptx.py").read_bytes()) == pin["sha256"]
    for entry in pin.get("additional_files", []):
        if not entry["modified"]:
            assert sha((vendor / entry["local_path"]).read_bytes()) == entry["sha256"]
        elif "sha256" in entry:
            assert sha((ROOT / entry["derived_local_path"]).read_bytes()) == entry["sha256"]
    for entry in pin.get("local_extensions", []):
        assert sha((ROOT / entry["local_path"]).read_bytes()) == entry["sha256"]
    sys.path.insert(0, str(vendor))
    sys.path.insert(0, str(ROOT / "Frontend"))
    from storage_parser import parse
    from export_source import export

    def instructions(body):
        for statement in body:
            if statement.kind == "instruction":
                yield statement
            elif statement.kind == "scope":
                yield from instructions(statement.body)

    def shape(operand):
        if not operand.children:
            return operand.kind
        return operand.kind + "(" + ",".join(map(shape, operand.children)) + ")"

    manifest = json.loads((ROOT / "Benchmarks/manifest.json").read_text(encoding="utf-8"))
    status = json.loads((ROOT / "model-status.json").read_text(encoding="utf-8"))
    assert {k["name"] for k in manifest["kernels"]} == set(status["kernels_migrated_to_new_model"])
    uses, kernels = {}, []
    for kernel in sorted(manifest["kernels"], key=lambda k: k["name"]):
        path = (ROOT / kernel["ptx"]).resolve()
        assert path.is_relative_to((ROOT / "Kernels").resolve()) and path.is_file()
        raw = path.read_bytes()
        name = kernel["name"]
        parsed = parse(raw.decode("utf-8"))
        syntax = path.with_name("Ptx.lean")
        assert syntax.read_bytes() == export(raw.decode("utf-8"), f"Kernels.{name}.Source").encode("utf-8"), name
        entries, opcodes, total = [], set(), 0
        for function in parsed.functions:
            if function.declaration:
                continue
            entry_uses = list(instructions(function.body))
            entries.append({"name": function.name, "static_instructions": len(entry_uses)})
            for ordinal, statement in enumerate(entry_uses):
                operands = tuple(map(shape, statement.operands))
                key = (statement.opcode, operands)
                row = uses.setdefault(key, {"opcode": statement.opcode,
                    "operand_shapes": list(operands), "uses": []})
                row["uses"].append({"kernel": name, "function": function.name,
                    "source_instruction_ordinal_zero_based": ordinal,
                    "predicated": bool(statement.predicate), "negated_predicate": statement.negated})
                opcodes.add(statement.opcode)
            total += len(entry_uses)
        kernels.append({"name": name, "ptx": kernel["ptx"], "ptx_sha256": sha(raw),
            "module_directives": parsed.directives,
            "source_syntax": syntax.relative_to(ROOT).as_posix(),
            "source_syntax_sha256": sha(syntax.read_bytes()), "functions": entries,
            "static_instructions": total, "distinct_opcode_spellings": len(opcodes),
            "certificate": kernel["certificate"],
            "author_source_identity_verified": kernel["author_source_identity_verified"]})
    return {"schema_version": 1,
        "scope": "Actual registered PTX syntax uses and source-AST identity;not a supported-ISA-form enumeration or semantic proof",
        "source_ordinal_is_dynamic_event_or_Lean_PC": False,
        "paper81_form_coverage_inferred": False,
        "parser_identity": {"upstream_revision": pin.get("revision"),
            "parse_ptx_sha256": pin["sha256"],
            "storage_parser_sha256": sha((ROOT / "Frontend/storage_parser.py").read_bytes())},
        "kernels": kernels,
        "totals": {"registered_kernel_sources": len(kernels),
            "static_instructions": sum(k["static_instructions"] for k in kernels),
            "distinct_opcode_spellings": len({key[0] for key in uses}),
            "opcode_and_operand_shape_signatures": len(uses)},
        "instruction_uses": [uses[key] for key in sorted(uses)]}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    report = generate()
    expected = (json.dumps(report, ensure_ascii=False, indent=2) + "\n").encode("utf-8")
    if args.check:
        if not OUTPUT.is_file() or OUTPUT.read_bytes() != expected:
            raise SystemExit("Stale instruction-use inventory;run scripts/inventory_instruction_uses.py")
    else:
        OUTPUT.write_bytes(expected)
    print("Current instruction-use inventory: " + json.dumps(report["totals"]) +
          ";paper81-form coverage not inferred")


if __name__ == "__main__":
    main()
