"""Refuse proof placeholders and verify the vendored parser's identity."""
from pathlib import Path
import hashlib
import json
import re
import subprocess
import sys

root = Path(__file__).resolve().parents[1]
for p in [root/"Common.lean", root/"Kernels.lean", root/"cutlass.lean", root/"Frontend.lean", root/"Tests.lean", root/"Audit.lean",
          *sorted((root/"Frontend").rglob("*.lean")), *sorted((root/"Common").rglob("*.lean")),
          *sorted((root/"Kernels").rglob("*.lean")), *sorted((root/"cutlass").rglob("*.lean")),
          *sorted((root/"Tests").rglob("*.lean"))]:
    # A conservative source gate; #print axioms and Lean checking remain necessary.
    source = p.read_text(encoding="utf-8")
    if re.search(r"\b(?:sorry|admit)\b|(?m:^\s*axiom\s)", source):
        raise SystemExit(f"proof placeholder/custom axiom: {p}")
vendor = root/"Frontend/vendor/tx_verify"
pin = json.loads((vendor/"UPSTREAM.json").read_text())
assert pin["sha256"] == hashlib.sha256((vendor/"parse_ptx.py").read_bytes()).hexdigest()
for entry in pin.get("additional_files", []):
    if not entry["modified"]:
        actual = hashlib.sha256((vendor/entry["local_path"]).read_bytes()).hexdigest()
        assert actual == entry["sha256"], entry["path"]
    elif "sha256" in entry:
        actual = hashlib.sha256((root/entry["derived_local_path"]).read_bytes()).hexdigest()
        assert actual == entry["sha256"], entry["path"]
for extension in pin.get("local_extensions", []):
    actual = hashlib.sha256((root/extension["local_path"]).read_bytes()).hexdigest()
    assert actual == extension["sha256"], extension["local_path"]
sys.path.insert(0,str(vendor))
sys.path.insert(0,str(root/"Frontend"))
from export_source import export
for kernel in sorted((root/"Kernels").glob("*/kernel.ptx")):
    tree=kernel.with_name("Ptx.lean")
    if tree.exists():
        expected=export(kernel.read_bytes().decode("utf-8"),f"Kernels.{kernel.parent.name}.Source").encode("utf-8")
        if tree.read_bytes()!=expected:
            raise SystemExit(f"stale source AST: {tree}")
# Registered conformance fixtures use the same pinned source serializer.
# They remain tests, rather than application Kernel certificates.
for fixture in json.loads((root/"Tests/manifest.json").read_text()).get("source_fixtures", []):
    source = (root/fixture["ptx"]).resolve()
    syntax = (root/fixture["syntax"]).resolve()
    test_root = (root/"Tests").resolve()
    if (not source.is_relative_to(test_root) or not syntax.is_relative_to(test_root) or
            source.suffix != ".ptx" or syntax.suffix != ".lean" or
            not source.is_file() or not syntax.is_file()):
        raise SystemExit(f"invalid registered source fixture: {fixture}")
    expected = export(source.read_bytes().decode("utf-8"), fixture["namespace"]).encode("utf-8")
    if syntax.read_bytes() != expected:
        raise SystemExit(f"stale registered source fixture AST: {syntax}")
print("Source audit: no placeholders/custom axioms; pinned utilities, kernel ASTs and registered test ASTs match.")
subprocess.run([sys.executable, "-I", str(root/"scripts/inventory_instruction_uses.py"), "--check"], check=True)

# Coverage is an explicit claim inventory, not an automatic semantic proof.
coverage = json.loads((root/"model-status.json").read_text())
if coverage["full_model_complete"]:
    if (not coverage["instruction_interpreter_complete"] or
            not coverage["consistency_predicate_complete"] or
            any(c["implementation"] != "complete" or c["semantic_review"] != "passed"
                for c in coverage["components"])):
        raise SystemExit("Inconsistent full-model completion claim")
pins = json.loads((root/"References/sources.lock.json").read_text())["sources"]
mathlib_pin = next(s["revision"] for s in pins if s["name"] == "Mathlib")
packages = json.loads((root/"lake-manifest.json").read_text())["packages"]
if next(p["rev"] for p in packages if p["name"] == "mathlib") != mathlib_pin:
    raise SystemExit("Mathlib dependency differs from pinned reference")
# These hashes bind each current claim to its checked Lean dependency closure.
# This is a source-identity check, not a replacement for Lean proof checking.
records = sorted((root/"References").glob("*-direct-parameter-check.json"))
for record in records:
    claim = json.loads(record.read_text())
    for relative, expected in claim["source_sha256"].items():
        source = (root/relative).resolve()
        if not source.is_relative_to(root.resolve()) or not source.is_file():
            raise SystemExit(f"missing/invalid certificate source: {record.name}: {relative}")
        if hashlib.sha256(source.read_bytes()).hexdigest() != expected:
            raise SystemExit(f"stale certificate source: {record.name}: {relative}")
for kernel, certificate in coverage["unified_kernel_certificates"].items():
    if certificate.get("checked"):
        record = root/certificate["record"]
        if record not in records:
            raise SystemExit(f"missing current kernel certificate record: {kernel}")
print(f"Current portable certificate source closures match: {len(records)} (includes composition).")

print("Full paper-model coverage: " +
      ("claimed complete" if coverage["full_model_complete"] else "INCOMPLETE") +
      "; kernels migrated: " + str(len(coverage["kernels_migrated_to_new_model"])))
