"""Refuse proof placeholders and verify the vendored parser's identity."""
from pathlib import Path
import hashlib
import json
import re
import sys

root = Path(__file__).resolve().parents[1]
for p in [root/"Common.lean", root/"Kernels.lean", root/"Frontend.lean",
          *sorted((root/"Frontend").rglob("*.lean")), *sorted((root/"Common").rglob("*.lean")),
          *sorted((root/"Kernels").rglob("*.lean")), *sorted((root/"Tests").rglob("*.lean"))]:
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
sys.path.insert(0,str(vendor))
from export_lean import export
for kernel in sorted((root/"Kernels").glob("*/kernel.ptx")):
    tree=kernel.with_name("Ptx.lean")
    if tree.exists():
        expected=export(kernel.read_bytes().decode("utf-8"),f"Kernels.{kernel.parent.name}.Source").encode("utf-8")
        if tree.read_bytes()!=expected:
            raise SystemExit(f"stale source AST: {tree}")
print("Source audit: no placeholders/custom axioms; pinned utilities and generated source ASTs match.")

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
print("Full paper-model coverage: " +
      ("claimed complete" if coverage["full_model_complete"] else "INCOMPLETE") +
      "; kernels migrated: " + str(len(coverage["kernels_migrated_to_new_model"])))
