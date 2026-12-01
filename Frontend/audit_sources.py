"""Refuse proof placeholders and verify the vendored parser's identity."""
from pathlib import Path
import hashlib
import json
import re

root = Path(__file__).resolve().parents[1]
for p in [root/"Common.lean", root/"Kernels.lean", *sorted((root/"Common").rglob("*.lean")),
          *sorted((root/"Kernels").rglob("*.lean"))]:
    # A conservative source gate; #print axioms and Lean checking remain necessary.
    source = p.read_text(encoding="utf-8")
    if re.search(r"\b(?:sorry|admit)\b|(?m:^\s*axiom\s)", source):
        raise SystemExit(f"proof placeholder/custom axiom: {p}")
vendor = root/"Frontend/vendor/tx_verify"
pin = json.loads((vendor/"UPSTREAM.json").read_text())
assert pin["sha256"] == hashlib.sha256((vendor/"parse_ptx.py").read_bytes()).hexdigest()
print("Source audit: no placeholders/custom axiom declarations; parser hash matches.")
