"""Generate current validation from a completed cold full-check log.

This records evidence; it never proves semantic faithfulness. A zero exit
code without the final Lean audit and proof-checker markers is rejected.
"""
from pathlib import Path
import argparse
import datetime
import hashlib
import json
import re
import sys

ROOT = Path(__file__).resolve().parents[1]


def build_report(exit_code, log):
    status = json.loads((ROOT / "model-status.json").read_text(encoding="utf-8"))
    text = log.read_text(encoding="utf-8", errors="replace") if log.is_file() else ""
    audits = re.findall(r"Audited (\d+) project theorem declarations\.", text)
    proof_marker = re.search(r"Model foundation audit and all \d+ kernel proof files checked by Lean\.", text)
    source_marker = "Source audit: no placeholders/custom axioms;" in text
    errors = []
    if exit_code:
        errors.append(f"check command exited {exit_code}")
    if not audits or not proof_marker or not source_marker:
        errors.append("missing source/final Lean audit/proof-checker completion evidence")
    if "sorryAx" in text:
        errors.append("disallowed proof dependency in check log")
    files = []
    for directory in ("Common", "Frontend", "Kernels", "cutlass", "Tests", "scripts"):
        for path in (ROOT / directory).rglob("*"):
            if path.is_file() and path.suffix in (".lean", ".py", ".sh", ".ptx"):
                if "__pycache__" not in path.parts:
                    files.append(path)
    files += [ROOT / name for name in ("Common.lean", "Frontend.lean", "Kernels.lean", "cutlass.lean", "Tests.lean", "Audit.lean")]
    sources = {p.relative_to(ROOT).as_posix(): hashlib.sha256(p.read_bytes()).hexdigest()
               for p in sorted(files) if p.is_file()}
    now = datetime.datetime.now(datetime.timezone.utc).isoformat()
    lean_sources = {name: digest for name, digest in sources.items()
                    if name.endswith(".lean") and not name.startswith("scripts/")}
    # Match the checker's Path ordering: Common/... precedes Common.lean.
    # Plain string ordering reverses that prefix pair and changes the digest.
    digest_rows = [name + ":" + lean_sources[name]
                   for name in sorted(lean_sources, key=Path)]
    source_digest = hashlib.sha256(("\n".join(digest_rows) + "\n").encode()).hexdigest()
    cold_checks = re.findall(r"Cold project modules checked: (\d+); source SHA256: ([0-9a-f]{64})", text)
    if not cold_checks or cold_checks[-1] != (str(len(lean_sources)), source_digest):
        errors.append("missing or mismatched cold project source manifest")
    prior_path = ROOT / "validation.json"
    prior = json.loads(prior_path.read_text(encoding="utf-8")) if prior_path.is_file() else {}
    return {
        **prior,
        "schema_version": 7, "host": "hina",
        "status": "failed_full_project_checks" if errors else "passed_full_project_checks",
        "checked_at_utc": now, "full_model_complete": status["full_model_complete"],
        "semantic_faithfulness_certified": status["semantic_faithfulness_certified"],
        "current_tree_revalidation_pending": bool(errors),
        "whole_project_revalidation_pending": bool(errors),
        "checked_scope": "cold full project check; no project artifact reuse",
        "full_project_cold_recompile": not errors,
        "full_project_axiom_audit_passed": not errors,
        "cold_project_modules": len(lean_sources),
        "cold_project_source_digest": source_digest,
        "source_sha256": sources,
        "check_log_sha256": hashlib.sha256(text.encode()).hexdigest(),
        "project_theorems_axiom_audited": int(audits[-1]) if audits else None,
        "unified_kernel_certificates": status["unified_kernel_certificates"],
        "moe_pipeline_certificate": status["moe_pipeline_certificate"],
        "axioms_allowed": ["propext", "Classical.choice", "Quot.sound"],
        "errors": errors,
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--exit-code", type=int, required=True)
    parser.add_argument("--log", type=Path, required=True)
    parser.add_argument("--output", type=Path, default=ROOT / "validation.json")
    args = parser.parse_args()
    report = build_report(args.exit_code, args.log)
    args.output.write_text(json.dumps(report, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")
    if not report["errors"] and args.output.resolve() == (ROOT / "validation.json").resolve():
        path = ROOT / "model-status.json"
        status = json.loads(path.read_text(encoding="utf-8"))
        status["current_tree_revalidation_pending"] = False
        status["whole_project_revalidation_pending"] = False
        status["current_kernel_certificates_pending"] = False
        path.write_text(json.dumps(status, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")
    print("Validation record: " + report["status"])
    return bool(report["errors"])


if __name__ == "__main__":
    sys.exit(main())
