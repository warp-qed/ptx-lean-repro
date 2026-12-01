"""Check every kernel proof with Lean; native code export is a separate task.
Invoke through Lake's environment so dependency search paths are inherited.
"""
from pathlib import Path
import os
import subprocess

ROOT = Path(__file__).resolve().parents[1]
proofs = sorted((ROOT/"Kernels").glob("*/Proof.lean"))
if not proofs:
    raise SystemExit("No kernel proofs found")
tests = sorted((ROOT/"Tests").rglob("*.lean"))
checks = [ROOT/"Common/PTX/Verify.lean", ROOT/"Frontend/Verify.lean", *tests, *proofs]
for proof in checks:
    relative = str(proof.relative_to(ROOT))
    print("Checking "+relative, flush=True)
    result = subprocess.run(
        ["lean", "-j1", relative], cwd=ROOT, env=os.environ.copy(),
        stdin=subprocess.DEVNULL, stdout=subprocess.PIPE,
        stderr=subprocess.STDOUT, text=True, timeout=1800)
    print(result.stdout, end="", flush=True)
    if result.returncode:
        raise SystemExit(result.returncode)
    if "sorryAx" in result.stdout:
        raise SystemExit("Rejected: proof depends on sorryAx")
    print("Auditing all project theorem declarations visible in "+relative, flush=True)
    audit_source = "import Lean\n" + proof.read_text() + "\n" + (ROOT/"scripts/axiom_audit_suffix.lean").read_text()
    audit = subprocess.run(
        ["lean", "-j1", "--stdin"], cwd=ROOT, env=os.environ.copy(),
        input=audit_source, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
        text=True, timeout=1800)
    print(audit.stdout, end="", flush=True)
    if audit.returncode:
        raise SystemExit(audit.returncode)
    if "sorryAx" in audit.stdout:
        raise SystemExit("Rejected: project theorem audit found sorryAx")
print(f"Model foundation audit and all {len(proofs)} kernel proof files checked by Lean.", flush=True)
