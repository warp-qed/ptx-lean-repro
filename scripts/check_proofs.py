"""Check each proof source and audit all project theorems in one Lean environment.

Invoke through Lake's environment. Every run compiles fresh isolated proof
modules; no cached proof result substitutes for checking the source.
"""
from pathlib import Path
import os
import argparse
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[1]
parser = argparse.ArgumentParser()
parser.add_argument("--group", choices=("all", "core", "core-existing", "moe", "moe-routing", "moe-experts", "moe-combine", "moe-pipeline", "ampere-bootstrap"), default="all")
group = parser.parse_args().group
core_proofs = sorted((ROOT / "Kernels").glob("*/*Proof.lean"))
bootstrap_proofs = sorted((ROOT / "Kernels/AmpereTiledMatmul").glob("Bootstrap*.lean"))
moe_proofs = [source for source in core_proofs if source.parent.name.startswith("MoE")]
existing_core_proofs = [source for source in core_proofs if source not in moe_proofs]
proof_groups = {
    "all": sorted(set(core_proofs + bootstrap_proofs)),
    "core": core_proofs,
    "core-existing": existing_core_proofs,
    "moe": moe_proofs,
    "ampere-bootstrap": bootstrap_proofs,
}
for family in ("routing", "experts", "combine", "pipeline"):
    directory = "MoE" + family.capitalize()
    proof_groups["moe-" + family] = [source for source in moe_proofs if source.parent.name == directory]
proofs = proof_groups[group]
if not proofs:
    raise SystemExit("No kernel proofs found")
tests = sorted((ROOT / "Tests").rglob("*.lean"))
checks = ([ROOT / "Common/PTX/Verify.lean", ROOT / "Frontend/Verify.lean", *tests, *proofs]
          if group != "ampere-bootstrap" and not group.startswith("moe") else proofs)


def module_name(source: Path) -> str:
    return ".".join(source.relative_to(ROOT).with_suffix("").parts)


def dependency_order(sources: list[Path]) -> list[Path]:
    """Respect imports between the sources being checked, and reject cycles."""
    modules = {module_name(source): source for source in sources}
    seen, visiting, ordered = set(), set(), []

    def visit(name: str) -> None:
        if name in seen:
            return
        if name in visiting:
            raise SystemExit("Cyclic proof-source imports at " + name)
        visiting.add(name)
        for line in modules[name].read_text().splitlines():
            if line.startswith("import "):
                for dependency in line[7:].split("--", 1)[0].split():
                    if dependency in modules:
                        visit(dependency)
        visiting.remove(name)
        seen.add(name)
        ordered.append(modules[name])

    for source in sources:
        visit(module_name(source))
    return ordered


def check_process(arguments: list[str], environment: dict[str, str], source: str | None = None) -> None:
    result = subprocess.run(
        arguments, cwd=ROOT, env=environment,
        input=source, stdin=None if source is not None else subprocess.DEVNULL,
        stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
        text=True, timeout=1800)
    print(result.stdout, end="", flush=True)
    if result.returncode:
        raise SystemExit(result.returncode)
    if "sorryAx" in result.stdout:
        raise SystemExit("Rejected: proof depends on sorryAx")


temporary_root = ROOT / ".isolation/tmp"
temporary_root.mkdir(parents=True, exist_ok=True)
with tempfile.TemporaryDirectory(prefix="checked-proofs-", dir=temporary_root) as cache:
    cache_root = Path(cache)
    # Lean resolves a project namespace from one search root. Mirror its
    # current Lake-built dependency tree so the fresh proof modules can share
    # that root without hiding Common/Frontend imports. Only cache-local links
    # are replaced; the Lake dependency objects remain read-only.
    dependencies = ROOT / ".lake/build/lib/lean"
    for original in dependencies.rglob("*"):
        if original.is_file():
            link = cache_root / original.relative_to(dependencies)
            link.parent.mkdir(parents=True, exist_ok=True)
            link.symlink_to(original)
    environment = os.environ.copy()
    environment["LEAN_PATH"] = str(cache_root) + os.pathsep + environment.get("LEAN_PATH", "")
    for proof in dependency_order(checks):
        relative = proof.relative_to(ROOT)
        output = cache_root / relative.with_suffix(".olean")
        output.parent.mkdir(parents=True, exist_ok=True)
        # The compiler may also emit .olean.private/.olean.server companions.
        # Remove their links before writing this source's fresh artifacts.
        for previous in output.parent.glob(output.name + "*"):
            previous.unlink()
        print("Checking " + str(relative), flush=True)
        check_process(
            ["lean", "-j1", "--root=" + str(ROOT), "-o", str(output), str(relative)],
            environment)
        if not output.is_file() or output.is_symlink():
            raise SystemExit("Lean did not produce a fresh proof module for " + str(relative))

    # Imported .olean files were all produced by the source checks above.
    # Lean's unchanged dependency collector sees every project theorem,
    # including private/generated declarations, in this combined environment.
    print("Auditing all project theorem declarations across checked modules", flush=True)
    imports = "\n".join("import " + module_name(proof) for proof in checks)
    audit_source = (
        "import Lean\n" + imports + "\n" +
        (ROOT / "scripts/axiom_audit_suffix.lean").read_text()
    )
    check_process(["lean", "-j1", "--stdin"], environment, audit_source)

print(f"Model foundation audit and all {len(proofs)} kernel proof files checked by Lean.", flush=True)
