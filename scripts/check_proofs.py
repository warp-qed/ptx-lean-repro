"""Check each proof source and audit all project theorems in one Lean environment.

Invoke through Lake's environment. Every run compiles the complete project-owned dependency closure in an empty
project cache. Only pinned external library artifacts may be reused.
"""
from pathlib import Path
import os
import argparse
import subprocess
import tempfile
import re
import resource

ROOT = Path(__file__).resolve().parents[1]
def module_name(source: Path) -> str:
    return ".".join(source.relative_to(ROOT).with_suffix("").parts)


def project_sources() -> list[Path]:
    sources = [path for directory in ("Common", "Frontend", "Kernels", "Tests")
               for path in (ROOT / directory).rglob("*.lean")]
    sources += [ROOT / name for name in ("Common.lean", "Frontend.lean", "Kernels.lean", "Tests.lean", "Audit.lean")
                if (ROOT / name).is_file()]
    return sorted(set(sources))


def source_imports(source: Path) -> list[str]:
    names = []
    for line in source.read_text().splitlines():
        match = re.match(r"^(?:(?:public|private) )?import +(.*)$", line)
        if match:
            names.extend(match[1].split("--", 1)[0].split())
    return names


def dependency_order(sources: list[Path]) -> list[Path]:
    """Compile all project-owned imports, including helpers outside the roots."""
    modules = {module_name(source): source for source in project_sources()}
    seen, visiting, ordered = set(), set(), []

    def visit(name: str) -> None:
        if name in seen:
            return
        if name in visiting:
            raise SystemExit("Cyclic project-source imports at " + name)
        if name not in modules:
            if name.split(".", 1)[0] in {"Common", "Frontend", "Kernels", "Tests", "Audit"}:
                raise SystemExit("Missing project source for " + name)
            return
        visiting.add(name)
        for dependency in source_imports(modules[name]):
            visit(dependency)
        visiting.remove(name)
        seen.add(name)
        ordered.append(modules[name])

    for source in sources:
        visit(module_name(source))
    return ordered


def external_lean_paths(environment: dict[str, str]) -> list[str]:
    """Never fall back to a previously compiled copy of this project."""
    own_cache = (ROOT / ".lake/build/lib/lean").resolve()
    result = []
    for value in environment.get("LEAN_PATH", "").split(os.pathsep):
        if not value:
            continue
        path = Path(value).resolve()
        project_markers = [path / "Common/PTX/Semantics/Memory.olean", path / "Common/PTX/Memory.olean"]
        if path != own_cache and not any(marker.is_file() for marker in project_markers):
            result.append(value)
    return result


def child_limits() -> None:
    resource.setrlimit(resource.RLIMIT_AS, (16 * 1024**3, 16 * 1024**3))


def check_process(arguments: list[str], environment: dict[str, str], source: str | None = None) -> None:
    result = subprocess.run(
        arguments, cwd=ROOT, env=environment,
        input=source, stdin=None if source is not None else subprocess.DEVNULL,
        stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
        text=True, timeout=1800, preexec_fn=child_limits)
    print(result.stdout, end="", flush=True)
    if result.returncode:
        raise SystemExit(result.returncode)
    if "sorryAx" in result.stdout:
        raise SystemExit("Rejected: proof depends on sorryAx")


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--group", choices=("all", "core", "core-existing", "moe", "moe-routing", "moe-experts", "moe-combine", "moe-pipeline"), default="all")
    group = parser.parse_args().group
    core_proofs = sorted((ROOT / "Kernels").glob("*/*Proof.lean"))
    moe_proofs = [source for source in core_proofs if source.parent.name.startswith("MoE")]
    existing_core_proofs = [source for source in core_proofs if source not in moe_proofs]
    proof_groups = {
        "all": core_proofs,
        "core": core_proofs,
        "core-existing": existing_core_proofs,
        "moe": moe_proofs,
    }
    for family in ("routing", "experts", "combine", "pipeline"):
        directory = "MoE" + family.capitalize()
        proof_groups["moe-" + family] = [source for source in moe_proofs if source.parent.name == directory]
    proofs = proof_groups[group]
    if not proofs:
        raise SystemExit("No kernel proofs found")
    tests = sorted((ROOT / "Tests").rglob("*.lean"))
    checks = ([ROOT / "Tests/Integration/ModelSmoke.lean", ROOT / "Frontend/Verify.lean", *tests, *proofs]
              if not group.startswith("moe") else proofs)


    temporary_root = ROOT / ".isolation/tmp"
    temporary_root.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(prefix="checked-proofs-", dir=temporary_root) as cache:
        cache_root = Path(cache)
        # Start with no project artifacts. A fresh root alone is insufficient
        # if stale project objects remain later in LEAN_PATH.
        if any(cache_root.iterdir()):
            raise SystemExit("Proof check requires an empty project cache")
        environment = os.environ.copy()
        environment["LEAN_PATH"] = os.pathsep.join([str(cache_root), *external_lean_paths(environment)])
        if group in {"all", "core"}:
            owned = project_sources()
            audit = ROOT / "Audit.lean"
            if audit.is_file() and set(dependency_order([audit])) != set(owned):
                raise SystemExit("Audit.lean must import every project module before a full check")
            checks = owned
        for proof in dependency_order(checks):
            relative = proof.relative_to(ROOT)
            output = cache_root / relative.with_suffix(".olean")
            output.parent.mkdir(parents=True, exist_ok=True)
            # The compiler may also emit .olean.private/.olean.server companions.
            # Remove any prior cache-local companions before writing fresh artifacts.
            for previous in output.parent.glob(output.name + "*"):
                previous.unlink()
            print("Checking " + str(relative), flush=True)
            check_process(
                ["lean", "-j2", "--root=" + str(ROOT), "-o", str(output), str(relative)],
                environment)
            if not output.is_file() or output.is_symlink():
                raise SystemExit("Lean did not produce a fresh proof module for " + str(relative))

        # The checked full Audit source already runs the dependency collector.
        # Selected groups receive the same audit over their complete fresh closure.
        if group not in {"all", "core"} or not (ROOT / "Audit.lean").is_file():
            print("Auditing all project theorem declarations across checked modules", flush=True)
            imports = "\n".join("import " + module_name(proof) for proof in checks)
            audit_source = (
                "import Lean\n" + imports + "\n" +
                (ROOT / "scripts/axiom_audit_suffix.lean").read_text()
            )
            check_process(["lean", "-j2", "--stdin"], environment, audit_source)

    print(f"Model foundation audit and all {len(proofs)} kernel proof files checked by Lean.", flush=True)


if __name__ == "__main__":
    main()
