"""Check the current repository structure; this does not run or replace Lean.

Only the four source roots are traversed. Environments, caches and private
work directories are deliberately outside discovery.
"""
from pathlib import Path
import argparse
import json
import re
import sys
import subprocess
from urllib.parse import unquote

ROOT = Path(__file__).resolve().parents[1]
SOURCE_ROOTS = ("Common", "Frontend", "Kernels", "cutlass", "Tests")


def source_inventory(root):
    sources = [p for name in SOURCE_ROOTS for p in (root / name).rglob("*.lean")]
    sources += [root / name for name in ("Common.lean", "Frontend.lean", "Kernels.lean", "cutlass.lean", "Tests.lean", "Audit.lean")
                if (root / name).is_file()]
    return {".".join(p.relative_to(root).with_suffix("").parts): p for p in sources}


def imports(path):
    result = []
    for line in path.read_text(encoding="utf-8").splitlines():
        match = re.match(r"^(?:(?:public|private) )?import\s+(.+)", line)
        if match:
            result.extend(match[1].split("--", 1)[0].split())
    return result


def check(root):
    modules = source_inventory(root)
    visited, active = set(), set()

    def visit(name):
        if name in active:
            raise ValueError("cyclic import: " + name)
        if name in visited:
            return
        active.add(name)
        for dependency in imports(modules[name]):
            if dependency in modules:
                if name.startswith("Common.PTX") and dependency.startswith(("Common.Proof", "Common.Automation", "Automation.")):
                    raise ValueError("public model imports proof/automation layer: " + name + " -> " + dependency)
                if name.startswith(("Common.", "Frontend.")) and dependency.startswith(("Kernels.", "cutlass.")):
                    raise ValueError("kernel specialization imported into common/frontend: " + name)
                if name.startswith("Kernels.") and dependency.startswith("Kernels."):
                    owner, target = name.split(".")[1], dependency.split(".")[1]
                    shared_arena = owner in {"MoERouting", "MoEExperts", "MoECombine"} and (
                        dependency == "Kernels.MoEPipeline.ArenaObservationProof" or
                        (name == f"Kernels.{owner}.NativeAllocationProof" and
                         dependency == "Kernels.MoEPipeline.ArenaNativeAllocationRules"))
                    if owner != target and owner != "MoEPipeline" and not shared_arena:
                        raise ValueError("unexpected cross-kernel dependency: " + name + " -> " + dependency)
                visit(dependency)
            elif dependency.split(".")[0] in (*SOURCE_ROOTS, "Audit"):
                raise ValueError("missing project import: " + dependency)
        active.remove(name)
        visited.add(name)

    for name in modules:
        visit(name)
    audit_closure = set()

    def collect(name):
        if name in audit_closure:
            return
        audit_closure.add(name)
        for dependency in imports(modules[name]):
            if dependency in modules:
                collect(dependency)

    collect("Audit")
    if audit_closure != set(modules):
        raise ValueError("Audit does not cover current source modules: " + str(sorted(set(modules) - audit_closure)))
    status = json.loads((root / "model-status.json").read_text(encoding="utf-8"))
    for component in status["components"]:
        paths = component.get("module", [])
        for relative in paths if isinstance(paths, list) else [paths]:
            if not (root / relative).is_file():
                raise ValueError("missing component source: " + relative)
    manifest = json.loads((root / "Benchmarks/manifest.json").read_text(encoding="utf-8"))
    expected = set(status["kernels_migrated_to_new_model"])
    if set(entry["name"] for entry in manifest["kernels"]) != expected:
        raise ValueError("benchmark/current-kernel manifest mismatch")
    for entry in manifest["kernels"]:
        directory = root / "Kernels" / entry["name"]
        for name in ("kernel.ptx", "Ptx.lean", "Kernel.lean", "Proof.lean", "README.md"):
            if not (directory / name).is_file():
                raise ValueError("missing kernel-owned artifact: " + str(directory / name))
        readme = (directory / "README.md").read_text(encoding="utf-8")
        for number in range(1, 12):
            if not re.search(rf"(?m)^## {number}\. ", readme):
                raise ValueError(f"missing README section {number}: {entry['name']}")
    for directory_name in sorted(expected | {"MoEPipeline"}):
        readme = (root / "Kernels" / directory_name / "README.md").read_text(encoding="utf-8")
        for number in range(1, 12):
            if not re.search(rf"(?m)^## {number}\. ", readme):
                raise ValueError(f"missing README section {number}: {directory_name}")
        for number in range(1, 7):
            if not re.search(rf"(?m)^### 7\.{number} ", readme):
                raise ValueError(f"missing proof-process section 7.{number}: {directory_name}")
    for directory in (root / "Kernels").iterdir():
        if directory.is_dir() and directory.name not in expected | {"MoEPipeline"}:
            raise ValueError("unregistered kernel directory: " + str(directory))
    catalog = json.loads((root / "Tests/manifest.json").read_text(encoding="utf-8"))
    for entry in catalog["entries"]:
        if entry["kind"] not in {"Allowed", "Forbidden", "Boundary", "Regression"}:
            raise ValueError("unknown semantic test category")
        source = (root / entry["source"]).read_text(encoding="utf-8")
        if not re.search(r"(?m)^theorem " + re.escape(entry["theorem"]) + r"\b", source):
            raise ValueError("semantic test catalog references a missing theorem: " + entry["theorem"])
    documents = [root / "README.md", root / "AGENTS.md"]
    for name in (*SOURCE_ROOTS, "Docs", "References", "Benchmarks"):
        documents.extend((root / name).rglob("*.md"))
    for document in documents:
        for target in re.findall(r"(?<!!)\[[^\]]*\]\(([^)]+)\)", document.read_text(encoding="utf-8")):
            target = target.split("#", 1)[0].strip("<>")
            if not target or re.match(r"[a-zA-Z][a-zA-Z0-9+.-]*:", target):
                continue
            if not (document.parent / unquote(target)).resolve().exists():
                raise ValueError(f"broken document link: {document.relative_to(root)} -> {target}")
    for path in list((root / "References").rglob("*")) + list((root / "Kernels").rglob("*")) + list((root / "cutlass").rglob("*")):
        if path.is_file() and re.search(r"(?:stage\d+|forward-check|continuation|superseded)", path.name, re.I):
            raise ValueError("development checkpoint in public tree: " + str(path.relative_to(root)))
    return {"project_modules": len(modules), "kernels": len(expected),
            "composition": "MoEPipeline", "document_links": "passed",
            "import_cycles": "absent", "kernel_specializations_in_common": "absent",
            "audit_source_closure": "complete", "lean_executed": False,
            "semantic_faithfulness_certified": False}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    try:
        result = check(ROOT)
        subprocess.run([sys.executable, str(ROOT / "scripts/generate_module_index.py"), "--check"], check=True, stdout=subprocess.DEVNULL)
    except (ValueError, OSError, KeyError) as error:
        sys.exit(str(error))
    report = json.dumps(result, ensure_ascii=False, indent=2) + "\n"
    if args.output:
        args.output.write_text(report, encoding="utf-8")
    print(report, end="")


if __name__ == "__main__":
    main()
