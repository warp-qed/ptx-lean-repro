"""Dependency/lookup regressions for the proof checker's trust boundary."""
from pathlib import Path
from tempfile import TemporaryDirectory
from unittest import TestCase
from unittest.mock import patch
import importlib.util
import os

script = Path(__file__).resolve().parents[1] / "check_proofs.py"
spec = importlib.util.spec_from_file_location("proof_checker_under_test", script)
checker = importlib.util.module_from_spec(spec)
spec.loader.exec_module(checker)


class DependencyClosureTests(TestCase):
    def setUp(self):
        temporary_root = script.parents[1] / ".isolation/checker-unit"
        temporary_root.mkdir(parents=True, exist_ok=True)
        self.temporary = TemporaryDirectory(dir=temporary_root)
        self.addCleanup(self.temporary.cleanup)
        self.root = Path(self.temporary.name)
        self.patch = patch.object(checker, "ROOT", self.root)
        self.patch.start()
        self.addCleanup(self.patch.stop)
        self.memory = self.write("Common/PTX/Semantics/Memory.lean", "def answer : Nat := 2\n")
        self.bridge = self.write("Common/Bridge.lean", "public import Common.PTX.Semantics.Memory\n")
        self.proof = self.write("Kernels/Tiny/Proof.lean", "import Common.Bridge\n")
        self.unrelated = self.write("Frontend/Unrelated.lean", "import Init\n")

    def write(self, name, content):
        path = self.root / name
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(content)
        return path

    def test_transitive_model_is_compiled_before_proof(self):
        self.assertEqual(checker.dependency_order([self.proof]),
                         [self.memory, self.bridge, self.proof])

    def test_missing_source_cannot_fall_back_to_cached_object(self):
        self.bridge.write_text("import Common.Missing\n")
        self.write(".lake/build/lib/lean/Common/Missing.olean", "obsolete object")
        with self.assertRaisesRegex(SystemExit, "Missing project source"):
            checker.dependency_order([self.proof])

    def test_cycle_is_rejected(self):
        self.memory.write_text("private import Common.Bridge\n")
        with self.assertRaisesRegex(SystemExit, "Cyclic project-source imports"):
            checker.dependency_order([self.proof])

    def test_old_project_lookup_root_is_removed_but_external_library_is_kept(self):
        old = self.root / "old-artifacts"
        (old / "Common/PTX/Semantics").mkdir(parents=True)
        (old / "Common/PTX/Semantics/Memory.olean").write_bytes(b"stale")
        external = self.root / "pinned-mathlib"
        external.mkdir()
        environment = {"LEAN_PATH": os.pathsep.join([str(old), str(external)])}
        self.assertEqual(checker.external_lean_paths(environment), [str(external)])

    def test_full_audit_closure_can_be_checked_against_owned_sources(self):
        audit = self.write("Audit.lean", "import Kernels.Tiny.Proof\nimport Frontend.Unrelated\n")
        self.assertEqual(set(checker.dependency_order([audit])), set(checker.project_sources()))


class ParallelDependencyTests(TestCase):
    def test_independent_roots_overlap_but_join_waits_for_both_branches(self):
        from threading import Event, Lock, Thread
        roots_ready, release = Event(), Event()
        lock, started, done, active, peak, failures = Lock(), set(), set(), [0], [0], []
        dependencies = {"a": set(), "b": set(), "c": {"a"}, "d": {"b"}, "join": {"c", "d"}}

        def action(node):
            with lock:
                self.assertTrue(dependencies[node] <= done)
                started.add(node)
                active[0] += 1
                peak[0] = max(peak[0], active[0])
                if {"a", "b"} <= started:
                    roots_ready.set()
            if node in {"a", "b"} and not release.wait(5):
                raise RuntimeError("root release timed out")
            with lock:
                done.add(node)
                active[0] -= 1

        def run():
            try:
                checker.schedule_checks(list(dependencies), dependencies, action, 2)
            except BaseException as error:
                failures.append(error)

        worker = Thread(target=run)
        worker.start()
        try:
            self.assertTrue(roots_ready.wait(3), "independent roots did not run concurrently")
            with lock:
                self.assertEqual(started, {"a", "b"})
        finally:
            release.set()
            worker.join(5)
        self.assertFalse(worker.is_alive())
        self.assertEqual(failures, [])
        self.assertEqual(done, set(dependencies))
        self.assertEqual(peak[0], 2)

    def test_failure_never_releases_descendants(self):
        from threading import Lock
        started, lock = set(), Lock()
        dependencies = {"bad": set(), "independent": set(), "child": {"bad"}, "audit": {"child", "independent"}}

        def action(node):
            with lock:
                started.add(node)
            if node == "bad":
                raise RuntimeError("compiler failed")

        with self.assertRaisesRegex(RuntimeError, "compiler failed"):
            checker.schedule_checks(list(dependencies), dependencies, action, 2)
        self.assertNotIn("child", started)
        self.assertNotIn("audit", started)

    def test_unknown_dependencies_and_cycles_are_rejected(self):
        with self.assertRaisesRegex(ValueError, "outside the checked closure"):
            checker.schedule_checks(["a"], {"a": {"missing"}}, lambda _: None, 2)
        with self.assertRaisesRegex(ValueError, "cycle"):
            checker.schedule_checks(["a", "b"], {"a": {"b"}, "b": {"a"}}, lambda _: None, 2)


class CompilerFailureDiagnosticsTests(TestCase):
    def run_failure(self, arguments):
        from contextlib import redirect_stdout
        from io import StringIO
        output = StringIO()
        with redirect_stdout(output), self.assertRaises(SystemExit) as failure:
            checker.check_process(arguments, os.environ.copy(), label="Kernels/Example/Proof.lean")
        self.assertEqual(failure.exception.code, 1)
        self.assertIn("Kernels/Example/Proof.lean", output.getvalue())
        return output.getvalue()

    def test_real_child_signal_keeps_name_and_source(self):
        import shutil, sys
        if os.name != "posix" or not shutil.which("prlimit"):
            self.skipTest("requires POSIX prlimit and process signals")
        output = self.run_failure([sys.executable, "-c", "import os,signal;os.kill(os.getpid(),signal.SIGTERM)"])
        self.assertIn("SIGTERM (15)", output)
        self.assertIn("child returncode=-15", output)

    def test_real_child_exit_keeps_source_and_partial_output(self):
        import shutil, sys
        if os.name != "posix" or not shutil.which("prlimit"):
            self.skipTest("requires POSIX prlimit")
        output = self.run_failure([sys.executable, "-c", "import sys;print('compiler context');sys.exit(7)"])
        self.assertIn("compiler context", output)
        self.assertIn("compiler exit code=7", output)

    def test_timeout_retains_partial_output_and_names_module(self):
        import subprocess
        with patch.object(checker.subprocess, "run", side_effect=
                          subprocess.TimeoutExpired(["lean"], 1800, output=b"last diagnostic")):
            output = self.run_failure(["lean", "-j2", "Example.lean"])
        self.assertIn("last diagnostic", output)
        self.assertIn("timeout1800s", output)

    def test_success_status_cannot_hide_sorry_axiom(self):
        import subprocess
        result = subprocess.CompletedProcess(["lean"], 0, "proof depends on sorryAx\n")
        from contextlib import redirect_stdout
        from io import StringIO
        with redirect_stdout(StringIO()), patch.object(checker.subprocess, "run", return_value=result), \
                self.assertRaisesRegex(SystemExit, "Kernels/Example/Proof.lean depends on sorryAx"):
            checker.check_process(["lean"], os.environ.copy(), label="Kernels/Example/Proof.lean")
