"""Full-check reports require matching cold evidence and retain public scope."""
from pathlib import Path
from tempfile import TemporaryDirectory
from unittest import TestCase
from unittest.mock import patch
import hashlib
import importlib.util
import json

script = Path(__file__).resolve().parents[1] / "generate_report.py"
spec = importlib.util.spec_from_file_location("report_under_test", script)
reporter = importlib.util.module_from_spec(spec)
spec.loader.exec_module(reporter)


class FullReportTests(TestCase):
    def setUp(self):
        parent = script.parents[1] / ".isolation/checker-unit"
        parent.mkdir(parents=True, exist_ok=True)
        self.temporary = TemporaryDirectory(dir=parent)
        self.addCleanup(self.temporary.cleanup)
        self.root = Path(self.temporary.name)
        context = patch.object(reporter, "ROOT", self.root)
        context.start()
        self.addCleanup(context.stop)
        (self.root / "Common").mkdir()
        self.source = self.root / "Common/Example.lean"
        self.source.write_text("def example : Nat := 2\n")
        for directory in ("Frontend", "Kernels", "Tests", "scripts"):
            (self.root / directory).mkdir()
        status = {"full_model_complete": False, "semantic_faithfulness_certified": False,
                  "unified_kernel_certificates": {"example": {"checked": True}},
                  "moe_pipeline_certificate": {"checked": True}}
        (self.root / "model-status.json").write_text(json.dumps(status))
        prior = {"native_input_kernels": ["example"],
                 "stream_tensormap_publication": {"mutable_global_stream_admission_complete": False}}
        (self.root / "validation.json").write_text(json.dumps(prior))
        self.log = self.root / "check.log"

    def write_log(self, include_cold=True, exit_text=""):
        sources = sorted(self.root.rglob("*.lean"))
        rows = [path.relative_to(self.root).as_posix() + ":" + hashlib.sha256(path.read_bytes()).hexdigest()
                for path in sources]
        manifest = hashlib.sha256(("\n".join(rows) + "\n").encode()).hexdigest()
        text = ("Source audit: no placeholders/custom axioms;\n"
                "Audited 1 project theorem declarations.\n"
                "Model foundation audit and all 1 kernel proof files checked by Lean.\n")
        if include_cold:
            text += f"Cold project modules checked: {len(sources)}; source SHA256: " + manifest + "\n"
        self.log.write_text(text + exit_text)

    def test_matching_cold_run_preserves_current_feature_boundaries(self):
        self.write_log()
        result = reporter.build_report(0, self.log)
        self.assertEqual(result["status"], "passed_full_project_checks")
        self.assertEqual(result["native_input_kernels"], ["example"])
        self.assertFalse(result["stream_tensormap_publication"]["mutable_global_stream_admission_complete"])
        self.assertFalse(result["full_model_complete"])
        self.assertTrue(result["full_project_cold_recompile"])

    def test_zero_exit_without_cold_manifest_is_rejected(self):
        self.write_log(include_cold=False)
        self.assertEqual(reporter.build_report(0, self.log)["status"], "failed_full_project_checks")

    def test_root_module_and_namespace_directory_match_checker_path_order(self):
        (self.root / "Common.lean").write_text("import Common.Example\n")
        self.write_log()
        sources = sorted(self.root.rglob("*.lean"))
        self.assertEqual([p.relative_to(self.root).as_posix() for p in sources],
                         ["Common/Example.lean", "Common.lean"])
        self.assertNotEqual([p.relative_to(self.root).as_posix() for p in sources],
                            sorted(p.relative_to(self.root).as_posix() for p in sources))
        report = reporter.build_report(0, self.log)
        self.assertEqual(report["status"], "passed_full_project_checks")
        self.assertEqual(report["cold_project_modules"], 2)

    def test_source_change_after_check_is_rejected(self):
        self.write_log()
        self.source.write_text("def example : Nat := 3\n")
        result = reporter.build_report(0, self.log)
        self.assertEqual(result["status"], "failed_full_project_checks")
        self.assertFalse(result["full_project_cold_recompile"])

    def test_failing_process_and_disallowed_axiom_never_become_success(self):
        self.write_log()
        self.assertEqual(reporter.build_report(1, self.log)["status"], "failed_full_project_checks")
        self.write_log(exit_text="sorryAx\n")
        self.assertEqual(reporter.build_report(0, self.log)["status"], "failed_full_project_checks")

    def test_cutlass_namespace_and_root_are_in_the_actual_checker_manifest(self):
        (self.root / "cutlass").mkdir()
        (self.root / "cutlass/Example.lean").write_text("def cutlassExample : Nat := 3\n")
        (self.root / "cutlass.lean").write_text("import cutlass.Example\n")
        self.write_log()
        result = reporter.build_report(0, self.log)
        self.assertEqual(result["errors"], [])
        self.assertEqual(result["cold_project_modules"], 3)
        self.assertIn("cutlass/Example.lean", result["source_sha256"])
        self.assertIn("cutlass.lean", result["source_sha256"])
        self.assertTrue(result["full_project_cold_recompile"])
