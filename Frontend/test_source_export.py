"""Exercise source serialization across the Python/Lean trust boundary.

These executable fixtures verify preservation, escaping, chunk joining and
explicit rejection. They do not prove that the parser/serializer is verified.
"""
from pathlib import Path
import hashlib
import json
import os
import re
import subprocess
import sys
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]
VENDOR = ROOT / "Frontend/vendor/tx_verify"
sys.path.insert(0, str(VENDOR))
sys.path.insert(0, str(ROOT / "Frontend"))
from export_source import export

class SourceExport(unittest.TestCase):
    built_modules = set()

    def check_lean(self, source, assertions, namespace="ExportFixture.Test", imports=""):
        generated = export(source, namespace)
        # Default Lake targets do not include every fixture support module.
        # Build the actual imports before compiling generated files directly;
        # Lake checks their transitive dependencies against the current source.
        modules = set(re.findall(r"^import\s+([A-Za-z0-9_.]+)\s*$",
                                 generated + "\n" + imports, re.MULTILINE))
        pending = sorted(modules - self.built_modules)
        if pending:
            built = subprocess.run(["lake", "build", *["+" + name + ":olean" for name in pending]],
                cwd=ROOT, stdin=subprocess.DEVNULL, capture_output=True, text=True, timeout=1800)
            self.assertEqual(built.returncode, 0, built.stdout + built.stderr)
            self.built_modules.update(pending)
        with tempfile.TemporaryDirectory(prefix="source-export-", dir=ROOT/".isolation") as directory:
            path = Path(directory)/"Source.lean"
            env = os.environ.copy()
            if imports:
                # Keep the generated module unchanged. Compile it first, then
                # check the common interpreter imports in a separate proof file.
                path.write_text(generated,encoding="utf-8")
                built = subprocess.run(["lean","-j2","--root="+directory,"-o",
                    str(Path(directory)/"Source.olean"),str(path)],cwd=ROOT,env=env,
                    stdin=subprocess.DEVNULL,capture_output=True,text=True,timeout=1800)
                self.assertEqual(built.returncode,0,built.stdout+built.stderr)
                path = Path(directory)/"Proof.lean"
                path.write_text("import Source\n"+imports+"\nset_option maxRecDepth 4096\n"+
                    assertions+"\n",encoding="utf-8")
                env["LEAN_PATH"] = directory+os.pathsep+env.get("LEAN_PATH","")
            else:
                path.write_text(generated+"\nset_option maxRecDepth 4096\n"+assertions+"\n",encoding="utf-8")
            result = subprocess.run(["lean","-j2",str(path)],cwd=ROOT,env=env,
                stdin=subprocess.DEVNULL,capture_output=True,text=True,timeout=1800)
            self.assertEqual(result.returncode,0,result.stdout+result.stderr)
            self.assertNotIn("sorryAx",result.stdout+result.stderr)
            self.assertNotIn("declaration uses `sorry`",result.stdout+result.stderr)
            for raw in re.findall(r"depends on axioms:\s*\[([^\]]*)\]",result.stdout):
                dependencies={name.strip() for name in raw.split(",") if name.strip()}
                self.assertLessEqual(dependencies,{"propext","Classical.choice","Quot.sound"})
        return generated

    def test_crlf_unicode_reserved_name(self):
        source = ('.version 7.0\r\n.target sm_80\r\n.address_size 64\r\n'
                  '.file 1 "模型😀.cu"\r\n.visible .entry module() { ret; }\r\n')
        digest = hashlib.sha256(source.encode("utf-8")).hexdigest()
        self.check_lean(source,
            'example : ExportFixture.Test.sourceFunction0.name = "module" := rfl\n'
            f'example : ExportFixture.Test.module.sourceSha256 = "{digest}" := rfl\n'
            'example : ExportFixture.Test.module.directives[3]? = '
            'some [".file","1","\\\"模型😀.cu\\\""] := rfl')

    def test_scopes_guards_and_operand_structure(self):
        source = ('.version 7.0\n.target sm_80\n.address_size 64\n'
          '.visible .entry copy() { .reg .pred %p; { '
          '@!%p cp.async.ca.shared.global [%dst+16], [%src], 16, 4; } ret; }\n')
        self.check_lean(source,
          'example : ExportFixture.Test.sourceFunction0.body = ['
          '.declaration [".reg",".pred","%p"],'
          '.scope [.instruction (some ("%p",true)) "cp.async.ca.shared.global" ['
          '.address [.offset "+" (.register "%dst") (.literal "16")],'
          '.address [.register "%src"],.literal "16",.literal "4"]],'
          '.instruction none "ret" []] := rfl')

    def test_chunked_function_body(self):
        source = ('.version 7.0\n.target sm_80\n.address_size 64\n'
          '.visible .entry long_name() {\n' + 'mov.u32 %r0, 0;\n'*600 + 'ret; }\n')
        self.check_lean(source,
            'example : ExportFixture.Test.sourceFunction0.body.length = 601 := rfl\n'
            'example : ExportFixture.Test.sourceFunction0.body[600]? = '
            'some (.instruction none "ret" []) := rfl')
        self.assertEqual(export(source,"ExportFixture.Test"),export(source,"ExportFixture.Test"))

    def test_source_name_is_data_not_lean_code(self):
        source = '.version 7.0\n.target sm_80\n.address_size 64\n.visible .entry $kernel() { ret; }\n'
        self.check_lean(source,
            'example : ExportFixture.Test.sourceFunction0.name = "$kernel" := rfl')





    def test_predicate_source_to_unified_admission(self):
        source=(ROOT/"Tests/Frontend/fixtures/Predicate.ptx").read_text(encoding="utf-8")
        assertions="""open PTX.Model
def ExportFixture.Test.predicateTags (program : List Instruction) : List Nat :=
  program.map (fun instruction=>match instruction.opcode with
    | .scalar (.compare _ (.float .f32) _ _ _ _ none)=>0
    | .scalar (.compare _ (.float .f32) _ _ _ _ (some _))=>1
    | .scalar (.select (.float .f32) ..)=>2
    | .scalar (.compare _ (.float .f64) ..)=>3
    | .scalar (.select (.float .f64) ..)=>4
    | .scalar .exit=>5 | _=>99)
theorem ExportFixture.Test.source_predicate_forms_preserved :
  (PTX.Model.Source.decodeFlatEntryBody ExportFixture.Test.sourceFunction0 []).map
    ExportFixture.Test.predicateTags=.ok [0,1,2,3,4,5] := rfl
theorem ExportFixture.Test.source_predicate_combination_preserved :
  (do
    let program←PTX.Model.Source.decodeFlatEntryBody ExportFixture.Test.sourceFunction0 []
    pure (program[1]?.bind fun instruction=>match instruction.opcode with
      | .scalar (.compare _ _ dst other _ _ combine)=>some (dst,other,combine.map (fun pair : PredicateBinary × PredicateOperand=>(pair.1,pair.2.register,pair.2.negate)))
      | _=>none))=.ok (some (6,some 7,some (.and,8,true))) := rfl
theorem ExportFixture.Test.source_predicate_program_admitted :
  (PTX.Model.Source.decodeFlatEntryBody ExportFixture.Test.sourceFunction0 []).bind
    (fun program=>(checkFoundationProgram program).mapError (fun _=>"rejected"))=.ok () := rfl
#print axioms ExportFixture.Test.source_predicate_forms_preserved
#print axioms ExportFixture.Test.source_predicate_combination_preserved
#print axioms ExportFixture.Test.source_predicate_program_admitted
"""
        self.check_lean(source,assertions,imports="import Frontend.Entry\nimport Common.PTX.Syntax.Admission")

    def test_shuffle_source_to_unified_admission(self):
        source=(ROOT/"Tests/Frontend/fixtures/Shuffle.ptx").read_text(encoding="utf-8")
        assertions="""open PTX.Model
def ExportFixture.Test.shuffleTags (program : List Instruction) : List Nat :=
  program.map (fun instruction=>match instruction.opcode with
    | .shuffle spec=>match spec.mode with
      | .up=>0 | .down=>1 | .butterfly=>2 | .index=>3
    | .scalar .exit=>4 | _=>99)
theorem ExportFixture.Test.source_shuffle_modes_preserved :
  (PTX.Model.Source.decodeFlatEntryBody ExportFixture.Test.sourceFunction0 []).map
    ExportFixture.Test.shuffleTags=.ok [0,1,2,3,4] := rfl
theorem ExportFixture.Test.source_shuffle_predicate_preserved :
  (do
    let program←PTX.Model.Source.decodeFlatEntryBody ExportFixture.Test.sourceFunction0 []
    pure (program[0]?.bind fun instruction=>match instruction.opcode with
      | .shuffle spec=>some (spec.dst,spec.predicateDst)
      | _=>none))=.ok (some (0,some 8)) := rfl
theorem ExportFixture.Test.source_shuffle_program_admitted :
  (PTX.Model.Source.decodeFlatEntryBody ExportFixture.Test.sourceFunction0 []).bind
    (fun program=>(checkFoundationProgram program).mapError (fun _=>"rejected"))=.ok () := rfl
#print axioms ExportFixture.Test.source_shuffle_modes_preserved
#print axioms ExportFixture.Test.source_shuffle_predicate_preserved
#print axioms ExportFixture.Test.source_shuffle_program_admitted
"""
        self.check_lean(source,assertions,imports="import Frontend.Entry\nimport Common.PTX.Syntax.Admission")

    def test_single_direction_fence_source_module_and_common_run(self):
        source=(ROOT/"Tests/Frontend/fixtures/OrdinaryDirectionalFence.ptx").read_text(encoding="utf-8")
        assertions='''open PTX.Model
theorem ExportFixture.Test.ordinary_directional_module_program :
  (Source.decodeSingleEntryModule ExportFixture.Test.module []).map (fun checked=>checked.program)=
    .ok PTX.Model.Tests.OrdinaryDirectionalFence.program := by rfl
theorem ExportFixture.Test.ordinary_directional_source_body :
  ExportFixture.Test.sourceFunction0=PTX.Model.Tests.OrdinaryDirectionalFence.sourceEntry := rfl
theorem ExportFixture.Test.ordinary_directional_source_run (oracle : Oracle) :
  (PTX.Model.Tests.OrdinaryDirectionalFence.executed oracle).status=.exited ∧
    (PTX.Model.Tests.OrdinaryDirectionalFence.executed oracle).query=0 ∧
    (PTX.Model.Tests.OrdinaryDirectionalFence.executed oracle).events=
      PTX.Model.Tests.OrdinaryDirectionalFence.events :=
  PTX.Model.Tests.OrdinaryDirectionalFence.actual_common_run oracle
#print axioms ExportFixture.Test.ordinary_directional_module_program
#print axioms ExportFixture.Test.ordinary_directional_source_run
'''
        self.check_lean(source,assertions,imports="import Tests.Frontend.OrdinaryDirectionalFence")

    def test_fence_source_to_unified_admission(self):
        # Preserve existing controls and the actual directional range operand.
        source=(ROOT/"Tests/Frontend/fixtures/Fence.ptx").read_text(encoding="utf-8")
        assertions="""open PTX.Model
def ExportFixture.Test.fenceTags (program : List Instruction) : List Nat :=
  program.map (fun instruction=>match instruction.opcode with
    | .fence .acqRel .cta=>0 | .fence .sc .cluster=>1
    | .fence .acqRel .gpu=>2 | .fence .sc .sys=>3
    | .aliasFence=>4 | .proxyFence (.async .all)=>5
    | .proxyFence (.async .global)=>6 | .proxyFence (.async .sharedCTA)=>7
    | .proxyFence (.async .sharedCluster)=>8
    | .proxyFence (.tensormapRelease .gpu)=>9
    | .proxyFence (.tensormapAcquire .gpu _)=>10
    | .scalar .exit=>11 | _=>99)
theorem ExportFixture.Test.source_fence_forms_preserved :
  (PTX.Model.Source.decodeFlatEntryBody ExportFixture.Test.sourceFunction0 []).map
    ExportFixture.Test.fenceTags=.ok [0,1,2,3,4,5,6,7,8,9,10,11] := rfl
theorem ExportFixture.Test.source_fence_program_admitted :
  (match PTX.Model.Source.decodeFlatEntryBody ExportFixture.Test.sourceFunction0 [] with
    | .ok program=>(checkFoundationProgram program).toOption.isSome=true
    | .error _=>False) := by rfl
theorem ExportFixture.Test.source_tensormap_acquire_address_preserved :
  (do
    let program←PTX.Model.Source.decodeFlatEntryBody ExportFixture.Test.sourceFunction0 []
    pure (program[10]?.map (fun (instruction : Instruction)=>match instruction.opcode with
      | .proxyFence (.tensormapAcquire scope address)=>some (scope,address)
      | _=>none)))=.ok (some (some (Scope.gpu,(⟨.immediate (.bits 64 0),0⟩ : MemoryOperand)))) := rfl
#print axioms ExportFixture.Test.source_fence_forms_preserved
#print axioms ExportFixture.Test.source_fence_program_admitted
#print axioms ExportFixture.Test.source_tensormap_acquire_address_preserved
"""
        self.check_lean(source,assertions,imports="import Common.Proof\nimport Frontend.Entry")

    def test_wgmma_register_and_shared_forms_to_unified_admission(self):
        # Syntax decoding and capability admission only; this is not a kernel
        # correctness or execution-existence claim.
        source=(ROOT/"Tests/Frontend/fixtures/Wgmma.ptx").read_text(encoding="utf-8")
        assertions="open PTX.Model\ndef ExportFixture.Test.wgmmaTags (program : List Instruction) : List Nat :=\n  program.map (fun instruction=>match instruction.opcode with\n    | .wgmmaFence=>0\n    | .wgmma spec=>match spec.a with | .registers _=>1 | .shared ..=>2\n    | .asyncCommit .wgmma=>3\n    | .asyncWait wait=>if wait.family==.wgmma && wait.completion==.full && wait.pending==0 then 4 else 9\n    | .scalar .exit=>5\n    | _=>9)\ntheorem ExportFixture.Test.source_wgmma_forms_preserved :\n    (PTX.Model.Source.decodeFlatEntryBody ExportFixture.Test.sourceFunction0 []).map\n      ExportFixture.Test.wgmmaTags=.ok [0,1,2,3,4,5] := rfl\ntheorem ExportFixture.Test.source_wgmma_program_admitted :\n    (match PTX.Model.Source.decodeFlatEntryBody ExportFixture.Test.sourceFunction0 [] with\n      | .ok program=>(checkFoundationProgram program).toOption.isSome=true\n      | .error _=>False) := by\n  rfl\n#print axioms ExportFixture.Test.source_wgmma_forms_preserved\n#print axioms ExportFixture.Test.source_wgmma_program_admitted\n"
        self.check_lean(source,assertions,imports="import Common.Proof\nimport Frontend.Entry")

    def test_tma_source_body_to_actual_execution_and_object_protocols(self):
        # Source parsing/export remains an external trust boundary. Lean checks
        # the resulting body against the same program whose real execution and
        # object protocol proofs are imported with their checked dependencies; module/ABI admission is open.
        source=(ROOT/"Tests/Execution/TmaZeroFill.ptx").read_text(encoding="utf-8")
        assertions=(
            "theorem ExportFixture.Test.source_program_is_execution_program : PTX.Model.Source.decodeFlatEntryBody "
            "ExportFixture.Test.sourceFunction0 [] = "
            ".ok PTX.Tests.TmaDataExecution.program := rfl\n"
            "example : PTX.Model.Source.checkedDecodedProgram "
            "(PTX.Model.Source.decodeFlatEntryBody ExportFixture.Test.sourceFunction0 []) "
            "(by rfl) = PTX.Tests.TmaDataExecution.program := rfl\n"
            "#print axioms ExportFixture.Test.source_program_is_execution_program\n"
            "#print axioms PTX.Tests.TmaDataExecution.actual_execution_complete\n"
            "#print axioms PTX.Tests.TmaDataExecution.actual_graph_data_and_descriptor_complete\n")
        self.check_lean(source,assertions,imports="import Tests.Execution.TmaZeroFill\nimport Frontend.Entry")

    def test_tma_polling_consumer_source_to_actual_execution(self):
        # A separate real body decodes to the polling consumer, including the
        # backedge, register numbering and guarded branch. Import the actual
        # component proof with its dependencies; final Consistent is open.
        source=(ROOT/"Tests/Execution/TmaZeroFillConsumer.ptx").read_text(encoding="utf-8")
        assertions=(
            "theorem ExportFixture.Test.source_program_is_consumer_program : PTX.Model.Source.decodeFlatEntryBody "
            "ExportFixture.Test.sourceFunction0 [] = .ok PTX.Tests.TmaConsumer.program := rfl\n"
            "#print axioms ExportFixture.Test.source_program_is_consumer_program\n"
            "#print axioms PTX.Tests.TmaConsumer.actual_complete\n"
            "#print axioms PTX.Tests.TmaConsumer.actual_zero0_to_load\n"
            "#print axioms PTX.Tests.TmaConsumer.ObservedValues.complete_component_observed_output_zero\n"
            "#print axioms PTX.Tests.TmaConsumer.ObservedValues.complete_component_descriptor_frame\n")
        self.check_lean(source,assertions,imports="import Tests.Execution.TmaZeroFill\nimport Frontend.Entry")


    def test_cp_async_source_to_actual_data_and_completion(self):
        # Parsing/export remains a trust boundary; Lean checks the exported
        # body against the actual interpreter program and its group rules.
        source=(ROOT/"Tests/Execution/CpAsyncData.ptx").read_text(encoding="utf-8")
        proof=(ROOT/"Tests/Execution/CpAsyncData.lean").read_text(encoding="utf-8")
        proof="\n".join(line for line in proof.splitlines() if not line.startswith("import "))
        assertions=proof+"\n"+(
            "theorem ExportFixture.Test.source_program_is_cp_async_program : PTX.Model.Source.decodeFlatEntryBody "
            "ExportFixture.Test.sourceFunction0 [] = .ok PTX.Tests.CpAsyncExecution.program := rfl\n"
            "#print axioms ExportFixture.Test.source_program_is_cp_async_program\n"
            "#print axioms PTX.Tests.CpAsyncExecution.full_copy_actual\n"
            "#print axioms PTX.Tests.CpAsyncExecution.actual_completion_from_evaluator\n"
            "#print axioms PTX.Tests.CpAsyncExecution.actual_write_not_completed_at_one\n"
            "#print axioms PTX.Tests.CpAsyncExecution.uncommitted_write_not_completed\n")
        assertions += '\ntheorem ExportFixture.Test.source_pending_program :\n    PTX.Model.Source.decodeFlatEntryBody ExportFixture.Test.sourceFunction1 [] =\n      .ok (PTX.Tests.CpAsyncExecution.programWithPending 1) := rfl\ntheorem ExportFixture.Test.source_uncommitted_program :\n    PTX.Model.Source.decodeFlatEntryBody ExportFixture.Test.sourceFunction2 [] =\n      .ok PTX.Tests.CpAsyncExecution.uncommittedProgram := rfl\ntheorem ExportFixture.Test.source_empty_recent_program :\n    PTX.Model.Source.decodeFlatEntryBody ExportFixture.Test.sourceFunction3 [] =\n      .ok PTX.Tests.CpAsyncExecution.emptyGroupProgram := rfl\ntheorem ExportFixture.Test.source_wait_all_program :\n    PTX.Model.Source.decodeFlatEntryBody ExportFixture.Test.sourceFunction4 [] =\n      .ok PTX.Tests.CpAsyncExecution.waitAllProgram := rfl\n'
        self.check_lean(source,assertions,imports="import Common.Proof\nimport Frontend.Entry")


    def test_cp_async_weak_source_to_same_graph_joint_witness(self):
        # A model-level stale execution, not a hardware/UB certificate or a
        # classical non-SC litmus. The one graph has no mixed-size race.
        source=(ROOT/"Tests/Execution/CpAsyncWeak.ptx").read_text(encoding="utf-8")
        proof=(ROOT/"Tests/Execution/CpAsyncWeak.lean").read_text(encoding="utf-8")
        proof="\n".join(line for line in proof.splitlines() if not line.startswith("import "))
        assertions=proof+"\n"+(
            "theorem ExportFixture.Test.source_program_is_weak_consumer : PTX.Model.Source.decodeFlatEntryBody "
            "ExportFixture.Test.sourceFunction0 [] = .ok PTX.Tests.CpAsyncWeakExecution.program := rfl\n"
            "#print axioms ExportFixture.Test.source_program_is_weak_consumer\n"
            "#print axioms PTX.Tests.CpAsyncWeakExecution.no_copy_to_load_cause\n"
            "#print axioms PTX.Tests.CpAsyncWeakExecution.no_mixed_size_race\n"
            "#print axioms PTX.Tests.CpAsyncWeakExecution.all_candidate_constraints\n"
            "#print axioms PTX.Tests.CpAsyncWeakExecution.complete_joint_uniform_race_stale_output_exists\n")
        self.check_lean(source,assertions,imports="import Common.Proof\nimport Frontend.Entry")


    def test_cp_async_wait_source_to_actual_rejected_stale_run(self):
        source=(ROOT/"Tests/Execution/CpAsyncWait.ptx").read_text(encoding="utf-8")
        proofs=[]
        for name in ["CpAsyncWeak","CpAsyncWait"]:
            proof=(ROOT/f"Tests/Execution/{name}.lean").read_text(encoding="utf-8")
            proofs.append("\n".join(line for line in proof.splitlines() if not line.startswith("import ")))
        assertions="\n".join(proofs)+"\n"+(
            "theorem ExportFixture.Test.source_program_is_wait_consumer : PTX.Model.Source.decodeFlatEntryBody "
            "ExportFixture.Test.sourceFunction0 [] = .ok PTX.Tests.CpAsyncWaitExecution.program := rfl\n"
            "#print axioms ExportFixture.Test.source_program_is_wait_consumer\n"
            "#print axioms PTX.Tests.CpAsyncWaitExecution.run_exit\n"
            "#print axioms PTX.Tests.CpAsyncWaitExecution.copy_to_load\n"
            "#print axioms PTX.Tests.CpAsyncWaitExecution.no_mixed_size_race\n"
            "#print axioms PTX.Tests.CpAsyncWaitExecution.stale_execution_rejected\n")
        self.check_lean(source,assertions,imports="import Common.Proof\nimport Frontend.Entry")


    def test_cp_async_mbarrier_source_to_control_and_publication(self):
        source=(ROOT/"Tests/Execution/CpAsyncMBarrier.ptx").read_text(encoding="utf-8")
        proofs=[]
        for name in ["CpAsyncWeak","CpAsyncMBarrier"]:
            proof=(ROOT/f"Tests/Execution/{name}.lean").read_text(encoding="utf-8")
            proofs.append("\n".join(line for line in proof.splitlines() if not line.startswith("import ")))
        assertions="\n".join(proofs)+"\n"+(
            "theorem ExportFixture.Test.source_acquire_tracking : PTX.Model.Source.decodeFlatEntryBody "
            "ExportFixture.Test.sourceFunction0 [] = .ok (PTX.Tests.CpAsyncMBarrierExecution.program .acquire) := rfl\n"
            "theorem ExportFixture.Test.source_relaxed_tracking : PTX.Model.Source.decodeFlatEntryBody "
            "ExportFixture.Test.sourceFunction1 [] = .ok (PTX.Tests.CpAsyncMBarrierExecution.program .relaxed) := rfl\n"
            "#print axioms ExportFixture.Test.source_acquire_tracking\n"
            "#print axioms ExportFixture.Test.source_relaxed_tracking\n"
            "#print axioms PTX.Tests.CpAsyncMBarrierExecution.generated_control_protocol\n"
            "#print axioms PTX.Tests.CpAsyncMBarrierExecution.generated_copy_mbarrier_protocol\n"
            "#print axioms PTX.Tests.CpAsyncMBarrierExecution.actual_control_and_publication\n"
            "#print axioms PTX.Tests.CpAsyncMBarrierExecution.actual_relaxed_wait_does_not_acquire\n")
        self.check_lean(source,assertions,imports="import Common.Proof\nimport Frontend.Entry")


    def test_bulk_group_source_to_actual_read_completion_boundary(self):
        source=(ROOT/"Tests/Execution/BulkGroup.ptx").read_text(encoding="utf-8")
        proofs=[]
        for name in ["CpAsyncData","BulkGroup"]:
            proof=(ROOT/f"Tests/Execution/{name}.lean").read_text(encoding="utf-8")
            proofs.append("\n".join(line for line in proof.splitlines() if not line.startswith("import ")))
        assertions="\n".join(proofs)+"\n"+(
            "theorem ExportFixture.Test.source_bulk_read_wait : PTX.Model.Source.decodeFlatEntryBody "
            "ExportFixture.Test.sourceFunction0 [] = .ok (PTX.Tests.BulkGroupExecution.program .read) := rfl\n"
            "theorem ExportFixture.Test.source_bulk_full_wait : PTX.Model.Source.decodeFlatEntryBody "
            "ExportFixture.Test.sourceFunction1 [] = .ok (PTX.Tests.BulkGroupExecution.program .full) := rfl\n"
            "#print axioms ExportFixture.Test.source_bulk_read_wait\n"
            "#print axioms ExportFixture.Test.source_bulk_full_wait\n"
            "#print axioms PTX.Tests.BulkGroupExecution.actual_copy\n"
            "#print axioms PTX.Tests.BulkGroupExecution.source_completed_at_read_wait\n"
            "#print axioms PTX.Tests.BulkGroupExecution.destination_not_completed_at_read_wait\n"
            "#print axioms PTX.Tests.BulkGroupExecution.actual_completion_boundary\n")
        self.check_lean(source,assertions,imports="import Common.Proof\nimport Frontend.Entry")


    def test_cp_async_synchronized_source_to_same_graph_joint_witness(self):
        source=(ROOT/"Tests/Execution/CpAsyncSynchronized.ptx").read_text(encoding="utf-8")
        proofs=[]
        for name in ["CpAsyncWeak","CpAsyncSynchronized","CpAsyncSynchronizedCorrectness"]:
            proof=(ROOT/f"Tests/Execution/{name}.lean").read_text(encoding="utf-8")
            proofs.append("\n".join(line for line in proof.splitlines() if not line.startswith("import ")))
        assertions="\n".join(proofs)+"\n"+(
            "theorem ExportFixture.Test.source_synchronized_copy : PTX.Model.Source.decodeFlatEntryBody "
            "ExportFixture.Test.sourceFunction0 [] = .ok PTX.Tests.CpAsyncSynchronizedExecution.program := rfl\n"
            "theorem ExportFixture.Test.synchronized_copy_unified_admitted : "
            "PTX.Model.checkFoundationProgram PTX.Tests.CpAsyncSynchronizedExecution.program=.ok () := rfl\n"
            "#print axioms ExportFixture.Test.synchronized_copy_unified_admitted\n"
            "#print axioms ExportFixture.Test.source_synchronized_copy\n"
            "#print axioms PTX.Tests.CpAsyncSynchronizedExecution.all_candidate_constraints\n"
            "#print axioms PTX.Tests.CpAsyncSynchronizedExecution.wait_requires_copy\n"
            "#print axioms PTX.Tests.CpAsyncSynchronizedExecution.completed_copy_to_load\n"
            "#print axioms PTX.Tests.CpAsyncSynchronizedExecution.complete_joint_synchronized_output_exists\n"
            "#print axioms PTX.Tests.CpAsyncSynchronizedExecution.UnknownOracle.component_correct_and_nonvacuous\n")
        self.check_lean(source,assertions,imports="import Common.Proof\nimport Common.Proof.Execution.Collectives.CpAsyncOrdinaryDataRules\nimport Common.Proof.Execution.Memory.LoadSourceRules\nimport Frontend.Entry")


    def test_bulk_read_reuse_source_to_actual_buffer_order(self):
        source=(ROOT/"Tests/Execution/BulkReadReuse.ptx").read_text(encoding="utf-8")
        proofs=[]
        for name in ["CpAsyncData","BulkGroup","BulkReadReuse"]:
            proof=(ROOT/f"Tests/Execution/{name}.lean").read_text(encoding="utf-8")
            proofs.append("\n".join(line for line in proof.splitlines() if not line.startswith("import ")))
        assertions="\n".join(proofs)+"\n"+(
            "theorem ExportFixture.Test.source_bulk_read_reuse : PTX.Model.Source.decodeFlatEntryBody "
            "ExportFixture.Test.sourceFunction0 [] = .ok PTX.Tests.BulkReadReuse.program := rfl\n"
            "#print axioms ExportFixture.Test.source_bulk_read_reuse\n"
            "#print axioms PTX.Tests.BulkReadReuse.run_exit\n"
            "#print axioms PTX.Tests.BulkReadReuse.destination_not_completed\n"
            "#print axioms PTX.Tests.BulkReadReuse.actual_read_wait_buffer_reuse\n")
        self.check_lean(source,assertions,imports="import Common.Proof\nimport Frontend.Entry")

    def test_full_cta_sync_source_to_unified_admission(self):
        source=(ROOT/"Tests/Frontend/fixtures/FullCTABarrier.ptx").read_text(encoding="utf-8")
        assertions="open PTX.Model\ndef ExportFixture.Test.fullCTAProgram : List Instruction :=\n  [⟨none,.barrier ⟨.sync,.immediate (.bits 32 0),none,true⟩⟩,\n   ⟨none,.barrier ⟨.sync,.immediate (.bits 32 0),none,true⟩⟩,\n   ⟨none,.scalar .exit⟩]\ntheorem ExportFixture.Test.source_full_cta_sync :\n    Source.decodeFlatEntryBody ExportFixture.Test.sourceFunction0 []=.ok ExportFixture.Test.fullCTAProgram := rfl\ntheorem ExportFixture.Test.full_cta_source_admitted :\n    checkFoundationProgram ExportFixture.Test.fullCTAProgram=.ok () := rfl\n#print axioms ExportFixture.Test.source_full_cta_sync\n#print axioms ExportFixture.Test.full_cta_source_admitted\n"
        self.check_lean(source,assertions,imports="import Common.Proof\nimport Frontend.Entry")


    def test_real_arithmetic_source_to_unified_admission(self):
        source=(ROOT/"Tests/Frontend/fixtures/RealArithmetic.ptx").read_text(encoding="utf-8")
        assertions='open PTX.Model\ndef ExportFixture.Test.realArithmeticProgram : List Instruction :=\n  [⟨none,.scalar (.realBinary .sub .f32 ⟨none,.precise,false,false⟩ 0 (.register 1) (.register 2))⟩,\n   ⟨none,.scalar (.realBinary .mul .f32 ⟨some .rn,.precise,false,false⟩ 0 (.register 1) (.register 2))⟩,\n   ⟨none,.scalar (.realBinary .max .f32 ⟨none,.precise,false,false⟩ 0 (.register 1) (.register 2))⟩,\n   ⟨none,.scalar (.realUnary .exp2 .f32 ⟨none,.approx,false,false⟩ 0 (.register 1))⟩,\n   ⟨none,.scalar (.realBinary .div .f32 ⟨some .rn,.precise,false,false⟩ 0 (.register 1) (.register 2))⟩,\n   ⟨none,.scalar .exit⟩]\ntheorem ExportFixture.Test.real_arithmetic_source_decoded :\n    Source.decodeFlatEntryBody ExportFixture.Test.sourceFunction0 []=.ok ExportFixture.Test.realArithmeticProgram := rfl\ntheorem ExportFixture.Test.real_arithmetic_source_admitted :\n    checkFoundationProgram ExportFixture.Test.realArithmeticProgram=.ok () := rfl\n#print axioms ExportFixture.Test.real_arithmetic_source_decoded\n#print axioms ExportFixture.Test.real_arithmetic_source_admitted\n'
        self.check_lean(source,assertions,imports="import Common.Proof\nimport Frontend.Entry")

    def test_tensormap_replace_source_to_unified_module(self):
        source = ".version 8.3\n.target sm_90a\n.address_size 64\n" + """
.visible .entry replace_descriptor() {
  .reg .b64 %rd<3>;
  tensormap.replace.tile.global_address.global.b1024.b64 [%rd0], %rd1;
  ret;
}
"""
        assertions = """
open PTX.Model
noncomputable def ExportFixture.Test.replacementSpaces : Source.M (List AddressSpace) := do
  let entry ← Source.decodeSingleEntryModule ExportFixture.Test.module []
  pure (entry.program.filterMap fun instruction => match instruction.opcode with
    | .tensorMapReplace spec => some spec.space
    | _ => none)
theorem ExportFixture.Test.actual_replace_source_admitted :
    ExportFixture.Test.replacementSpaces = .ok [.global] := rfl
#print axioms ExportFixture.Test.actual_replace_source_admitted
"""
        self.check_lean(source, assertions, imports="import Frontend.Module")

    def test_invalid_namespace_rejected(self):
        with self.assertRaises(ValueError):
            export('.visible .entry k() { ret; }',"Unsafe; example : False := by contradiction")

    def test_external_declaration_rejected(self):
        with self.assertRaises(ValueError):
            export('.extern .func external();',"ExportFixture.Test")

    def test_cli_check_detects_stale_source(self):
        with tempfile.TemporaryDirectory(prefix="source-export-cli-",dir=ROOT/".isolation") as directory:
            source=Path(directory)/"source.ptx";output=Path(directory)/"Source.lean"
            source.write_bytes(b'.visible .entry k() { ret; }\r\n')
            command=[sys.executable,"-I",str(ROOT/"Frontend/export_source.py"),str(source),
                "-o",str(output),"--namespace","ExportFixture.Test"]
            first=subprocess.run(command,cwd=ROOT,capture_output=True,text=True,timeout=1800)
            self.assertEqual(first.returncode,0,first.stdout+first.stderr)
            check=subprocess.run(command+["--check"],cwd=ROOT,capture_output=True,text=True,timeout=1800)
            self.assertEqual(check.returncode,0,check.stdout+check.stderr)
            source.write_bytes(b'.visible .entry k() { exit; }\r\n')
            stale=subprocess.run(command+["--check"],cwd=ROOT,capture_output=True,text=True,timeout=1800)
            self.assertNotEqual(stale.returncode,0)
            self.assertIn("stale/missing source AST",stale.stderr+stale.stdout)

if __name__ == "__main__":
    unittest.main()
