import Frontend.Launch
import Tests.Execution.MessagePassing.CandidateMemoryProof

namespace PTX.Model.Tests.MessagePassing
set_option maxRecDepth 32768
set_option maxHeartbeats 5000000

theorem admission : KernelAdmitted kernel := by
  constructor
  · change geometry.structuralValidity
    unfold LaunchGeometry.structuralValidity
    decide
  · change checkFoundationProgram program=.ok ()
    decide
  · intro thread space address a b left right
    simp [memory,AddressModel.matchingWindows] at left

theorem positive_evidence : ForwardSingleWriterCandidate.Evidence observed :=
  {complete := execution_complete
   plain := positive_plain
   ownership := positive_ownership
   points := positive_points
   poForward := positive_po_forward
   completionForward := positive_completion_forward
   memory := positive_memory}

theorem positive_consistent : Consistent observed :=
  ForwardSingleWriterCandidate.consistent observed positive_evidence admission

theorem positive_registers :
    (observed.execution.finalState (coord 1)).registers 1=some (.bits 32 1) ∧
    (observed.execution.finalState (coord 1)).registers 2=some (.bits 32 42) := by
  change (MachineState.run program geometry (coord 1) profile memory positiveOracle 6).registers 1=_ ∧
    (MachineState.run program geometry (coord 1) profile memory positiveOracle 6).registers 2=_
  rw [reader_six positiveOracle 1 42 rfl rfl]
  exact ⟨rfl,rfl⟩

/-- Joint nonvacuity, including the publication antecedent, on ONE actual
candidate satisfying all22 existing constraints. -/
theorem joint_nonvacuity : ∃ e : ObservedExecution kernel,
    Consistent e ∧ e.execution.Complete ∧
    (e.execution.finalState (coord 1)).registers 1=some (.bits 32 1) ∧
    (e.execution.finalState (coord 1)).registers 2=some (.bits 32 42) :=
  ⟨observed,positive_consistent,execution_complete,positive_registers⟩

def sourceHeader : Source.PTXModuleHeader :=
  (Source.decodeModuleHeader PTX.Tests.MessagePassingSource.module.directives).toOption.get (by decide)

def sourceGlobals : List Source.StorageDecl :=
  (Source.decodeModuleGlobals PTX.Tests.MessagePassingSource.module.globals).toOption.get (by decide)

def sourceABI : Source.SourceEntryABI :=
  (Source.decodeSourceEntryABI sourceHeader sourceGlobals
    PTX.Tests.MessagePassingSource.sourceFunction0 []).toOption.get (by decide)

noncomputable def checkedSource : Source.CheckedSourceEntry :=
  ⟨PTX.Tests.MessagePassingSource.sourceFunction0.name,sourceHeader,sourceABI,program,by rfl⟩

theorem module_decoded :
    Source.decodeSingleEntryModule PTX.Tests.MessagePassingSource.module [] {}=.ok checkedSource := by
  apply Source.decodeSingleEntryModule_of_checks
    (entry:=PTX.Tests.MessagePassingSource.sourceFunction0) (globals:=sourceGlobals)
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · change Source.decodeFlatEntryBody PTX.Tests.MessagePassingSource.sourceFunction0 []=.ok program
    exact source_decodes
  · rfl
  · rfl

theorem source_launch_decoded :
    Source.decodeSourceLaunch PTX.Tests.MessagePassingSource.module [] {}
      geometry { signedDivisionRounding:=.towardZero } memory (fun _=>.bits 0)=.ok kernel := by
  apply Source.decodeSourceLaunch_of_checks (source:=checkedSource)
  · exact module_decoded
  · simp [geometry,LaunchGeometry.structuralValidity]
  · constructor
    · intro required found;cases found;rfl
    · intro maximum found;cases found
  · rfl
  · rfl
  · rfl
  · rfl

/-- Full actual PTX source launch, universal forbidden-outcome exclusion
and a legal complete publication candidate are checked together. -/
theorem source_message_passing :
    Source.decodeSourceLaunch PTX.Tests.MessagePassingSource.module [] {}
      geometry profile memory (fun _ => .bits 0)=.ok kernel ∧
    (∀ e : ObservedExecution kernel,Consistent e → e.execution.Complete →
      (e.execution.finalState (coord 1)).registers 1=some (.bits 32 1) →
      (e.execution.finalState (coord 1)).registers 2=some (.bits 32 42)) ∧
    (∃ e : ObservedExecution kernel,Consistent e ∧ e.execution.Complete ∧
      (e.execution.finalState (coord 1)).registers 1=some (.bits 32 1) ∧
      (e.execution.finalState (coord 1)).registers 2=some (.bits 32 42)) :=
  ⟨source_launch_decoded,universal_message_passing,joint_nonvacuity⟩

#print axioms positive_consistent
#print axioms joint_nonvacuity
#print axioms source_launch_decoded
#print axioms source_message_passing
end PTX.Model.Tests.MessagePassing
