import Common.PTX.Syntax.Admission
import Common.PTX.MemoryModel.ComponentConsistency

namespace PTX.Model

/-- Unified consistency over the SAME execution/graph/witness, with every
existing component constraint retained. Currently admission is foundational;
this name does not certify full paper coverage or PTX/hardware correspondence. -/
def Consistent (e : ExecutionContext) : Prop :=
  e.Admitted ∧ ComponentConsistent e

theorem Consistent.context_components {e : ExecutionContext} (h : Consistent e) :
    ComponentConsistent e := h.2

theorem Consistent.context_witness {e : ExecutionContext} (h : Consistent e) :
    ∃ w : ConsistencyWitness,CandidateConstraints e w := h.2

theorem ComponentConsistent.context_to_consistent {e : ExecutionContext}
    (h : ComponentConsistent e) (admitted : e.Admitted) : Consistent e := ⟨admitted,h⟩

theorem consistent_iff_admitted_and_components {kernel : KernelLaunch}
    (e : ObservedExecution kernel) :
    Consistent e ↔ KernelAdmitted kernel ∧ ComponentConsistent e := Iff.rfl

theorem Consistent.components {kernel : KernelLaunch} {e : ObservedExecution kernel}
    (h : Consistent e) : ComponentConsistent e := h.2

theorem ComponentConsistent.to_consistent {kernel : KernelLaunch} {e : ObservedExecution kernel}
    (h : ComponentConsistent e) (admitted : KernelAdmitted kernel) : Consistent e :=
  ⟨admitted,h⟩

theorem Consistent.witness {kernel : KernelLaunch} {e : ObservedExecution kernel}
    (h : Consistent e) : ∃ w : ConsistencyWitness,CandidateConstraints e w := h.2

theorem Consistent.no_unsupported_instruction {kernel : KernelLaunch} {e : ObservedExecution kernel}
    (h : Consistent e) (instruction : Instruction) (hin : instruction ∈ kernel.program) :
    foundationOpcodeReason kernel.program.length instruction.opcode=none :=
  (checkFoundationProgram_ok_iff kernel.program).mp h.1.instructions instruction hin

theorem unsupported_instruction_rejects_consistency {kernel : KernelLaunch}
    (e : ObservedExecution kernel) (instruction : Instruction) (reason : String)
    (hin : instruction ∈ kernel.program)
    (unsupported : foundationOpcodeReason kernel.program.length instruction.opcode=some reason) :
    ¬ Consistent e := by
  intro h
  have hn := h.no_unsupported_instruction instruction hin
  rw [unsupported] at hn
  cases hn

#print axioms checkFoundationProgram_ok_iff
#print axioms Consistent.no_unsupported_instruction
#print axioms unsupported_instruction_rejects_consistency

end PTX.Model
