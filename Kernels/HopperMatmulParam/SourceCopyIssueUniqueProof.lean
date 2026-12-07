import Kernels.HopperMatmulParam.SourceCopyOwnedHistoryProof
namespace HopperMatmulParam
open PTX.Model
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768

theorem role_transfer_bytes_injective : Function.Injective roleTransferBytes := by
  intro first last equal
  fin_cases first <;> fin_cases last <;> simp_all [roleTransferBytes]

/-- Two source tags for the SAME actual issue are identical. Stage and phase
are recovered from its own real completion; a repeated physical stage alone
never identifies a tile generation. -/
theorem source_copy_sites_same_issue
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (e : ObservedExecution (kernel p profile initial)) (w : ConsistencyWitness)
    (constraints : CandidateConstraints e w)
    (admitted : KernelAdmitted (kernel p profile initial)) (complete : e.execution.Complete)
    (snapshot : RawExecutionSnapshot p initial profile (coord p 0)
      (e.execution.oracle (coord p 0)) (e.execution.steps (coord p 0)))
    (inventory : SourceCopyInventory p profile initial e w)
    (first last : SourceCopySite)
    (firstMember : first∈generationCopySiteLog p (coord p 0) p.slices inventory.log)
    (lastMember : last∈generationCopySiteLog p (coord p 0) p.slices inventory.log)
    (issue : Nat)
    (firstHere : (w.graph e).event? issue=some (first.event p (coord p 0)))
    (lastHere : (w.graph e).event? issue=some (last.event p (coord p 0))) : first=last := by
  have events:=Option.some.inj (firstHere.symm.trans lastHere)
  have points:=EventOrigin.program.inj (congrArg Event.origin events)
  have clocks:=congrArg ProgramPoint.instruction points
  change first.2.2=last.2.2 at clocks
  have records:=EventKind.asyncIssue.inj (congrArg Event.kind events)
  have completions:=congrArg AsyncIssueRecord.completion records
  injection completions with addresses bytes
  have objects:=congrArg (memory p initial).layout addresses
  rw [barrier_object_layout,barrier_object_layout] at objects
  have stages:=stage_object_injective (Option.some.inj objects)
  have roles:=role_transfer_bytes_injective bytes
  obtain ⟨completion,index,state,own,position,active,firstPhase⟩:=
    source_copy_own_history p profile initial a b pre e w constraints admitted complete
      snapshot inventory first firstMember issue firstHere
  rw [stages] at position active
  have lastPhase:=source_copy_completion_phase p profile initial a b pre e w constraints admitted
    complete snapshot inventory last lastMember issue completion index state lastHere own position active
  have parity:=congrArg Fin.val stages
  change first.1%2=last.1%2 at parity
  have tile : first.1=last.1 := by omega
  exact Prod.ext tile (Prod.ext roles clocks)

#print axioms source_copy_sites_same_issue
end HopperMatmulParam
