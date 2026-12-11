import Tests.Execution.TensorMapHistory.ResourceAdmissionProof
import Tests.Execution.TensorMapHistory.ComponentProof
namespace PTX.Model.Tests.TensorMapHistory
set_option maxRecDepth 65536
set_option maxHeartbeats 4000000
attribute [local irreducible] history

/-- This layout has ordinary mutable global descriptors, not a generic ABI
alias of an immutable kernel parameter. No expected Oracle value is assumed. -/
theorem consumer_no_entry_tensor_map_operation (profile : MachineProfile) (initial : InitialMemory)
    (operation : MemoryOperation SymbolicByte) :
    ¬(consumerKernel profile initial).EntryTensorMapOperation operation := by
  intro entry
  obtain ⟨t,raw,map,fixed⟩:=entry.fixed_input
  have chosen:=fixed (fun _=>.scalar (.bits 32 0)) 0
  change MachineState.readTensorMapInput (memory 1) ((geometry 1).threadId t)
    (fun _=>.scalar (.bits 32 0)) 0 .generic raw=.ok (map,0) at chosen
  rw [ordinary_map_input] at chosen
  simp [MachineState.readTensorMap2D,Except.map] at chosen

theorem actual_consumer_nonentry (profile : MachineProfile) (initial : InitialMemory)
    (first second : BitVec 64) :
    ¬(consumerCandidate profile initial first second).ImmutableEntryTensorMaps := by
  intro entry
  have present : descriptorEvent∈(consumerCandidate profile initial first second).events:=by
    rw [consumer_candidate_events]
    apply List.mem_iff_getElem?.mpr
    exact ⟨8,rfl⟩
  have classified:=entry descriptorEvent present
    ⟨.gpuThread (thread 1),.load,⟨.weak,none,.tensormap⟩,some (descriptorAccess newMap),none⟩ rfl
  exact consumer_no_entry_tensor_map_operation profile initial _ (classified.1 rfl)

/-- The actual ordinary-storage consumer remains outside the stronger
immutable-entry property; it uses the general checked source capability. -/
theorem actual_consumer_nonentry_protocol (profile : MachineProfile) (first second : BitVec 64) :
    ¬(consumerStage profile).entryTensorMapProtocol := by
  intro entry
  let incoming:=(producerObserved profile first second).observe
  let initial:=(consumerStage profile).input incoming
  exact actual_consumer_nonentry profile initial first second
    (entry incoming (consumerCandidate profile initial first second)
      (consumer_complete profile initial first second))

#print axioms actual_consumer_nonentry
#print axioms actual_consumer_nonentry_protocol
end PTX.Model.Tests.TensorMapHistory
