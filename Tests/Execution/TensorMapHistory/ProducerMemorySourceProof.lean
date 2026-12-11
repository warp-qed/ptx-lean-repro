import Tests.Execution.TensorMapHistory.ProducerCandidateSourceProof
namespace PTX.Model.Tests.TensorMapHistory
open MachineState
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

/-- Actual event normal form for every possible old object,not only oldMap. -/
theorem producer_unknown_candidate_events (profile : MachineProfile)
    (initial : InitialMemory) (old : TensorMap2D) :
    (producerCandidate profile initial old).events=
      (producerReleased old).events++[⟨.program ⟨thread 0,5,0,0⟩,.threadExit⟩] := by
  change (geometry 0).threadCoords.flatMap (fun t : ThreadCoord (geometry 0)=>
    (MachineState.run producerProgram (geometry 0) t profile (memory 0) (producerOracle old) 5).events)=_
  rw [show (geometry 0).threadCoords=[coord 0] from rfl]
  simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil]
  rw [MachineState.run,producer_run_released]
  rfl

/-- ANY completed producer writes exactly its updated unknown object at
one fixed descriptor footprint. No initial-read value has been assumed. -/
theorem completed_producer_write_source (profile : MachineProfile) (initial : InitialMemory)
    (candidate : ExecutionCandidate (producerKernel profile initial)) (complete : candidate.Complete)
    (event : Event SymbolicByte) (operation : MemoryOperation SymbolicByte)
    (access : MemoryAccess SymbolicByte) (member : event∈candidate.events)
    (memoryEvent : event.memory?=some operation) (writing : operation.write=some access) :
    ∃ old,MachineState.readTensorMap2D (candidate.oracle (coord 0)) 0=.ok old ∧
      event=⟨.program ⟨thread 0,3,1,1⟩,.memory ((replacement old).writeOperation (thread 0))⟩ ∧
      access=descriptorAccess {old with base:=1024} := by
  obtain ⟨old,chosen,_,events⟩:=completed_producer_candidate_source profile initial candidate complete
  rw [events,producer_unknown_candidate_events] at member
  simp [producerReleased,producerUpdated,producerParameters,producerFirst,producerStart,
    parameterResult,MachineState.initial,MachineState.advance,MachineState.write,MachineState.emitMemory,
    TensorMapReplaceData.events] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [Event.memory?,TensorMapReplaceData.readOperation,TensorMapReplaceData.writeOperation] at memoryEvent
  · cases memoryEvent
    cases writing
  · cases memoryEvent
    cases writing
  · cases memoryEvent
    cases writing
  · cases memoryEvent
    exact ⟨old,chosen,rfl,Option.some.inj writing.symm⟩

#print axioms producer_unknown_candidate_events
#print axioms completed_producer_write_source
end PTX.Model.Tests.TensorMapHistory
