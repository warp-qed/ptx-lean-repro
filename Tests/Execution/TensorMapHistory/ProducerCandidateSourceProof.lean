import Tests.Execution.TensorMapHistory.ProducerUnknownMapSourceProof
import Tests.Execution.TensorMapHistory.CandidateProof
namespace PTX.Model.Tests.TensorMapHistory
set_option maxRecDepth 65536
set_option maxHeartbeats 4000000

/-- Arbitrary complete candidates,not just the selected nonvacuity Oracle,
have one exact producer event list for an as-yet-unknown old descriptor.
No memory-law applicability or descriptor value is assumed here. -/
theorem completed_producer_candidate_source (profile : MachineProfile) (initial : InitialMemory)
    (candidate : ExecutionCandidate (producerKernel profile initial))
    (complete : candidate.Complete) :
    ∃ old,MachineState.readTensorMap2D (candidate.oracle (coord 0)) 0=.ok old ∧
      (∀ t,candidate.finalState t=(producerCandidate profile initial old).finalState t) ∧
      candidate.events=(producerCandidate profile initial old).events := by
  have exited:=(complete (coord 0))
  obtain ⟨old,chosen,enough,normal⟩:=completed_producer_unknown_map profile
    (candidate.oracle (coord 0)) (candidate.steps (coord 0)) exited
  have states : ∀ t,candidate.finalState t=(producerCandidate profile initial old).finalState t := by
    intro t
    have unique : t=coord 0:=coord_unique 0 t
    subst t
    exact normal
  have threads : candidate.threadEvents=(producerCandidate profile initial old).threadEvents := by
    funext t
    exact congrArg MachineState.events (states t)
  refine ⟨old,chosen,states,?_⟩
  exact congrArg (fun f=>(producerKernel profile initial).geometry.threadCoords.flatMap f) threads

#print axioms completed_producer_candidate_source
end PTX.Model.Tests.TensorMapHistory
