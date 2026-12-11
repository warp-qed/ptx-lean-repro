import Tests.Execution.TensorMapHistory.ConsumerPollingSourceProof
import Tests.Execution.TensorMapHistory.CandidateProof
namespace PTX.Model.Tests.TensorMapHistory
open MachineState
set_option maxRecDepth 65536
set_option maxHeartbeats 6000000

/-- Connect actual TMA data provenance and arbitrary finite polling on the
SAME complete candidate. The query count comes from the unknown map's real
data builder;no preferred descriptor,first-success Oracle or delay is given. -/
theorem completed_consumer_candidate_polling (profile : MachineProfile) (initial : InitialMemory)
    (candidate : ExecutionCandidate (consumerKernel profile initial))
    (complete : candidate.Complete) :
    ∃ issuedState map effects query rounds,
      MachineState.run consumerProgram (geometry 1) (coord 1) profile (memory 1)
        (candidate.oracle (coord 1)) 6=issuedState ∧
      MachineState.readTensorMap2D (candidate.oracle (coord 1)) 0=.ok map ∧ map.valid ∧
      consumerArrived.tma2DElements (geometry 1) (coord 1) (memory 1)
        (candidate.oracle (coord 1)) tmaSpec map 0 0 0 1=.ok (query,effects) ∧
      issuedState.events=consumerArrived.events++tma2DEvents (thread 1) 6 barrierAddress map
        (consumerDescriptorEvent map) effects ∧ issuedState.pc=6 ∧ issuedState.status=.running ∧
      issuedState.instruction=7 ∧ issuedState.query=query ∧
      (∀ n<rounds,MachineState.readOracle (candidate.oracle (coord 1)) (query+n)=.ok (.predicate false)) ∧
      MachineState.readOracle (candidate.oracle (coord 1)) (query+rounds)=.ok (.predicate true) ∧
      MachineState.run consumerProgram (geometry 1) (coord 1) profile (memory 1)
        (candidate.oracle (coord 1)) (8+2*rounds)=
          (consumerWaitResult (consumerFalseStates issuedState rounds) true).advance ∧
      8+2*rounds<candidate.steps (coord 1) := by
  let oracle:=candidate.oracle (coord 1)
  let steps:=candidate.steps (coord 1)
  have exited : (MachineState.run consumerProgram (geometry 1) (coord 1) profile
      (memory 1) oracle steps).status=.exited:=complete (coord 1)
  have atFive:=consumer_run_before_tma profile oracle
  have running : (MachineState.run consumerProgram (geometry 1) (coord 1) profile
      (memory 1) oracle 5).status=.running := by rw [atFive];rfl
  have bound:=MachineState.running_index_before_exit consumerProgram (geometry 1)
    (coord 1) profile (memory 1) oracle steps 5 exited running
  have fetched : consumerProgram[(MachineState.run consumerProgram (geometry 1)
      (coord 1) profile (memory 1) oracle 5).pc]?=some ⟨none,.tma2D tmaSpec⟩ := by
    rw [atFive];rfl
  obtain ⟨issuedState,evaluated,atSix⟩:=MachineState.run_unconditional_opcode_success_of_exit
    consumerProgram (geometry 1) (coord 1) profile (memory 1) oracle steps 5
      (.tma2D tmaSpec) exited bound running fetched
  rw [atFive] at evaluated
  change consumerArrived.evalTma2D (geometry 1) (coord 1) (memory 1) oracle tmaSpec=.ok issuedState at evaluated
  obtain ⟨map,effects,query,chosen,valid,transport,data,events,queries,pc,instruction,registers,status⟩:=
    consumer_unknown_map_data_source oracle issuedState evaluated
  obtain ⟨rounds,earlier,selected,before,waited,left,enough⟩:=
    completed_consumer_polling_prefix profile oracle steps 6 issuedState exited atSix pc status
  have time : 6+2*rounds+2=8+2*rounds:=by omega
  rw [time] at left enough
  refine ⟨issuedState,map,effects,query,rounds,atSix,chosen,valid,data,events,pc,status,instruction,queries,?_,?_,left,enough⟩
  · intro n bound
    rw [←queries]
    exact earlier n bound
  · rw [←queries]
    exact selected

#print axioms completed_consumer_candidate_polling
end PTX.Model.Tests.TensorMapHistory
