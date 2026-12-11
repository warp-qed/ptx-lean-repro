import Tests.Execution.TensorMapHistory.ConsumerTailSourceProof
import Common.Proof.Execution.Collectives.TmaBarrierEventRules
namespace PTX.Model.Tests.TensorMapHistory
open MachineState
set_option maxRecDepth 65536
set_option maxHeartbeats 6000000

def consumerSourceReadEvent (instruction : Nat) (access : MemoryAccess SymbolicByte) : Event SymbolicByte :=
  ⟨.program ⟨thread 1,instruction,0,0⟩,
    .memory ⟨.gpuThread (thread 1),.load,⟨.weak,none,.generic⟩,some access,none⟩⟩

/-- Exact event list of the literal consumer after an arbitrary finite
number of failed polls. The data builder and shared-read payloads remain
unknown and are supplied only by successful actual source evaluation. -/
def consumerSourceEvents (map : TensorMap2D) (effects : List (Event SymbolicByte))
    (rounds : Nat) (access0 access1 : MemoryAccess SymbolicByte) : List (Event SymbolicByte) :=
  consumerArrived.events++tma2DEvents (thread 1) 6 barrierAddress map (consumerDescriptorEvent map) effects++
  (List.range rounds).map (fun n=>controlEvent (7+2*n) .acquire (.wait ⟨.primary,.parity 0,false,none⟩))++
  [controlEvent (7+2*rounds) .acquire (.wait ⟨.primary,.parity 0,true,none⟩),
   consumerSourceReadEvent (9+2*rounds) access0,consumerSourceReadEvent (10+2*rounds) access1,
   controlEvent (11+2*rounds) .relaxed .invalidate,
   ⟨.program ⟨thread 1,12+2*rounds,0,0⟩,.threadExit⟩]

theorem consumer_candidate_one_thread (profile : MachineProfile) (initial : InitialMemory)
    (candidate : ExecutionCandidate (consumerKernel profile initial)) :
    candidate.events=(candidate.finalState (coord 1)).events := by
  unfold ExecutionCandidate.events ExecutionCandidate.threadEvents
  change (candidate.finalState (coord 1)).events++[]=(candidate.finalState (coord 1)).events
  exact List.append_nil _

/-- The ENTIRE source events of ANY complete actual consumer candidate.
No selected nonvacuity Oracle,no fixed map/data/delay,and no added memory
constraint is used. In particular,all TMA effects are real memory events;
all object-control records are visible in the displayed source list. -/
theorem completed_consumer_candidate_source (profile : MachineProfile) (initial : InitialMemory)
    (candidate : ExecutionCandidate (consumerKernel profile initial)) (complete : candidate.Complete) :
    ∃ map effects query rounds access0 access1,
      MachineState.readTensorMap2D (candidate.oracle (coord 1)) 0=.ok map ∧ map.valid ∧
      consumerArrived.tma2DElements (geometry 1) (coord 1) (memory 1)
        (candidate.oracle (coord 1)) tmaSpec map 0 0 0 1=.ok (query,effects) ∧
      (∀ event∈effects,∃ memory,event.kind=.memory memory) ∧
      (∀ n<rounds,MachineState.readOracle (candidate.oracle (coord 1)) (query+n)=.ok (.predicate false)) ∧
      MachineState.readOracle (candidate.oracle (coord 1)) (query+rounds)=.ok (.predicate true) ∧
      candidate.events=consumerSourceEvents map effects rounds access0 access1 ∧
      12+2*rounds≤candidate.steps (coord 1) := by
  obtain ⟨issuedState,map,effects,query,rounds,atSix,chosen,valid,data,events,pc,status,instruction,queries,
    earlier,selected,left,enough⟩:=completed_consumer_candidate_polling profile initial candidate complete
  let leave:=(consumerWaitResult (consumerFalseStates issuedState rounds) true).advance
  have frame:=consumer_false_states_frame issuedState pc status rounds
  have leavePC : leave.pc=8 := by
    change (consumerFalseStates issuedState rounds).pc+1+1=8
    rw [frame.1]
  have leaveStatus : leave.status=.running:=frame.2.1
  have leaveClock : leave.instruction=9+2*rounds := by
    change (consumerFalseStates issuedState rounds).instruction+1+1=9+2*rounds
    rw [frame.2.2.2,instruction]
    omega
  have afterEvents : leave.events=issuedState.events++
      (List.range rounds).map (fun n=>controlEvent (7+2*n) .acquire (.wait ⟨.primary,.parity 0,false,none⟩))++
      [controlEvent (7+2*rounds) .acquire (.wait ⟨.primary,.parity 0,true,none⟩)] := by
    change (consumerFalseStates issuedState rounds).events++
      [controlEvent (consumerFalseStates issuedState rounds).instruction .acquire (.wait ⟨.primary,.parity 0,true,none⟩)]=_
    rw [consumer_false_states_events issuedState pc status rounds,frame.2.2.2,instruction]
  have exited : (MachineState.run consumerProgram (geometry 1) (coord 1) profile (memory 1)
      (candidate.oracle (coord 1)) (candidate.steps (coord 1))).status=.exited:=complete (coord 1)
  obtain ⟨first,second,access0,access1,atFirst,atSecond,clock0,clock1,finalState,finalEvents,tailEnough⟩:=
    completed_consumer_tail_source profile (candidate.oracle (coord 1)) (candidate.steps (coord 1))
      (8+2*rounds) leave exited left leavePC leaveStatus
  have firstClock : first.instruction=10+2*rounds := by
    rw [clock0,leaveClock]
    omega
  have secondClock : second.instruction=11+2*rounds := by
    rw [clock1,leaveClock]
    omega
  have exitClock : second.instruction+1=12+2*rounds := by
    rw [secondClock]
    omega
  have onlyMemory : ∀ event∈effects,∃ memory,event.kind=.memory memory :=
    MachineState.tma2DElements_effect_memory consumerArrived (geometry 1) (coord 1)
      (memory 1) (candidate.oracle (coord 1)) tmaSpec map 0 0 0 query effects data
  refine ⟨map,effects,query,rounds,access0,access1,chosen,valid,data,onlyMemory,earlier,selected,?_,by omega⟩
  rw [consumer_candidate_one_thread]
  change (MachineState.run consumerProgram (geometry 1) (coord 1) profile (memory 1)
    (candidate.oracle (coord 1)) (candidate.steps (coord 1))).events=_
  rw [afterEvents,events] at finalEvents
  simp only [consumerTailReadEvent] at finalEvents
  rw [leaveClock,firstClock,exitClock,secondClock] at finalEvents
  simpa only [consumerSourceEvents,consumerSourceReadEvent,List.append_assoc,List.cons_append,List.nil_append]
    using finalEvents

#print axioms consumer_candidate_one_thread
#print axioms completed_consumer_candidate_source
end PTX.Model.Tests.TensorMapHistory
