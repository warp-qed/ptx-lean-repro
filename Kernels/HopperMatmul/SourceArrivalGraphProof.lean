import Kernels.HopperMatmul.SourceArrivalOutputProof
import Kernels.HopperMatmul.ProgramMBarrierShapeGraphProof

namespace HopperMatmul
open PTX.Model
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768

/-- An actual graph arrival belongs to the exact complete source log of
its emitting producer. This connects the graph/history proofs to source
iterations, instead of introducing an assumed logical arrival sequence. -/
theorem graph_arrival_in_source_log
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (e : ObservedExecution (kernel p profile initial)) (w : ConsistencyWitness)
    (complete : e.execution.Complete) (id : Nat) (point : ProgramPoint)
    (record : MBarrierRecord) (count tx : Nat) (drop noComplete : Bool) (token : Option (BitVec 64))
    (found : (w.graph e).event? id=some ⟨.program point,.mbarrier record⟩)
    (arrival : record.operation=.update (.arrive count drop tx noComplete) token) :
    ∃ (thread : ThreadCoord (geometry p)) (tripCount : BitVec 32) (log : List SourceIteration),
      producerFlag p thread=true ∧ SourceIterationTrace tripCount 0 log ∧
      (point,record)∈
        [sourceArrivalAt p thread 0 13,sourceArrivalAt p thread 1 16]++
          log.flatMap (refillArrivalLog p thread tripCount true) := by
  let event : Event SymbolicByte:=⟨.program point,.mbarrier record⟩
  have observed : event∈e.events := List.mem_iff_getElem?.mpr ⟨id,found⟩
  have raw:=observed_program_event_in_execution e event point observed rfl
  obtain ⟨thread,member⟩:=(e.execution.event_mem event).mp raw
  change event∈(runState p profile thread (e.execution.oracle thread) (e.execution.steps thread)).events at member
  have shape:=(complete_thread_barrier_shape p profile thread (e.execution.oracle thread)
    (e.execution.steps thread) (complete thread)) event member point record rfl
  have producer : producerFlag p thread=true := by
    cases shape with
    | «initialize» stage yes identity=>cases arrival
    | arrive stage yes identity=>exact yes
    | wait counter success=>cases arrival
  obtain ⟨tripCount,log,tests,events⟩:=complete_thread_source_arrival_log
    p profile thread (e.execution.oracle thread) (e.execution.steps thread) (complete thread)
  have projected : (point,record)∈sourceArrivals
      (runState p profile thread (e.execution.oracle thread) (e.execution.steps thread)).events := by
    exact List.mem_filterMap.mpr ⟨event,member,by simp [event,sourceArrival?,arrival]⟩
  rw [events,producer] at projected
  exact ⟨thread,tripCount,log,producer,tests,by simpa using projected⟩

#print axioms graph_arrival_in_source_log
end HopperMatmul
