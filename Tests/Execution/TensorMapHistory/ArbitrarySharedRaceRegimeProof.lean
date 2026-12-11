import Tests.Execution.TensorMapHistory.ArbitrarySharedVisibilityProof
namespace PTX.Model.Tests.TensorMapHistory
open MachineState
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

/-- One actual consumer descriptor fixes the width/alignment regime of ALL
of its shared writes,even when the descriptor is not yet proved fresh. -/
theorem complete_trace_shared_write_regime (profile : MachineProfile)
    {incoming final : InitialMemory}
    (trace : SequentialTrace [producerStage profile,consumerStage profile] incoming final)
    (complete : trace.Complete) :
    ∃ width,∀ event operation access,event∈trace.events → event.memory?=some operation →
      operation.write=some access → access.footprint.space=.shared (thread 1).cta →
      operation.wellFormed ∧ ∀ other,(operation.read=some other ∨ operation.write=some other) →
        other.footprint.size=width ∧ other.footprint.base.toNat%width=0 := by
  cases trace with
  | cons producer tail=>
    cases tail with
    | cons consumer remaining=>
      cases remaining
      obtain ⟨map,effects,query,rounds,access0,access1,_,_,data,_,_,_,events,_⟩:=
        completed_consumer_candidate_source profile _ consumer.execution complete.2.1
      refine ⟨map.element.bytes,?_⟩
      intro event operation access member memoryEvent writing shared
      rw [SequentialTrace.events_cons] at member
      rcases List.mem_append.mp member with fromProducer | later
      · have actual:=producer.write_event_in_execution event operation access fromProducer memoryEvent writing
        obtain ⟨old,_,_,footprint⟩:=completed_producer_write_source profile _ producer.execution complete.1
          event operation access actual memoryEvent writing
        rw [footprint] at shared
        cases shared
      · rw [SequentialTrace.events_cons,SequentialTrace.events_nil,List.append_nil] at later
        have actual:=consumer.write_event_in_execution event operation access later memoryEvent writing
        have sourceMember : event∈consumerSourceEvents map effects rounds access0 access1 :=
          Eq.mp (congrArg (fun es=>event∈es) events) actual
        have effect:=consumer_source_write_is_effect map effects rounds access0 access1 event operation access sourceMember memoryEvent writing
        have well:=tma2DElements_memory_wellFormed consumerArrived (geometry 1) (coord 1) (memory 1)
          (consumer.execution.oracle (coord 1)) tmaSpec map 0 0 0 query effects event operation data effect memoryEvent
        obtain ⟨_,_,_,_,_,form,_,shape⟩:=consumer_data_write_source (consumer.execution.oracle (coord 1)) map query effects
          data event operation access effect memoryEvent writing
        refine ⟨well,?_⟩
        intro other facet
        rw [form] at facet
        simp at facet
        subst other
        exact shape

/-- Actual overlapping shared writes have the SAME complete footprint.
The chosen width is derived from the one real consumer execution. -/
theorem actual_shared_write_write_uniform (profile : MachineProfile)
    {incoming final : InitialMemory}
    (trace : SequentialTrace [producerStage profile,consumerStage profile] incoming final)
    (complete : trace.Complete) (witness : ConsistencyWitness)
    (first last : Nat) (byte : PhysicalByte) (leftValue rightValue : SymbolicByte)
    (left : (witness.graph (.stream trace memoryPlan)).toByteGraph.writes first byte leftValue)
    (right : (witness.graph (.stream trace memoryPlan)).toByteGraph.writes last byte rightValue)
    (shared : byte.allocation=6)
    (overlap : (witness.graph (.stream trace memoryPlan)).toByteGraph.virtualOverlap first last) :
    (witness.graph (.stream trace memoryPlan)).toByteGraph.uniformSize first last := by
  obtain ⟨width,regime⟩:=complete_trace_shared_write_regime profile trace complete
  have shape (id : Nat) (value : SymbolicByte)
      (writing : (witness.graph (.stream trace memoryPlan)).toByteGraph.writes id byte value) :
      ∃ operation,(witness.graph (.stream trace memoryPlan)).memory? id=some operation ∧
        operation.wellFormed ∧ ∀ access,(operation.read=some access ∨ operation.write=some access) →
          access.footprint.size=width ∧ access.footprint.base.toNat%width=0 := by
    obtain ⟨operation,found,access,facet,address,payload,mapped⟩:=writing
    have inside : access.footprint.contains address := by
      by_contra outside
      simp [MemoryAccess.atAddress,outside] at payload
    have actualShared:=arbitrary_consumer_shared_address profile trace witness id address byte mapped shared
    have actual : ∃ event,(witness.graph (.stream trace memoryPlan)).event? id=some event ∧ event.memory?=some operation:=
      Option.bind_eq_some_iff.mp found
    obtain ⟨event,lookup,kind⟩:=actual
    exact ⟨operation,found,regime event operation access (List.mem_of_getElem? lookup) kind facet (inside.1.symm.trans actualShared.1)⟩
  obtain ⟨firstOp,firstFound,firstWell,firstShape⟩:=shape first leftValue left
  obtain ⟨lastOp,lastFound,lastWell,lastShape⟩:=shape last rightValue right
  exact ByteGraph.uniformSize_of_aligned_overlap _ first last firstOp lastOp width firstFound lastFound firstWell lastWell firstShape lastShape overlap

/-- Shared read/write conflicts are ordered;shared write/write conflicts
are uniform. This discharges the shared portion of the original global
applicability guard,but does not claim the remaining global cases. -/
theorem actual_shared_races_uniform (profile : MachineProfile)
    {incoming final : InitialMemory}
    (trace : SequentialTrace [producerStage profile,consumerStage profile] incoming final)
    (complete : trace.Complete) (witness : ConsistencyWitness)
    (constraints : CandidateConstraints (.stream trace memoryPlan) witness)
    (first last : Nat) (byte : PhysicalByte)
    (shared : byte.allocation=6)
    (race : (witness.graph (.stream trace memoryPlan)).toByteGraph.raceAt
      (witness.graph (.stream trace memoryPlan)).po (witness.cause (.stream trace memoryPlan)) byte first last) :
    (witness.graph (.stream trace memoryPlan)).toByteGraph.uniformSize first last := by
  rcases race.1.2.2 with (⟨⟨leftValue,left⟩,(⟨rightValue,right⟩ | ⟨rightValue,right⟩)⟩ | ⟨⟨leftValue,left⟩,⟨rightValue,right⟩⟩)
  · exact False.elim (race.2.1 (actual_shared_write_read_cause profile trace complete witness constraints first last byte leftValue rightValue left right shared))
  · exact actual_shared_write_write_uniform profile trace complete witness first last byte leftValue rightValue left right shared race.1.2.1
  · exact False.elim (race.2.2.1 (actual_shared_write_read_cause profile trace complete witness constraints last first byte rightValue leftValue right left shared))

#print axioms complete_trace_shared_write_regime
#print axioms actual_shared_write_write_uniform
#print axioms actual_shared_races_uniform
end PTX.Model.Tests.TensorMapHistory
