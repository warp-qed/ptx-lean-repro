import Tests.Execution.TensorMapHistory.ArbitraryObserverCompletionProof
namespace PTX.Model.Tests.TensorMapHistory
open MachineState
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

/-- Full128B descriptor reads and the real weak128B update are uniform
regardless of the mathematical descriptor values supplied by the Oracle. -/
theorem actual_descriptor_read_update_uniform (profile : MachineProfile)
    {incoming final : InitialMemory}
    (trace : SequentialTrace [producerStage profile,consumerStage profile] incoming final)
    (complete : trace.Complete) (witness : ConsistencyWitness)
    (read : Nat) (operation : MemoryOperation SymbolicByte) (map : TensorMap2D)
    (found : (witness.graph (.stream trace memoryPlan)).memory? read=some operation)
    (readOnly : operation.write=none) (readAccess : operation.read=some (descriptorAccess map)) :
    (witness.graph (.stream trace memoryPlan)).toByteGraph.uniformSize 5 read := by
  obtain ⟨old,_,updated,_⟩:=complete_trace_producer_facets profile trace complete witness
  have writeFound : (witness.graph (.stream trace memoryPlan)).memory? 5=some ((replacement old).writeOperation (thread 0)) := by
    simp only [ExecutionGraph.memory?,updated,Option.bind_some,Event.memory?]
  intro left right a b leftFound rightFound leftFacet rightFacet
  have sameLeft:=Option.some.inj (leftFound.symm.trans writeFound)
  subst left
  have sameRight:=Option.some.inj (rightFound.symm.trans found)
  subst right
  change (none=some a ∨ some (descriptorAccess {old with base:=1024})=some a) at leftFacet
  simp only [reduceCtorEq,Option.some.injEq,false_or] at leftFacet
  subst a
  rw [readOnly,readAccess] at rightFacet
  simp only [reduceCtorEq,Option.some.injEq,or_false] at rightFacet
  subst b
  exact ⟨rfl,rfl,rfl⟩

/-- Every actual global read conflicting with the sole descriptor write
is either a full uniform descriptor read or causally after that write.
This exhausts the actual data/API/Observer cases without global noMixed. -/
theorem actual_descriptor_write_read_disposition (profile : MachineProfile)
    {incoming final : InitialMemory}
    (trace : SequentialTrace [producerStage profile,consumerStage profile] incoming final)
    (complete : trace.Complete) (witness : ConsistencyWitness)
    (read : Nat) (byte : PhysicalByte) (written observed : SymbolicByte)
    (writing : (witness.graph (.stream trace memoryPlan)).toByteGraph.writes 5 byte written)
    (reading : (witness.graph (.stream trace memoryPlan)).toByteGraph.reads read byte observed)
    (descriptor : byte.allocation=0) :
    (witness.graph (.stream trace memoryPlan)).toByteGraph.uniformSize 5 read ∨
      witness.cause (.stream trace memoryPlan) byte 5 read := by
  have originalReading:=reading
  obtain ⟨operation,found,access,facet,address,payload,mapped⟩:=reading
  change (witness.graph (.stream trace memoryPlan)).memory? read=some operation at found
  have inside : access.footprint.contains address := by
    by_contra outside
    simp [MemoryAccess.atAddress,outside] at payload
  obtain ⟨grid,classification⟩:=arbitrary_graph_address_class profile trace witness read address byte mapped
  have globalAddress : address.space=.global 0 := by
    rcases classification with ⟨global,_⟩ | ⟨_,allocation,_⟩ | ⟨_,allocation,_⟩
    · exact global
    · omega
    · omega
  have source : ∃ event,(witness.graph (.stream trace memoryPlan)).event? read=some event ∧ event.memory?=some operation:=
    Option.bind_eq_some_iff.mp found
  obtain ⟨event,lookup,kind⟩:=source
  have inventory:=complete_trace_global_read_source profile trace complete event operation access
    (List.mem_of_getElem? lookup) kind facet (inside.1.symm.trans globalAddress)
  rcases inventory with ⟨old,equal,_⟩ | ⟨map,equal,_⟩ | ⟨identity,proxy⟩ | ⟨grid,site,value,equal⟩
  · left
    have actual : (witness.graph (.stream trace memoryPlan)).memory? read=some ((replacement old).readOperation (thread 0)) := by
      simp only [ExecutionGraph.memory?,lookup,equal,Option.bind_some,Event.memory?]
    exact actual_descriptor_read_update_uniform profile trace complete witness read _ old actual rfl rfl
  · left
    have actual : (witness.graph (.stream trace memoryPlan)).memory? read=
        some ⟨.gpuThread (thread 1),.load,⟨.weak,none,.tensormap⟩,some (descriptorAccess map),none⟩ := by
      simp only [ExecutionGraph.memory?,lookup,equal,consumerDescriptorEvent,Option.bind_some,Event.memory?]
    exact actual_descriptor_read_update_uniform profile trace complete witness read _ map actual rfl rfl
  · exact Or.inr (actual_data_read_after_update profile trace complete witness read event byte written observed
      writing originalReading lookup identity ⟨operation,found,proxy⟩)
  · exact Or.inr (actual_observer_read_after_update profile trace complete witness read grid site value byte written observed
      writing originalReading (lookup.trans (congrArg some equal)))

/-- All actual races on the descriptor allocation satisfy the original
uniform-size guard;the only writer is the actual event5. -/
theorem actual_descriptor_races_uniform (profile : MachineProfile)
    {incoming final : InitialMemory}
    (trace : SequentialTrace [producerStage profile,consumerStage profile] incoming final)
    (complete : trace.Complete) (witness : ConsistencyWitness)
    (constraints : CandidateConstraints (.stream trace memoryPlan) witness)
    (first last : Nat) (byte : PhysicalByte) (descriptor : byte.allocation=0)
    (race : (witness.graph (.stream trace memoryPlan)).toByteGraph.raceAt
      (witness.graph (.stream trace memoryPlan)).po (witness.cause (.stream trace memoryPlan)) byte first last) :
    (witness.graph (.stream trace memoryPlan)).toByteGraph.uniformSize first last := by
  rcases race.1.2.2 with (⟨⟨leftValue,left⟩,(⟨rightValue,right⟩ | ⟨rightValue,right⟩)⟩ | ⟨⟨leftValue,left⟩,⟨rightValue,right⟩⟩)
  · have same:=accepted_descriptor_writer_is_five profile trace complete witness constraints first byte leftValue left descriptor
    subst first
    rcases actual_descriptor_write_read_disposition profile trace complete witness last byte leftValue rightValue left right descriptor with uniform | cause
    · exact uniform
    · exact False.elim (race.2.1 cause)
  · have firstSame:=accepted_descriptor_writer_is_five profile trace complete witness constraints first byte leftValue left descriptor
    have lastSame:=accepted_descriptor_writer_is_five profile trace complete witness constraints last byte rightValue right descriptor
    exact False.elim (race.1.1 (firstSame.trans lastSame.symm))
  · have same:=accepted_descriptor_writer_is_five profile trace complete witness constraints last byte rightValue right descriptor
    subst last
    rcases actual_descriptor_write_read_disposition profile trace complete witness first byte rightValue leftValue right left descriptor with uniform | cause
    · intro leftOp rightOp a b leftFound rightFound leftFacet rightFacet
      have overlaps:=uniform rightOp leftOp b a rightFound leftFound rightFacet leftFacet
      exact ⟨overlaps.1.symm,overlaps.2.1.symm,overlaps.2.2.symm⟩
    · exact False.elim (race.2.2.1 cause)

#print axioms actual_descriptor_read_update_uniform
#print axioms actual_descriptor_write_read_disposition
#print axioms actual_descriptor_races_uniform
end PTX.Model.Tests.TensorMapHistory
