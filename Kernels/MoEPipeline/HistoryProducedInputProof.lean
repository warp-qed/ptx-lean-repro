import Kernels.MoEPipeline.HistoryProducerReadProof
import Kernels.MoEExperts.ProducedInputProof
import Kernels.MoECombine.ProducedInputProof

namespace MoEPipeline
open PTX.Model
variable {initial final : InitialMemory}
set_option autoImplicit false
set_option maxHeartbeats 1000000

theorem actual_history_produced_read_regions_from_local (cfg : Config) (profile : MachineProfile)
    (trace : SequentialTrace (stages cfg profile) initial final) (w : ConsistencyWitness)
    (read : Nat) (reader : SequentialLocatedEvent) (found : trace.locate read=some reader)
    (localRegions : ∀ byte value,
      (reader.snapshot.observed.toGraph w.rf w.co w.sc).toByteGraph.reads reader.localId.val byte value →
        ProducedReadRegion reader.stage byte.allocation) :
    ∀ byte value,(w.graph (.stream trace historyMemoryPlan)).toByteGraph.reads read byte value →
      ProducedReadRegion reader.stage byte.allocation := by
  intro byte value reading
  obtain ⟨native,mapped,actual⟩:=
    (historyMemoryPlan.graph_reads_at_location trace w.rf w.co w.sc read reader found byte value).mp reading
  have localReading:=(SequentialTrace.reads_at_location trace read reader found native value w.rf w.co w.sc).mp actual
  have classified:=localRegions native value localReading
  have small : native.allocation<10 := by unfold ProducedReadRegion at classified;omega
  have persistent : native.allocation≠3 := by unfold ProducedReadRegion at classified;omega
  have same:=history_persistent_allocation_of_resolved trace reader.stage native byte mapped small persistent
  rw [same]
  exact classified

theorem history_produced_byte_resolves {cfg : Config} {profile : MachineProfile} (trace : SequentialTrace (stages cfg profile) initial final)
    (stage : Nat) (byte : PhysicalByte) (region : ProducedReadRegion stage byte.allocation) :
    historyMemoryPlan.resolve trace stage byte=some byte := by
  have small : byte.allocation<10 := by unfold ProducedReadRegion at region;omega
  have persistent : byte.allocation≠3 := by unfold ProducedReadRegion at region;omega
  cases byte with
  | mk allocation offset=>
    simp [SequentialMemoryPlan.resolve,SequentialMemoryPlan.initialByte?,historyMemoryPlan,
      small,persistent,SequentialAllocationLifetime.activeAt,bind,Option.bind]

/-- The actual experts route event is connected to the
common producer without a correct-Oracle or local Consistent hypothesis.
The caller supplies its actual event lookup and the producer's real store;
the complete footprint,ordering,taint and consumed value are proved here. -/
theorem actual_history_experts_route_byte_value (cfg : Config) (profile : MachineProfile)
    (valid : cfg.Valid) (trace : SequentialTrace (stages cfg profile) initial final)
    (complete : trace.Complete) (w : ConsistencyWitness)
    (checks : CandidateConstraints (.stream trace historyMemoryPlan) w)
    (read write : Nat) (reader writer : SequentialLocatedEvent)
    (readFound : trace.locate read=some reader) (writeFound : trace.locate write=some writer)
    (atStage : reader.stage=1)
    (localInitial : InitialMemory) (e : ObservedExecution (MoEExperts.kernel (expertParams cfg) profile localInitial))
    (snapshotSame : reader.snapshot=⟨MoEExperts.kernel (expertParams cfg) profile localInitial,e⟩)
    (thread : ThreadCoord (MoEExperts.geometry (expertParams cfg)))
    (i : Fin (MoEExperts.elements (expertParams cfg) 0)) (bytes : Fin 4 → SymbolicByte) (clock : Nat)
    (event : (e.toGraph w.rf w.co w.sc).event? reader.localId.val=some
      (MoEExperts.inputEvent (expertParams cfg) thread clock
        (MoEExperts.bufferAccess (expertParams cfg) 0 i bytes
          (MoEExperts.HistoryTrace.address_buffer_no_wrap (expertParams cfg) (experts_address_facts cfg valid) 0))))
    (j : Fin 4) (value : SymbolicByte)
    (written : (w.graph (.stream trace historyMemoryPlan)).toByteGraph.writes write
      ⟨MoEExperts.allocation 0,4*i.val+j.val⟩ value) :
    bytes j=value := by
  let localIndex : Nat:=reader.localId.val
  let access:=MoEExperts.bufferAccess (expertParams cfg) 0 i bytes
    (MoEExperts.HistoryTrace.address_buffer_no_wrap (expertParams cfg) (experts_address_facts cfg valid) 0)
  let operation : MemoryOperation SymbolicByte:=
    ⟨.gpuThread ((MoEExperts.geometry (expertParams cfg)).threadId thread),.load,
      ⟨.weak,none,.generic⟩,some access,none⟩
  have localFound : (reader.snapshot.observed.toGraph w.rf w.co w.sc).event? localIndex=some reader.event :=
    List.getElem?_eq_getElem reader.localId.isLt
  rw [snapshotSame] at localFound
  have sameEvent : reader.event=MoEExperts.inputEvent (expertParams cfg) thread clock access :=
    Option.some.inj (localFound.symm.trans event)
  have program : ∃ point,reader.event.origin=.program point := by
    rw [sameEvent]
    exact ⟨_,rfl⟩
  have record : (w.graph (.stream trace historyMemoryPlan)).memory? read=some operation := by
    change (historyMemoryPlan.graph trace w.rf w.co w.sc).memory? read=some operation
    rw [historyMemoryPlan.graph_memory,readFound]
    change reader.event.memory?=some operation
    rw [sameEvent]
    rfl
  have localRegions : ∀ byte readValue,
      (reader.snapshot.observed.toGraph w.rf w.co w.sc).toByteGraph.reads localIndex byte readValue →
        ProducedReadRegion reader.stage byte.allocation := by
    intro byte readValue reading
    rw [snapshotSame] at reading
    obtain ⟨k,same,_⟩:=MoEExperts.HistoryTrace.address_input_event_reads (expertParams cfg) (experts_address_facts cfg valid)
      profile localInitial e w.rf w.co w.sc thread 0 i bytes clock localIndex event byte readValue reading
    have allocationSame:=congrArg PhysicalByte.allocation same
    exact Or.inl ⟨atStage,by simpa [MoEExperts.allocation] using allocationSame⟩
  have regions:=actual_history_produced_read_regions_from_local cfg profile trace w read reader readFound localRegions
  have nativeReading:=MoEExperts.HistoryTrace.address_input_event_byte (expertParams cfg) (experts_address_facts cfg valid)
    profile localInitial e w.rf w.co w.sc thread 0 i bytes clock localIndex event j
  have reading : (w.graph (.stream trace historyMemoryPlan)).toByteGraph.reads read
      ⟨MoEExperts.allocation 0,4*i.val+j.val⟩ (bytes j) := by
    apply (historyMemoryPlan.graph_reads_at_location trace w.rf w.co w.sc read reader readFound _ _).mpr
    refine ⟨⟨MoEExperts.allocation 0,4*i.val+j.val⟩,?_,?_⟩
    · apply history_produced_byte_resolves trace reader.stage
      apply localRegions _ _
      change (reader.snapshot.observed.toGraph w.rf w.co w.sc).toByteGraph.reads localIndex _ _
      rw [snapshotSame]
      exact nativeReading
    · apply (SequentialTrace.reads_at_location trace read reader readFound _ _ w.rf w.co w.sc).mpr
      change (reader.snapshot.observed.toGraph w.rf w.co w.sc).toByteGraph.reads localIndex _ _
      rw [snapshotSame]
      exact nativeReading
  exact actual_history_produced_read_value cfg profile valid trace complete w checks read write reader writer
    readFound writeFound program operation record rfl regions _ (bytes j) value reading written

#print axioms actual_history_experts_route_byte_value
/-- The actual combine input event is connected to the
common producer without a correct-Oracle or local Consistent hypothesis.
The caller supplies its actual event lookup and the producer's real store;
the complete footprint,ordering,taint and consumed value are proved here. -/
theorem actual_history_combine_input_byte_value (cfg : Config) (profile : MachineProfile)
    (valid : cfg.Valid) (trace : SequentialTrace (stages cfg profile) initial final)
    (complete : trace.Complete) (w : ConsistencyWitness)
    (checks : CandidateConstraints (.stream trace historyMemoryPlan) w)
    (read write : Nat) (reader writer : SequentialLocatedEvent)
    (readFound : trace.locate read=some reader) (writeFound : trace.locate write=some writer)
    (atStage : reader.stage=2)
    (localInitial : InitialMemory) (e : ObservedExecution (MoECombine.kernel (combineParams cfg) profile localInitial))
    (snapshotSame : reader.snapshot=⟨MoECombine.kernel (combineParams cfg) profile localInitial,e⟩)
    (thread : ThreadCoord (MoECombine.geometry (combineParams cfg)))
    (buffer : MoECombine.Buffer) (inputBuffer : buffer.val<2)
    (i : Fin (MoECombine.elements (combineParams cfg))) (bytes : Fin 4 → SymbolicByte) (clock : Nat)
    (event : (e.toGraph w.rf w.co w.sc).event? reader.localId.val=some
      (MoECombine.inputEvent (combineParams cfg) thread clock
        (MoECombine.bufferAccess (combineParams cfg) buffer i bytes
          (MoECombine.HistoryTrace.address_buffer_no_wrap (combineParams cfg) (combine_address_facts cfg valid) buffer))))
    (j : Fin 4) (value : SymbolicByte)
    (written : (w.graph (.stream trace historyMemoryPlan)).toByteGraph.writes write
      ⟨MoECombine.allocation buffer,4*i.val+j.val⟩ value) :
    bytes j=value := by
  let localIndex : Nat:=reader.localId.val
  let access:=MoECombine.bufferAccess (combineParams cfg) buffer i bytes
    (MoECombine.HistoryTrace.address_buffer_no_wrap (combineParams cfg) (combine_address_facts cfg valid) buffer)
  let operation : MemoryOperation SymbolicByte:=
    ⟨.gpuThread ((MoECombine.geometry (combineParams cfg)).threadId thread),.load,
      ⟨.weak,none,.generic⟩,some access,none⟩
  have localFound : (reader.snapshot.observed.toGraph w.rf w.co w.sc).event? localIndex=some reader.event :=
    List.getElem?_eq_getElem reader.localId.isLt
  rw [snapshotSame] at localFound
  have sameEvent : reader.event=MoECombine.inputEvent (combineParams cfg) thread clock access :=
    Option.some.inj (localFound.symm.trans event)
  have program : ∃ point,reader.event.origin=.program point := by
    rw [sameEvent]
    exact ⟨_,rfl⟩
  have record : (w.graph (.stream trace historyMemoryPlan)).memory? read=some operation := by
    change (historyMemoryPlan.graph trace w.rf w.co w.sc).memory? read=some operation
    rw [historyMemoryPlan.graph_memory,readFound]
    change reader.event.memory?=some operation
    rw [sameEvent]
    rfl
  have localRegions : ∀ byte readValue,
      (reader.snapshot.observed.toGraph w.rf w.co w.sc).toByteGraph.reads localIndex byte readValue →
        ProducedReadRegion reader.stage byte.allocation := by
    intro byte readValue reading
    rw [snapshotSame] at reading
    obtain ⟨k,same,_⟩:=MoECombine.HistoryTrace.address_input_event_reads (combineParams cfg) (combine_address_facts cfg valid)
      profile localInitial e w.rf w.co w.sc thread buffer i bytes clock localIndex event byte readValue reading
    have allocationSame:=congrArg PhysicalByte.allocation same
    apply Or.inr
    refine ⟨atStage,?_⟩
    have possibilities : buffer.val=0 ∨ buffer.val=1 := by omega
    rcases possibilities with zero | one
    · exact Or.inl (by simpa only [MoECombine.allocation,zero,Nat.add_zero] using allocationSame)
    · exact Or.inr (by simpa only [MoECombine.allocation,one] using allocationSame)
  have regions:=actual_history_produced_read_regions_from_local cfg profile trace w read reader readFound localRegions
  have nativeReading:=MoECombine.HistoryTrace.address_input_event_byte (combineParams cfg) (combine_address_facts cfg valid)
    profile localInitial e w.rf w.co w.sc thread buffer i bytes clock localIndex event j
  have reading : (w.graph (.stream trace historyMemoryPlan)).toByteGraph.reads read
      ⟨MoECombine.allocation buffer,4*i.val+j.val⟩ (bytes j) := by
    apply (historyMemoryPlan.graph_reads_at_location trace w.rf w.co w.sc read reader readFound _ _).mpr
    refine ⟨⟨MoECombine.allocation buffer,4*i.val+j.val⟩,?_,?_⟩
    · apply history_produced_byte_resolves trace reader.stage
      apply localRegions _ _
      change (reader.snapshot.observed.toGraph w.rf w.co w.sc).toByteGraph.reads localIndex _ _
      rw [snapshotSame]
      exact nativeReading
    · apply (SequentialTrace.reads_at_location trace read reader readFound _ _ w.rf w.co w.sc).mpr
      change (reader.snapshot.observed.toGraph w.rf w.co w.sc).toByteGraph.reads localIndex _ _
      rw [snapshotSame]
      exact nativeReading
  exact actual_history_produced_read_value cfg profile valid trace complete w checks read write reader writer
    readFound writeFound program operation record rfl regions _ (bytes j) value reading written

#print axioms actual_history_combine_input_byte_value
#print axioms actual_history_produced_read_regions_from_local
#print axioms history_produced_byte_resolves
end MoEPipeline
