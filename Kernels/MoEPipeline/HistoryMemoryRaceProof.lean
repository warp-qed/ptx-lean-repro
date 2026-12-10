import Kernels.MoEPipeline.HistoryObserverOrderingProof

namespace MoEPipeline
open PTX.Model
variable {initial final : InitialMemory}
set_option maxHeartbeats 1000000

theorem actual_history_observer_read_physical (cfg : Config) (profile : MachineProfile)
    (trace : SequentialTrace (stages cfg profile) initial final) (w : ConsistencyWitness)
    (read : Nat) (observer : SequentialLocatedEvent) (found : trace.locate read=some observer)
    (site : GlobalObservationSite) (member : site∈observer.snapshot.observed.domain.sites)
    (kind : observer.event=observerEvent observer.snapshot.launch site
      (observer.snapshot.observed.observed site.physical))
    (byte : PhysicalByte) (value : SymbolicByte)
    (reading : (w.graph (.stream trace historyMemoryPlan)).toByteGraph.reads read byte value) :
    byte=site.physical := by
  let graph:=w.graph (.stream trace historyMemoryPlan)
  have event : graph.event? read=some (observerEvent observer.snapshot.launch site
      (observer.snapshot.observed.observed site.physical)) := by
    change (historyMemoryPlan.graph trace w.rf w.co w.sc).event? read=_
    rw [historyMemoryPlan.graph_event,found];exact congrArg some kind
  have record : graph.memory? read=some
      ⟨.observer observer.snapshot.launch,.load,⟨.relaxed,some .sys,.generic⟩,
        some ⟨singletonFootprint site.address,fun _=>observer.snapshot.observed.observed site.physical⟩,none⟩ := by
    simp [ExecutionGraph.memory?,event,observerEvent,Event.memory?]
  obtain ⟨operation,actualRecord,access,selected,physical⟩:=reading
  have same : operation=⟨.observer observer.snapshot.launch,.load,⟨.relaxed,some .sys,.generic⟩,
      some ⟨singletonFootprint site.address,fun _=>observer.snapshot.observed.observed site.physical⟩,none⟩ :=
    Option.some.inj (actualRecord.symm.trans record)
  subst operation
  cases selected
  exact (observer_access_physical_unique (graph.layoutAt read) site _ byte value
    (actual_history_observer_access cfg profile trace w read observer found site member kind).1.1 physical).1

/-- Every real Observer is race-free in the common graph. A writer can be
in an earlier,the same,or a later actual stage;each case uses an actual
same-byte cause,not the enumeration order or an assumed race-free Pre. -/
theorem actual_history_observer_no_race (cfg : Config) (profile : MachineProfile)
    (valid : cfg.Valid) (trace : SequentialTrace (stages cfg profile) initial final)
    (complete : trace.Complete) (w : ConsistencyWitness)
    (read : Nat) (observer : SequentialLocatedEvent) (found : trace.locate read=some observer)
    (site : GlobalObservationSite) (member : site∈observer.snapshot.observed.domain.sites)
    (kind : observer.event=observerEvent observer.snapshot.launch site
      (observer.snapshot.observed.observed site.physical)) :
    ∀ other,¬(w.graph (.stream trace historyMemoryPlan)).toByteGraph.dataRace
      (w.graph (.stream trace historyMemoryPlan)).po (w.cause (.stream trace historyMemoryPlan)) read other ∧
      ¬(w.graph (.stream trace historyMemoryPlan)).toByteGraph.dataRace
        (w.graph (.stream trace historyMemoryPlan)).po (w.cause (.stream trace historyMemoryPlan)) other read := by
  let graph:=w.graph (.stream trace historyMemoryPlan)
  have event : graph.event? read=some (observerEvent observer.snapshot.launch site
      (observer.snapshot.observed.observed site.physical)) := by
    change (historyMemoryPlan.graph trace w.rf w.co w.sc).event? read=_
    rw [historyMemoryPlan.graph_event,found];exact congrArg some kind
  have record : graph.memory? read=some
      ⟨.observer observer.snapshot.launch,.load,⟨.relaxed,some .sys,.generic⟩,
        some ⟨singletonFootprint site.address,fun _=>observer.snapshot.observed.observed site.physical⟩,none⟩ := by
    simp [ExecutionGraph.memory?,event,observerEvent,Event.memory?]
  apply ByteGraph.readonly_no_race_of_comparable_writes
  · intro byte value written
    obtain ⟨operation,actualRecord,access,writing,_⟩:=written
    have same : operation=⟨.observer observer.snapshot.launch,.load,⟨.relaxed,some .sys,.generic⟩,
        some ⟨singletonFootprint site.address,fun _=>observer.snapshot.observed.observed site.physical⟩,none⟩ :=
      Option.some.inj (actualRecord.symm.trans record)
    subst operation
    cases writing
  · intro byte value reading write written actualWrite
    have same:=actual_history_observer_read_physical cfg profile trace w read observer found site member kind byte value reading
    subst byte
    have retainedWrite:=actualWrite
    obtain ⟨operation,writeRecord,_⟩:=actualWrite
    change (historyMemoryPlan.graph trace w.rf w.co w.sc).memory? write=some operation at writeRecord
    rw [historyMemoryPlan.graph_memory] at writeRecord
    cases writeFound : trace.locate write with
    | none=>simp [writeFound] at writeRecord
    | some writer=>
      rcases lt_trichotomy writer.stage observer.stage with earlier | sameStage | later
      · exact Or.inl (actual_history_earlier_write_cause_to_observer cfg profile valid trace complete w
          write read writer observer writeFound found earlier site member kind written retainedWrite)
      · exact Or.inl (actual_history_write_cause_to_own_observer cfg profile trace complete w
          write read writer observer writeFound found sameStage site member kind written retainedWrite)
      · exact Or.inr (actual_history_observer_cause_to_later_write cfg profile valid trace complete w
          read write observer writer found writeFound later site member kind written retainedWrite)

theorem actual_history_operation_memory_regime (cfg : Config) (profile : MachineProfile)
    (valid : cfg.Valid) (trace : SequentialTrace (stages cfg profile) initial final)
    (complete : trace.Complete) (w : ConsistencyWitness) (id : Nat)
    (operation : MemoryOperation SymbolicByte)
    (record : (w.graph (.stream trace historyMemoryPlan)).memory? id=some operation) :
    (∀ other,¬(w.graph (.stream trace historyMemoryPlan)).toByteGraph.dataRace
      (w.graph (.stream trace historyMemoryPlan)).po (w.cause (.stream trace historyMemoryPlan)) id other ∧
      ¬(w.graph (.stream trace historyMemoryPlan)).toByteGraph.dataRace
        (w.graph (.stream trace historyMemoryPlan)).po (w.cause (.stream trace historyMemoryPlan)) other id) ∨
    (operation.wellFormed ∧ ∀ access,(operation.read=some access ∨ operation.write=some access) →
      access.footprint.size=4 ∧ access.footprint.base.toNat%4=0) := by
  have graphRecord:=record
  change (historyMemoryPlan.graph trace w.rf w.co w.sc).memory? id=some operation at record
  rw [historyMemoryPlan.graph_memory] at record
  cases found : trace.locate id with
  | none=>simp [found] at record
  | some located=>
    simp only [found,Option.bind_some] at record
    rcases actual_located_memory_regime cfg profile trace w.rf w.co w.sc id located found operation record with
        ⟨well,⟨_,parameter | global⟩,_⟩ | ⟨site,member,kind,rfl⟩
    · obtain ⟨_,readonly,access,selected,space⟩:=parameter
      exact Or.inl (actual_history_parameter_operation_no_race cfg profile trace w.rf w.co w.sc
        (w.cause (.stream trace historyMemoryPlan)) id located found operation access graphRecord readonly selected space)
    · exact Or.inr ⟨well,fun access selected=>(global access selected).2⟩
    · exact Or.inl (actual_history_observer_no_race cfg profile valid trace complete w id located found site member kind)

/-- The original global mixed-size applicability guard is DERIVED for the
actual MoE shared graph,under original Config.Valid and actual completion.
It is not added to Pre,nor replaced by independent local memory laws. -/
theorem actual_history_no_mixed_size_race (cfg : Config) (profile : MachineProfile)
    (valid : cfg.Valid) (trace : SequentialTrace (stages cfg profile) initial final)
    (complete : trace.Complete) (w : ConsistencyWitness) :
    (w.graph (.stream trace historyMemoryPlan)).toByteGraph.noMixedSizeRace
      (w.graph (.stream trace historyMemoryPlan)).po (w.cause (.stream trace historyMemoryPlan)) := by
  let graph:=w.graph (.stream trace historyMemoryPlan)
  intro first last race
  have retained:=race
  obtain ⟨byte,conflict,_,_,_⟩:=retained
  obtain ⟨left,right,a,b,leftRecord,rightRecord,_,_,overlap⟩:=conflict.2.1
  rcases actual_history_operation_memory_regime cfg profile valid trace complete w first left leftRecord with
      safe | ⟨leftWell,leftShape⟩
  · exact False.elim ((safe last).1 race)
  · rcases actual_history_operation_memory_regime cfg profile valid trace complete w last right rightRecord with
        safe | ⟨rightWell,rightShape⟩
    · exact False.elim ((safe first).2 race)
    · exact ByteGraph.uniformSize_of_aligned_overlap graph.toByteGraph first last left right 4
        leftRecord rightRecord leftWell rightWell leftShape rightShape conflict.2.1

/-- Enable the original memory laws on the SAME unified historical witness.
No local certificate projection or replacement applicability condition is
used. This is a premise for global read-value reasoning,not a final Post. -/
theorem actual_history_enabled_memory_laws (cfg : Config) (profile : MachineProfile)
    (valid : cfg.Valid) (trace : SequentialTrace (stages cfg profile) initial final)
    (complete : trace.Complete) (w : ConsistencyWitness)
    (checks : CandidateConstraints (.stream trace historyMemoryPlan) w) :
    (w.graph (.stream trace historyMemoryPlan)).toByteGraph.EnabledMemoryLaws
      (w.graph (.stream trace historyMemoryPlan)).po (w.cause (.stream trace historyMemoryPlan)) :=
  checks.enabled_memory_laws (actual_history_no_mixed_size_race cfg profile valid trace complete w)

theorem actual_history_consistent_enabled_laws (cfg : Config) (profile : MachineProfile)
    (valid : cfg.Valid) (trace : SequentialTrace (stages cfg profile) initial final)
    (complete : trace.Complete) (consistent : Consistent (.stream trace historyMemoryPlan)) :
    ∃ w : ConsistencyWitness,CandidateConstraints (.stream trace historyMemoryPlan) w ∧
      (w.graph (.stream trace historyMemoryPlan)).toByteGraph.EnabledMemoryLaws
        (w.graph (.stream trace historyMemoryPlan)).po (w.cause (.stream trace historyMemoryPlan)) := by
  obtain ⟨w,checks⟩:=consistent.context_witness
  exact ⟨w,checks,actual_history_enabled_memory_laws cfg profile valid trace complete w checks⟩

#print axioms actual_history_enabled_memory_laws
#print axioms actual_history_consistent_enabled_laws
#print axioms actual_history_observer_read_physical
#print axioms actual_history_observer_no_race
#print axioms actual_history_operation_memory_regime
#print axioms actual_history_no_mixed_size_race
end MoEPipeline
