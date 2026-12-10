import Kernels.MoEPipeline.HistoryMemoryRaceProof

namespace MoEPipeline
open PTX.Model
variable {initial final : InitialMemory}

/-- The actual Observer record reads its actual symbolic payload at its
mapped byte. This is event interpretation,not ValueAgreement or a Post. -/
theorem actual_history_observer_reads (cfg : Config) (profile : MachineProfile)
    (trace : SequentialTrace (stages cfg profile) initial final) (w : ConsistencyWitness)
    (read : Nat) (observer : SequentialLocatedEvent) (found : trace.locate read=some observer)
    (site : GlobalObservationSite) (member : site∈observer.snapshot.observed.domain.sites)
    (kind : observer.event=observerEvent observer.snapshot.launch site
      (observer.snapshot.observed.observed site.physical)) :
    (w.graph (.stream trace historyMemoryPlan)).toByteGraph.reads read site.physical
      (observer.snapshot.observed.observed site.physical) := by
  let graph:=w.graph (.stream trace historyMemoryPlan)
  have event : graph.event? read=some (observerEvent observer.snapshot.launch site
      (observer.snapshot.observed.observed site.physical)) := by
    change (historyMemoryPlan.graph trace w.rf w.co w.sc).event? read=_
    rw [historyMemoryPlan.graph_event,found];exact congrArg some kind
  have record : graph.memory? read=some
      ⟨.observer observer.snapshot.launch,.load,⟨.relaxed,some .sys,.generic⟩,
        some ⟨singletonFootprint site.address,fun _=>observer.snapshot.observed.observed site.physical⟩,none⟩ := by
    simp [ExecutionGraph.memory?,event,observerEvent,Event.memory?]
  refine ⟨_,record,_,rfl,site.address,?_,
    (actual_history_observer_access cfg profile trace w read observer found site member kind).1.1⟩
  simp [MemoryAccess.atAddress,singletonFootprint,Footprint.contains]

/-- A real earlier Observer cannot select a later store as its rf source,
even if the numerical payload happens to equal that future store. The SAME
global candidate and original read-before-write law reject that edge. -/
theorem actual_history_prior_observer_rejects_future_source (cfg : Config) (profile : MachineProfile)
    (valid : cfg.Valid) (trace : SequentialTrace (stages cfg profile) initial final)
    (complete : trace.Complete) (w : ConsistencyWitness)
    (checks : CandidateConstraints (.stream trace historyMemoryPlan) w)
    (read write : Nat) (observer writer : SequentialLocatedEvent)
    (readFound : trace.locate read=some observer) (writeFound : trace.locate write=some writer)
    (later : observer.stage<writer.stage)
    (site : GlobalObservationSite) (member : site∈observer.snapshot.observed.domain.sites)
    (kind : observer.event=observerEvent observer.snapshot.launch site
      (observer.snapshot.observed.observed site.physical))
    (value : SymbolicByte)
    (written : (w.graph (.stream trace historyMemoryPlan)).toByteGraph.writes write site.physical value) :
    ¬w.rf site.physical (.event write) read := by
  have laws:=actual_history_enabled_memory_laws cfg profile valid trace complete w checks
  have reading:=actual_history_observer_reads cfg profile trace w read observer readFound site member kind
  have cause:=actual_history_observer_cause_to_later_write cfg profile valid trace complete w
    read write observer writer readFound writeFound later site member kind value written
  exact laws.readBeforeWrite read write site.physical ⟨_,reading⟩ ⟨value,written⟩ cause

/-- Once the actual writer has completed before this Observer,the original
coherence-initiality and write-before-read law reject a stale W0 source.
Neither a new freshness axiom nor a chosen expected output is introduced. -/
theorem actual_history_observer_rejects_stale_initial_source (cfg : Config) (profile : MachineProfile)
    (valid : cfg.Valid) (trace : SequentialTrace (stages cfg profile) initial final)
    (complete : trace.Complete) (w : ConsistencyWitness)
    (checks : CandidateConstraints (.stream trace historyMemoryPlan) w)
    (write read : Nat) (writer observer : SequentialLocatedEvent)
    (writeFound : trace.locate write=some writer) (readFound : trace.locate read=some observer)
    (ordered : writer.stage≤observer.stage)
    (site : GlobalObservationSite) (member : site∈observer.snapshot.observed.domain.sites)
    (kind : observer.event=observerEvent observer.snapshot.launch site
      (observer.snapshot.observed.observed site.physical))
    (value : SymbolicByte)
    (written : (w.graph (.stream trace historyMemoryPlan)).toByteGraph.writes write site.physical value) :
    ¬w.rf site.physical .initial read := by
  have laws:=actual_history_enabled_memory_laws cfg profile valid trace complete w checks
  have reading:=actual_history_observer_reads cfg profile trace w read observer readFound site member kind
  have cause : w.cause (.stream trace historyMemoryPlan) site.physical write read := by
    rcases lt_or_eq_of_le ordered with earlier | same
    · exact actual_history_earlier_write_cause_to_observer cfg profile valid trace complete w
        write read writer observer writeFound readFound earlier site member kind value written
    · exact actual_history_write_cause_to_own_observer cfg profile trace complete w
        write read writer observer writeFound readFound same site member kind value written
  have initialBefore:=laws.coherenceStructure.2.2.2 site.physical write value written
  exact laws.writeBeforeRead write read site.physical .initial value written ⟨_,reading⟩ cause initialBefore

#print axioms actual_history_observer_reads
#print axioms actual_history_prior_observer_rejects_future_source
#print axioms actual_history_observer_rejects_stale_initial_source
end MoEPipeline
