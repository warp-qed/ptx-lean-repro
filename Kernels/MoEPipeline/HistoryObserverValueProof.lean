import Kernels.MoEPipeline.HistoryWriterUniquenessProof

namespace MoEPipeline
open PTX.Model
variable {initial final : InitialMemory}
set_option autoImplicit false
set_option maxHeartbeats 1000000

/-- Observer freedom from taint is a consequence of actual ordering and
unique stores,not an extra assumption on the stream candidate. -/
theorem actual_history_observer_untainted (cfg : Config) (profile : MachineProfile)
    (valid : cfg.Valid) (trace : SequentialTrace (stages cfg profile) initial final)
    (complete : trace.Complete) (w : ConsistencyWitness)
    (checks : CandidateConstraints (.stream trace historyMemoryPlan) w)
    (read : Nat) (observer : SequentialLocatedEvent) (found : trace.locate read=some observer)
    (site : GlobalObservationSite) (member : site∈observer.snapshot.observed.domain.sites)
    (kind : observer.event=observerEvent observer.snapshot.launch site
      (observer.snapshot.observed.observed site.physical)) :
    ¬(w.graph (.stream trace historyMemoryPlan)).toByteGraph.tainted
      (w.graph (.stream trace historyMemoryPlan)).po (w.cause (.stream trace historyMemoryPlan))
      read site.physical := by
  have free:=actual_history_observer_no_race cfg profile valid trace complete w read observer found site member kind
  rintro (⟨other,value,_,race,_⟩ | ⟨other,last,value,lastValue,written,lastWritten,race,_⟩)
  · exact (free other).1 race
  · have same:=actual_history_store_event_unique cfg profile valid trace complete w checks
      other last site.physical value lastValue written lastWritten
    obtain ⟨_,conflict,_,_,_⟩:=race
    exact conflict.1 same

/-- Every actual Observer after the unique writer reads that actual
writer's byte,including Observers in later launches of the common graph. -/
theorem actual_history_observer_value_after_writer (cfg : Config) (profile : MachineProfile)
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
    observer.snapshot.observed.observed site.physical=value := by
  have laws:=actual_history_enabled_memory_laws cfg profile valid trace complete w checks
  have reading:=actual_history_observer_reads cfg profile trace w read observer readFound site member kind
  have untainted:=actual_history_observer_untainted cfg profile valid trace complete w checks
    read observer readFound site member kind
  have cause : w.cause (.stream trace historyMemoryPlan) site.physical write read := by
    rcases lt_or_eq_of_le ordered with earlier | same
    · exact actual_history_earlier_write_cause_to_observer cfg profile valid trace complete w
        write read writer observer writeFound readFound earlier site member kind value written
    · exact actual_history_write_cause_to_own_observer cfg profile trace complete w
        write read writer observer writeFound readFound same site member kind value written
  have latest : ∀ source,(w.graph (.stream trace historyMemoryPlan)).toByteGraph.sourceExists site.physical source →
      source=.event write ∨ w.co site.physical source (.event write) := by
    intro source existsSource
    cases source with
    | initial=>exact Or.inr (laws.coherenceStructure.2.2.2 site.physical write value written)
    | event other=>
      obtain ⟨otherValue,otherWrite⟩:=existsSource
      have same:=actual_history_store_event_unique cfg profile valid trace complete w checks
        other write site.physical otherValue value otherWrite written
      exact Or.inl (congrArg WriteSource.event same)
  exact ByteGraph.observer_value_of_latest (w.graph (.stream trace historyMemoryPlan)).toByteGraph
    (w.graph (.stream trace historyMemoryPlan)).po (w.cause (.stream trace historyMemoryPlan))
    laws.sources laws.values laws.writeBeforeRead read write site.physical
    (observer.snapshot.observed.observed site.physical) value reading untainted written
    (fun otherValue otherWrite=>actual_history_write_payload_unique cfg profile trace w.rf w.co w.sc
      write site.physical otherValue value otherWrite written) cause latest

/-- Before the unique writer's launch,an actual Observer reads the common
incoming image. Equal numerical payloads do not license future rf edges. -/
theorem actual_history_observer_value_before_writer (cfg : Config) (profile : MachineProfile)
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
    observer.snapshot.observed.observed site.physical=
      (w.graph (.stream trace historyMemoryPlan)).toByteGraph.initial site.physical := by
  have laws:=actual_history_enabled_memory_laws cfg profile valid trace complete w checks
  have reading:=actual_history_observer_reads cfg profile trace w read observer readFound site member kind
  have untainted:=actual_history_observer_untainted cfg profile valid trace complete w checks
    read observer readFound site member kind
  obtain ⟨source,existsSource,selected,_⟩:=laws.sources read site.physical ⟨_,reading⟩ untainted
  cases source with
  | initial=>exact (laws.values read site.physical .initial _ reading untainted selected).symm
  | event other=>
    obtain ⟨otherValue,otherWrite⟩:=existsSource
    have same:=actual_history_store_event_unique cfg profile valid trace complete w checks
      other write site.physical otherValue value otherWrite written
    subst other
    exact False.elim (actual_history_prior_observer_rejects_future_source cfg profile valid trace complete w checks
      read write observer writer readFound writeFound later site member kind value written selected)

#print axioms actual_history_observer_untainted
#print axioms actual_history_observer_value_after_writer
#print axioms actual_history_observer_value_before_writer
end MoEPipeline
