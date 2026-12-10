import Kernels.MoEPipeline.HistoryRawReadOrderingProof

namespace MoEPipeline
open PTX.Model
variable {initial final : InitialMemory}
set_option autoImplicit false
set_option maxHeartbeats 1000000

/-- A proof-side description of this pipeline's produced-input regions.
This is not an admission condition or a new Kernel Pre. Concrete load
accesses must still discharge this classification and their whole footprint. -/
def ProducedReadRegion (stage allocation : Nat) : Prop :=
  (stage=1 ∧ allocation=2) ∨ (stage=2 ∧ (allocation=7 ∨ allocation=8))

theorem actual_history_producer_before_reader (cfg : Config) (profile : MachineProfile)
    (valid : cfg.Valid) (trace : SequentialTrace (stages cfg profile) initial final)
    (complete : trace.Complete) (w : ConsistencyWitness)
    (readStage write : Nat) (writer : SequentialLocatedEvent) (writeFound : trace.locate write=some writer)
    (byte : PhysicalByte) (value : SymbolicByte)
    (region : ProducedReadRegion readStage byte.allocation)
    (written : (w.graph (.stream trace historyMemoryPlan)).toByteGraph.writes write byte value) :
    writer.stage<readStage := by
  have regions:=actual_history_stage_write_regions cfg profile valid trace complete w.rf w.co w.sc
    write writer writeFound byte value written
  unfold ProducedReadRegion at region
  rcases regions with ⟨_,_⟩ | ⟨_,_⟩ | ⟨_,_⟩ <;> omega

/-- The actual load record and all its represented bytes are checked here.
Only the static produced-region classification is supplied by the caller;
ordering,absence of races and taint are derived on the same common graph. -/
theorem actual_history_produced_read_no_race (cfg : Config) (profile : MachineProfile)
    (valid : cfg.Valid) (trace : SequentialTrace (stages cfg profile) initial final)
    (complete : trace.Complete) (w : ConsistencyWitness)
    (read : Nat) (reader : SequentialLocatedEvent) (readFound : trace.locate read=some reader)
    (program : ∃ point,reader.event.origin=.program point)
    (operation : MemoryOperation SymbolicByte)
    (record : (w.graph (.stream trace historyMemoryPlan)).memory? read=some operation)
    (readonly : operation.write=none)
    (regions : ∀ byte value,(w.graph (.stream trace historyMemoryPlan)).toByteGraph.reads read byte value →
      ProducedReadRegion reader.stage byte.allocation) :
    ∀ other,¬(w.graph (.stream trace historyMemoryPlan)).toByteGraph.dataRace
      (w.graph (.stream trace historyMemoryPlan)).po (w.cause (.stream trace historyMemoryPlan)) read other ∧
      ¬(w.graph (.stream trace historyMemoryPlan)).toByteGraph.dataRace
        (w.graph (.stream trace historyMemoryPlan)).po (w.cause (.stream trace historyMemoryPlan)) other read := by
  apply ByteGraph.readonly_no_race_of_comparable_writes
  · intro byte value written
    obtain ⟨other,otherRecord,access,writing,_⟩:=written
    have same : other=operation := Option.some.inj (otherRecord.symm.trans record)
    subst other
    rw [readonly] at writing
    cases writing
  · intro byte value reading write written actualWrite
    have retained:=actualWrite
    obtain ⟨writerOperation,writerRecord,_⟩:=actualWrite
    change (historyMemoryPlan.graph trace w.rf w.co w.sc).memory? write=some writerOperation at writerRecord
    rw [historyMemoryPlan.graph_memory] at writerRecord
    cases writeFound : trace.locate write with
    | none=>simp [writeFound] at writerRecord
    | some writer=>
      have earlier:=actual_history_producer_before_reader cfg profile valid trace complete w
        reader.stage write writer writeFound byte written (regions byte value reading) retained
      exact Or.inl (actual_history_earlier_write_cause_to_raw_read cfg profile valid trace complete w
        write read writer reader writeFound readFound earlier byte written value retained reading program)

/-- When a concrete produced-input load has been located and its complete
footprint classified,the same original22 witness forces each consumed byte
to equal the actual producer's byte. The expected arithmetic value is not
assumed here. Concrete route/expert loads remain separate caller obligations. -/
theorem actual_history_produced_read_value (cfg : Config) (profile : MachineProfile)
    (valid : cfg.Valid) (trace : SequentialTrace (stages cfg profile) initial final)
    (complete : trace.Complete) (w : ConsistencyWitness)
    (checks : CandidateConstraints (.stream trace historyMemoryPlan) w)
    (read write : Nat) (reader writer : SequentialLocatedEvent)
    (readFound : trace.locate read=some reader) (writeFound : trace.locate write=some writer)
    (program : ∃ point,reader.event.origin=.program point)
    (operation : MemoryOperation SymbolicByte)
    (record : (w.graph (.stream trace historyMemoryPlan)).memory? read=some operation)
    (readonly : operation.write=none)
    (regions : ∀ byte value,(w.graph (.stream trace historyMemoryPlan)).toByteGraph.reads read byte value →
      ProducedReadRegion reader.stage byte.allocation)
    (byte : PhysicalByte) (readValue value : SymbolicByte)
    (reading : (w.graph (.stream trace historyMemoryPlan)).toByteGraph.reads read byte readValue)
    (written : (w.graph (.stream trace historyMemoryPlan)).toByteGraph.writes write byte value) :
    readValue=value := by
  have laws:=actual_history_enabled_memory_laws cfg profile valid trace complete w checks
  have free:=actual_history_produced_read_no_race cfg profile valid trace complete w
    read reader readFound program operation record readonly regions
  have untainted : ¬(w.graph (.stream trace historyMemoryPlan)).toByteGraph.tainted
      (w.graph (.stream trace historyMemoryPlan)).po (w.cause (.stream trace historyMemoryPlan)) read byte := by
    rintro (⟨other,otherValue,_,race,_⟩ | ⟨first,last,firstValue,lastValue,firstWrite,lastWrite,race,_⟩)
    · exact (free other).1 race
    · have same:=actual_history_store_event_unique cfg profile valid trace complete w checks
        first last byte firstValue lastValue firstWrite lastWrite
      obtain ⟨_,conflict,_,_,_⟩:=race
      exact conflict.1 same
  have earlier:=actual_history_producer_before_reader cfg profile valid trace complete w
    reader.stage write writer writeFound byte value (regions byte readValue reading) written
  have cause:=actual_history_earlier_write_cause_to_raw_read cfg profile valid trace complete w
    write read writer reader writeFound readFound earlier byte value readValue written reading program
  have latest : ∀ source,(w.graph (.stream trace historyMemoryPlan)).toByteGraph.sourceExists byte source →
      source=.event write ∨ w.co byte source (.event write) := by
    intro source existsSource
    cases source with
    | initial=>exact Or.inr (laws.coherenceStructure.2.2.2 byte write value written)
    | event other=>
      obtain ⟨otherValue,otherWrite⟩:=existsSource
      have same:=actual_history_store_event_unique cfg profile valid trace complete w checks
        other write byte otherValue value otherWrite written
      exact Or.inl (congrArg WriteSource.event same)
  exact ByteGraph.observer_value_of_latest (w.graph (.stream trace historyMemoryPlan)).toByteGraph
    (w.graph (.stream trace historyMemoryPlan)).po (w.cause (.stream trace historyMemoryPlan))
    laws.sources laws.values laws.writeBeforeRead read write byte readValue value reading untainted written
    (fun otherValue otherWrite=>actual_history_write_payload_unique cfg profile trace w.rf w.co w.sc
      write byte otherValue value otherWrite written) cause latest

#print axioms actual_history_producer_before_reader
#print axioms actual_history_produced_read_no_race
#print axioms actual_history_produced_read_value
end MoEPipeline
