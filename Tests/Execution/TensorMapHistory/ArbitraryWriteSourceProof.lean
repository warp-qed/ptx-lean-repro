import Tests.Execution.TensorMapHistory.ProducerMemorySourceProof
import Tests.Execution.TensorMapHistory.ConsumerMemorySourceProof
import Tests.Execution.TensorMapHistory.HistoryProof
import Common.Proof.Execution.State.ObservedWriteSourceRules
import Common.PTX.MemoryModel.Consistency
namespace PTX.Model.Tests.TensorMapHistory
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

/-- Writes in ANY complete two-stage trace are confined to the producer's
actual128B descriptor update or the consumer's CTA shared tile. This uses
neither the chosen witness history nor its proposed Observer output. -/
theorem complete_trace_write_source (profile : MachineProfile)
    {incoming final : InitialMemory}
    (trace : SequentialTrace [producerStage profile,consumerStage profile] incoming final)
    (complete : trace.Complete) (event : Event SymbolicByte)
    (operation : MemoryOperation SymbolicByte) (access : MemoryAccess SymbolicByte)
    (member : event∈trace.events) (memoryEvent : event.memory?=some operation)
    (writing : operation.write=some access) :
    (∃ old,event=⟨.program ⟨thread 0,3,1,1⟩,.memory ((replacement old).writeOperation (thread 0))⟩ ∧
      access=descriptorAccess {old with base:=1024}) ∨
      access.footprint.space=.shared (thread 1).cta := by
  cases trace with
  | cons producer tail=>
    rcases complete with ⟨producerComplete,tailComplete⟩
    rw [SequentialTrace.events_cons] at member
    rcases List.mem_append.mp member with fromProducer | later
    · have actual:=producer.write_event_in_execution event operation access fromProducer memoryEvent writing
      obtain ⟨old,_,source,footprint⟩:=completed_producer_write_source profile _
        producer.execution producerComplete event operation access actual memoryEvent writing
      exact Or.inl ⟨old,source,footprint⟩
    · cases tail with
      | cons consumer remaining=>
        rcases tailComplete with ⟨consumerComplete,_⟩
        cases remaining
        rw [SequentialTrace.events_cons,SequentialTrace.events_nil,List.append_nil] at later
        have actual:=consumer.write_event_in_execution event operation access later memoryEvent writing
        exact Or.inr (completed_consumer_write_source profile _ consumer.execution consumerComplete
          event operation access actual memoryEvent writing).1

/-- In particular,no arbitrary Oracle/poll count can add a global tensor
write. A global write is the actual producer update of the fixed object. -/
theorem complete_trace_global_write_source (profile : MachineProfile)
    {incoming final : InitialMemory}
    (trace : SequentialTrace [producerStage profile,consumerStage profile] incoming final)
    (complete : trace.Complete) (event : Event SymbolicByte)
    (operation : MemoryOperation SymbolicByte) (access : MemoryAccess SymbolicByte)
    (member : event∈trace.events) (memoryEvent : event.memory?=some operation)
    (writing : operation.write=some access) (device : Nat)
    (globalAccess : access.footprint.space=.global device) :
    ∃ old,event=⟨.program ⟨thread 0,3,1,1⟩,.memory ((replacement old).writeOperation (thread 0))⟩ ∧
      access=descriptorAccess {old with base:=1024} := by
  rcases complete_trace_write_source profile trace complete event operation access member memoryEvent writing with
    actual | shared
  · exact actual
  · rw [globalAccess] at shared
    cases shared

#print axioms complete_trace_write_source
#print axioms complete_trace_global_write_source
/-- The inventory is read from the SAME actual unified stream graph for an
arbitrary allocation plan and witness. All rf/co/protocol choices stay free. -/
theorem complete_stream_global_write_source (profile : MachineProfile)
    {incoming final : InitialMemory}
    (trace : SequentialTrace [producerStage profile,consumerStage profile] incoming final)
    (complete : trace.Complete) (plan : SequentialMemoryPlan) (witness : ConsistencyWitness)
    (id : Nat) (operation : MemoryOperation SymbolicByte) (access : MemoryAccess SymbolicByte)
    (memoryEvent : (witness.graph (.stream trace plan)).memory? id=some operation)
    (writing : operation.write=some access) (device : Nat)
    (globalAccess : access.footprint.space=.global device) :
    ∃ old,(witness.graph (.stream trace plan)).event? id=
      some ⟨.program ⟨thread 0,3,1,1⟩,.memory ((replacement old).writeOperation (thread 0))⟩ ∧
      access=descriptorAccess {old with base:=1024} := by
  change (trace.events[id]?).bind Event.memory?=some operation at memoryEvent
  obtain ⟨event,lookup,kind⟩:=Option.bind_eq_some_iff.mp memoryEvent
  obtain ⟨bound,atIndex⟩:=List.getElem?_eq_some_iff.mp lookup
  have member : event∈trace.events:=by rw [←atIndex];exact List.getElem_mem bound
  obtain ⟨old,actual,footprint⟩:=complete_trace_global_write_source profile trace complete
    event operation access member kind writing device globalAccess
  exact ⟨old,by change trace.events[id]?=_;rw [lookup,actual],footprint⟩

/-- One accepted witness,all global write events,and the original22 fields.
This source fact is unconditional on noMixed,taint,Oracle values or observed output;
it is a dependency for freshness,not a freshness theorem by itself. -/
theorem consistent_stream_global_write_inventory (profile : MachineProfile)
    {incoming final : InitialMemory}
    (trace : SequentialTrace [producerStage profile,consumerStage profile] incoming final)
    (complete : trace.Complete) (plan : SequentialMemoryPlan)
    (consistent : Consistent (.stream trace plan)) :
    ∃ witness,CandidateConstraints (.stream trace plan) witness ∧
      ∀ id operation access,(witness.graph (.stream trace plan)).memory? id=some operation →
        operation.write=some access → ∀ device,access.footprint.space=.global device →
        ∃ old,(witness.graph (.stream trace plan)).event? id=
          some ⟨.program ⟨thread 0,3,1,1⟩,.memory ((replacement old).writeOperation (thread 0))⟩ ∧
          access=descriptorAccess {old with base:=1024} := by
  obtain ⟨witness,constraints⟩:=consistent.2
  exact ⟨witness,constraints,fun id operation access memoryEvent writing device globalAccess=>
    complete_stream_global_write_source profile trace complete plan witness
      id operation access memoryEvent writing device globalAccess⟩

#print axioms complete_stream_global_write_source
#print axioms consistent_stream_global_write_inventory
/-- The actual updater exists at its real historical index in EVERY
complete trace,independently of consumer polling and all Observer payloads. -/
theorem complete_trace_update_at_five (profile : MachineProfile)
    {incoming final : InitialMemory}
    (trace : SequentialTrace [producerStage profile,consumerStage profile] incoming final)
    (complete : trace.Complete) :
    ∃ old,trace.events[5]?=
      some ⟨.program ⟨thread 0,3,1,1⟩,.memory ((replacement old).writeOperation (thread 0))⟩ := by
  cases trace with
  | cons producer tail=>
    obtain ⟨old,_,_,same⟩:=completed_producer_candidate_source profile _ producer.execution complete.1
    have normal : producer.execution.events=(producerReleased old).events++
        [⟨.program ⟨thread 0,5,0,0⟩,.threadExit⟩] :=
      same.trans (producer_unknown_candidate_events profile _ old)
    have actual : producer.events[5]?=
        some ⟨.program ⟨thread 0,3,1,1⟩,.memory ((replacement old).writeOperation (thread 0))⟩ := by
      change ([_]++producer.execution.events++[_]++producer.observerEvents)[5]?=_
      rw [normal]
      rfl
    have bound:= (List.getElem?_eq_some_iff.mp actual).1
    exact ⟨old,by simpa only [SequentialTrace.events_cons,List.getElem?_append,ite_eq_left bound] using actual⟩

/-- All global writes in the SAME accepted arbitrary history are event5.
Uniqueness is derived from actual program points,not a chosen rf/co source
or an assumed single-writer schedule. The unknown old object stays unknown. -/
theorem accepted_stream_global_write_is_five (profile : MachineProfile)
    {incoming final : InitialMemory}
    (trace : SequentialTrace [producerStage profile,consumerStage profile] incoming final)
    (complete : trace.Complete) (plan : SequentialMemoryPlan) (witness : ConsistencyWitness)
    (constraints : CandidateConstraints (.stream trace plan) witness)
    (id : Nat) (operation : MemoryOperation SymbolicByte) (access : MemoryAccess SymbolicByte)
    (memoryEvent : (witness.graph (.stream trace plan)).memory? id=some operation)
    (writing : operation.write=some access) (device : Nat)
    (globalAccess : access.footprint.space=.global device) : id=5 := by
  obtain ⟨old,actual,_⟩:=complete_stream_global_write_source profile trace complete plan witness
    id operation access memoryEvent writing device globalAccess
  obtain ⟨initialOld,atFive⟩:=complete_trace_update_at_five profile trace complete
  have first : (witness.graph (.stream trace plan)).programPoint id=some ⟨thread 0,3,1,1⟩ := by
    simp only [ExecutionGraph.programPoint,actual,Option.bind_some,Event.programPoint,EventOrigin.programPoint]
  have last : (witness.graph (.stream trace plan)).programPoint 5=some ⟨thread 0,3,1,1⟩ := by
    change (trace.events[5]?).bind Event.programPoint=_
    rw [atFive]
    rfl
  exact constraints.programPoints id 5 ⟨thread 0,3,1,1⟩ first last

#print axioms complete_trace_update_at_five
#print axioms accepted_stream_global_write_is_five
end PTX.Model.Tests.TensorMapHistory
