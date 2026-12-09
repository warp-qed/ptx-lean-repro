import Common.Proof.Correspondence.OrdinaryRaceCorrespondence
import Kernels.TwoThreadAdd.Proof

namespace TwoThreadAdd.Unified.RaceCorrespondence
open PTX.Model
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

/-- Arbitrary COMPLETE executions,not just the constructed nonvacuity witness.
The event inventory is extracted from the original common run. No Pre or
Consistent premise is needed for absence of proxy/async switching. -/
theorem complete_graph_plain (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (execution : ObservedExecution (kernel p profile initial))
    (complete : execution.execution.Complete)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat) :
    (execution.toGraph rf co sc).PlainEvents := by
  intro id event found
  have member : event∈execution.events:=List.mem_of_getElem? found
  simp only [ObservedExecution.events,List.mem_append,List.mem_singleton] at member
  rcases member with ((start | raw) | finish) | observation
  · subst event;simp [PlainEvent]
  · obtain ⟨tc,inside⟩:=(execution.execution.event_mem event).mp raw
    change ThreadCoord geometry at tc
    rw [coord_normal_form tc] at inside
    obtain ⟨data,_,_,_,_,normal⟩:=complete_run_normal_form p profile tc.localThread.x
      (execution.execution.oracle (coord tc.localThread.x))
      (execution.execution.steps (coord tc.localThread.x)) (complete (coord tc.localThread.x))
    change event∈(MachineState.run program geometry (coord tc.localThread.x) profile (memory p)
      (execution.execution.oracle (coord tc.localThread.x))
      (execution.execution.steps (coord tc.localThread.x))).events at inside
    rw [normal] at inside
    change event∈data.events (show Tid from tc.localThread.x) at inside
    simp only [ThreadData.events,List.mem_cons,List.not_mem_nil,or_false] at inside
    rcases inside with start | a | b | c | readA | readB | writeC | exited
    all_goals subst event
    all_goals simp [PlainEvent,parameterEvent,dataEvent]
  · subst event;simp [PlainEvent]
  · obtain ⟨site,_,same⟩:=List.mem_map.mp observation
    subst event
    simp [PlainEvent,observerEvent]

theorem complete_graph_generic (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (execution : ObservedExecution (kernel p profile initial))
    (complete : execution.execution.Complete)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (id : Nat) (operation : MemoryOperation SymbolicByte)
    (found : (execution.toGraph rf co sc).memory? id=some operation) :
    operation.attributes.proxy=.generic := by
  rcases complete_event_memory_cases p profile initial execution complete rf co sc id operation found with
    ⟨thread,slot,value,same⟩ | ⟨thread,data,_,alternatives⟩ | ⟨site,_,same,_⟩
  · subst operation;rfl
  · rcases alternatives with ⟨same,_⟩ | ⟨same,_⟩ | ⟨same,_⟩
    all_goals subst operation;rfl
  · subst operation;rfl

/-- The operation/byte taint comparison now closes on every actual completed
TwoThreadAdd graph and every relation/matching witness. It does not change
the Kernel correctness proof or claim the unrestricted ranged-proxy case. -/
theorem complete_taint_correspondence (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (execution : ObservedExecution (kernel p profile initial))
    (complete : execution.execution.Complete) (witness : ConsistencyWitness)
    (read : Nat) (byte : PhysicalByte) :
    (witness.graph execution).toByteGraph.tainted (witness.graph execution).po
      (witness.cause execution) read byte ↔
    (witness.graph execution).toByteGraph.OperationTaintSpecification (witness.graph execution).po
      (witness.cause execution) read byte := by
  have plain:=complete_graph_plain p profile initial execution complete witness.rf witness.co witness.sc
  apply witness.tainted_iff_operation_taint_without_switches execution
  · exact ExecutionGraph.PlainEvents.no_mbarrier _ plain
  · exact ExecutionGraph.PlainEvents.no_asyncWait _ plain
  · exact fun id event fence found=>ExecutionGraph.PlainEvents.no_proxy_kind _ plain id event fence found
  · exact complete_graph_generic p profile initial execution complete witness.rf witness.co witness.sc

#print axioms complete_graph_plain
#print axioms complete_taint_correspondence
end TwoThreadAdd.Unified.RaceCorrespondence
