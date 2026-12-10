import Common.Proof.Execution.Memory.ScalarMemoryGraphRules

namespace PTX.Model.ScalarMemoryRegime
set_option autoImplicit false

/-- A real scalar store whose program point names this logical thread comes
from this thread's actual executed event list. Observer events cannot supply
the write facet. No memory-value or consistency assumption is required. -/
theorem store_event_thread_member (K : KernelLaunch) (context : GraphContext K)
    (e : ObservedExecution K)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (thread : ThreadCoord K.geometry) (id : Nat) (event : Event SymbolicByte) (point : ProgramPoint)
    (operation : MemoryOperation SymbolicByte) (access : MemoryAccess SymbolicByte)
    (found : (e.toGraph rf co sc).event? id=some event)
    (origin : event.origin=.program point) (owner : point.thread=K.geometry.threadId thread)
    (record : event.memory?=some operation) (writing : operation.write=some access) :
    event∈e.execution.threadEvents thread := by
  have memory : (e.toGraph rf co sc).memory? id=some operation := by
    rw [ExecutionGraph.memory?,found]
    exact record
  rcases graph_memory_cases K context e rf co sc id operation memory with
      ⟨sourceThread,sourceEvent,member,sourceFound,sourceMemory⟩ | ⟨site,_,rfl,_⟩
  · have sameEvent : event=sourceEvent := Option.some.inj (found.symm.trans sourceFound)
    subst sourceEvent
    obtain ⟨_,_,sourcePoint,sourceOrigin,sourceOwner,_⟩:=raw_memory_facts K context e sourceThread event operation member record
    have samePoint : sourcePoint=point := EventOrigin.program.inj (sourceOrigin.symm.trans origin)
    have sameThread:=K.geometry.threadId_injective
      (sourceOwner.symm.trans ((congrArg ProgramPoint.thread samePoint).trans owner))
    subst sourceThread
    exact member
  · cases writing

#print axioms store_event_thread_member
end PTX.Model.ScalarMemoryRegime
