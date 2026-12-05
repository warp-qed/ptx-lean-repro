import Kernels.HopperMatmul.WeakWriteOutputProof
import Common.PTX.ComponentConsistency
namespace HopperMatmul
open PTX.Model
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768

/-- Synthetic observations are read-only; both boundaries are nonmemory.
Thus every write in a completed observed source run is an actual weak write.
This holds for arbitrary ordinary data/descriptor answers and any witness. -/
theorem observed_write_is_weak (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (e : ObservedExecution (kernel p profile initial)) (complete : e.execution.Complete)
    (event : Event SymbolicByte) (operation : MemoryOperation SymbolicByte)
    (access : MemoryAccess SymbolicByte) (member : event∈e.events)
    (eventMemory : event.memory?=some operation) (write : operation.write=some access) :
    operation.attributes.semantics=.weak:=by
  simp only [ObservedExecution.events,List.mem_append,List.mem_singleton] at member
  rcases member with ((start | raw) | finish) | observer
  · subst event;cases eventMemory
  · obtain ⟨thread,member⟩:=(e.execution.event_mem event).mp raw
    have property:=complete_thread_weak_writes p profile thread (e.execution.oracle thread)
      (e.execution.steps thread) (complete thread)
    exact property event operation access member eventMemory write
  · subst event;cases eventMemory
  · obtain ⟨site,siteHere,eventEq⟩:=List.mem_map.mp observer
    subst event
    cases eventMemory
    cases write

theorem graph_no_strong_write (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (e : ObservedExecution (kernel p profile initial)) (complete : e.execution.Complete)
    (w : ConsistencyWitness) (id : Nat) : ¬(w.graph e).strongWrite id:=by
  rintro ⟨event,here,operation,access,scope,eventMemory,write,scopePresent⟩
  have member : event∈e.events:=List.mem_iff_getElem?.mpr ⟨id,here⟩
  have weak:=observed_write_is_weak p profile initial e complete event operation access member eventMemory write
  simp only [MemoryAttributes.effectiveScope,weak] at scopePresent
  cases scopePresent

theorem graph_no_ordinary_release_pattern (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (e : ObservedExecution (kernel p profile initial)) (complete : e.execution.Complete)
    (w : ConsistencyWitness) (first write : Nat) :
    ¬(w.graph e).ordinaryReleasePattern first write:=by
  intro pattern
  have noStrong:=graph_no_strong_write p profile initial e complete w write
  rcases pattern with ⟨_,strong,_⟩ | ⟨_,strong,_⟩ <;> exact noStrong strong

theorem graph_no_async_release_pattern (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (e : ObservedExecution (kernel p profile initial)) (complete : e.execution.Complete)
    (w : ConsistencyWitness) (first write : Nat) :
    ¬(w.graph e).asyncReleasePattern first write:=by
  rintro ⟨issue,event,effect,strong,rest⟩
  exact graph_no_strong_write p profile initial e complete w write strong

theorem graph_no_acquire_release_sw (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (e : ObservedExecution (kernel p profile initial)) (complete : e.execution.Complete)
    (w : ConsistencyWitness) (first last : Nat) : ¬(w.graph e).acquireReleaseSW first last:=by
  rintro ⟨write,read,release,rest⟩
  exact graph_no_ordinary_release_pattern p profile initial e complete w first write release

theorem graph_no_copy_aware_acquire_release_sw (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (e : ObservedExecution (kernel p profile initial)) (complete : e.execution.Complete)
    (w : ConsistencyWitness) (first last : Nat) :
    ¬(w.graph e).copyAwareAcquireReleaseSW w.mbarriers first last:=by
  rintro ⟨write,read,release,rest⟩
  rcases release with ordinary | asynchronous
  · exact graph_no_ordinary_release_pattern p profile initial e complete w first write ordinary
  · exact graph_no_async_release_pattern p profile initial e complete w first write asynchronous

#print axioms observed_write_is_weak
#print axioms graph_no_strong_write
#print axioms graph_no_ordinary_release_pattern
#print axioms graph_no_async_release_pattern
#print axioms graph_no_acquire_release_sw
#print axioms graph_no_copy_aware_acquire_release_sw
end HopperMatmul
