import Kernels.HopperMatmulParam.SourceEventFormsUnusedProof
import Common.Proof.Relations.BaseCausalityPathRules
namespace HopperMatmulParam
open PTX.Model
set_option maxHeartbeats 8000000
set_option maxRecDepth 32768

theorem graph_source_write_is_weak
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (e : ObservedExecution (kernel p profile initial)) (complete : e.execution.Complete)
    (w : ConsistencyWitness)
    (id : Nat) (event : Event SymbolicByte) (operation : MemoryOperation SymbolicByte)
    (access : MemoryAccess SymbolicByte)
    (here : (w.graph e).event? id = some event)
    (memoryHere : event.memory? = some operation) (write : operation.write = some access) :
    operation.attributes.semantics = .weak := by
  have forms := graph_source_event_form p profile initial a b pre e complete w id event here
  have kind : event.kind = .memory operation := by
    cases kind : event.kind <;> simp_all [Event.memory?]
  have alternatives : operation.write = none ∨ operation.attributes.semantics = .weak := by
    simpa only [SourceEventForm,kind] using forms
  rcases alternatives with absent | weak
  · rw [absent] at write
    cases write
  · exact weak

theorem graph_source_no_strong_write
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (e : ObservedExecution (kernel p profile initial)) (complete : e.execution.Complete)
    (w : ConsistencyWitness)
    (id : Nat) : ¬ (w.graph e).strongWrite id := by
  rintro ⟨event,here,operation,access,scope,memoryHere,write,scopeEq⟩
  have weak := graph_source_write_is_weak p profile initial a b pre e complete w
    id event operation access here memoryHere write
  simp [MemoryAttributes.effectiveScope,weak] at scopeEq

theorem graph_source_no_ordinary_release_pattern
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (e : ObservedExecution (kernel p profile initial)) (complete : e.execution.Complete)
    (w : ConsistencyWitness)
    (first write : Nat) : ¬ (w.graph e).ordinaryReleasePattern first write := by
  rintro (⟨equal,strong,rest⟩ | ⟨before,strong,rest⟩)
  all_goals exact graph_source_no_strong_write p profile initial a b pre e complete w write strong

theorem graph_source_no_async_release_pattern
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (e : ObservedExecution (kernel p profile initial)) (complete : e.execution.Complete)
    (w : ConsistencyWitness)
    (first write : Nat) : ¬ (w.graph e).asyncReleasePattern first write := by
  rintro ⟨issue,event,effect,strong,rest⟩
  exact graph_source_no_strong_write p profile initial a b pre e complete w write strong

theorem graph_source_no_ordinary_acquire_release
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (e : ObservedExecution (kernel p profile initial)) (complete : e.execution.Complete)
    (w : ConsistencyWitness)
    (first last : Nat) : ¬ (w.graph e).acquireReleaseSW first last := by
  rintro ⟨write,read,release,rest⟩
  exact graph_source_no_ordinary_release_pattern p profile initial a b pre e complete w first write release

theorem graph_source_no_copy_acquire_release
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (e : ObservedExecution (kernel p profile initial)) (complete : e.execution.Complete)
    (w : ConsistencyWitness)
    (matching : MBarrierMatching) (first last : Nat) :
    ¬ (w.graph e).copyAwareAcquireReleaseSW matching first last := by
  rintro ⟨write,read,release,rest⟩
  rcases release with ordinary | asynchronous
  · exact graph_source_no_ordinary_release_pattern p profile initial a b pre e complete w first write ordinary
  · exact graph_source_no_async_release_pattern p profile initial a b pre e complete w first write asynchronous

theorem graph_source_no_copy_read_write_order
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (e : ObservedExecution (kernel p profile initial)) (complete : e.execution.Complete)
    (w : ConsistencyWitness)
    (first last : Nat) : ¬ (w.graph e).copyReadWriteOrder first last := by
  rintro ⟨issue,point,record,readOperation,writeOperation,found,completion,rest⟩
  have forms := graph_source_async_completion p profile initial a b pre e complete w issue point record found
  rcases forms with bulk | wgmma | ⟨barrier,bytes,mbarrier⟩ <;> simp_all

#print axioms graph_source_write_is_weak
#print axioms graph_source_no_strong_write
#print axioms graph_source_no_copy_acquire_release
#print axioms graph_source_no_copy_read_write_order
end HopperMatmulParam
