import Kernels.AmpereTiledMatmul.GlobalStoreClassificationProof

namespace AmpereTiledMatmul.Verification
open PTX.Model
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

theorem classified_global_store_memory (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (e : ObservedExecution (kernel p profile initial)) (w : ConsistencyWitness)
    (thread : ThreadCoord (geometry p)) (i : Fin 4) (id : Nat)
    (event : Event SymbolicByte) (access : MemoryAccess SymbolicByte)
    (here : (w.graph e).event? id=some event) (classified : GlobalStoreAt p thread i event access) :
    (w.graph e).memory? id=some
      ⟨.gpuThread ((geometry p).threadId thread),.store,⟨.weak,none,.generic⟩,none,some access⟩ := by
  simp [ExecutionGraph.memory?,here,Event.memory?,classified.2.1]

theorem graph_global_writes_overlap_uniform (p : Params) (profile : MachineProfile)
    (initial : InitialMemory) (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat)
    (pre : Pre p initial a b) (e : ObservedExecution (kernel p profile initial))
    (consistent : Consistent e) (complete : e.execution.Complete)
    (w : ConsistencyWitness) (constraints : CandidateConstraints e w)
    (firstId secondId : Nat) (firstOperation secondOperation : MemoryOperation SymbolicByte)
    (firstAccess secondAccess : MemoryAccess SymbolicByte)
    (firstHere : (w.graph e).memory? firstId=some firstOperation)
    (secondHere : (w.graph e).memory? secondId=some secondOperation)
    (firstWritten : firstOperation.write=some firstAccess)
    (secondWritten : secondOperation.write=some secondAccess)
    (firstSpace : firstAccess.footprint.space=.global p.launch.device)
    (secondSpace : secondAccess.footprint.space=.global p.launch.device)
    (overlap : (w.graph e).toByteGraph.virtualOverlap firstId secondId) :
    (w.graph e).toByteGraph.uniformSize firstId secondId := by
  obtain ⟨first,firstEvent,firstSlot,_,firstEventHere,firstClass⟩:=
    graph_global_store_classification p profile initial a b pre e consistent complete w constraints
      firstId firstOperation firstAccess firstHere firstWritten firstSpace
  obtain ⟨second,secondEvent,secondSlot,_,secondEventHere,secondClass⟩:=
    graph_global_store_classification p profile initial a b pre e consistent complete w constraints
      secondId secondOperation secondAccess secondHere secondWritten secondSpace
  have firstMemory:=classified_global_store_memory p profile initial e w first firstSlot firstId firstEvent firstAccess firstEventHere firstClass
  have secondMemory:=classified_global_store_memory p profile initial e w second secondSlot secondId secondEvent secondAccess secondEventHere secondClass
  apply ByteGraph.uniformSize_of_aligned_overlap (w.graph e).toByteGraph firstId secondId _ _ 4 firstMemory secondMemory
    (by simp [MemoryOperation.wellFormed,MemoryAttributes.wellFormed])
    (by simp [MemoryOperation.wellFormed,MemoryAttributes.wellFormed]) _ _ overlap
  · intro access selected
    have same:=store_selected_access_unique ((geometry p).threadId first) firstAccess access selected
    subst access
    exact ⟨firstClass.2.2.1,firstClass.2.2.2⟩
  · intro access selected
    have same:=store_selected_access_unique ((geometry p).threadId second) secondAccess access selected
    subst access
    exact ⟨secondClass.2.2.1,secondClass.2.2.2⟩

theorem graph_global_write_allocation_C (p : Params) (profile : MachineProfile)
    (initial : InitialMemory) (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat)
    (pre : Pre p initial a b) (e : ObservedExecution (kernel p profile initial))
    (consistent : Consistent e) (complete : e.execution.Complete)
    (w : ConsistencyWitness) (constraints : CandidateConstraints e w)
    (id : Nat) (operation : MemoryOperation SymbolicByte) (access : MemoryAccess SymbolicByte)
    (byte : PhysicalByte) (value : SymbolicByte)
    (actual : (w.graph e).memory? id=some operation) (written : operation.write=some access)
    (global : access.footprint.space=.global p.launch.device)
    (physical : access.atPhysical (memory p).layout byte value) : byte.allocation=2 := by
  rcases graph_memory_cases p profile initial e w.rf w.co w.sc id operation actual with
    ⟨thread,event,member,here,memory⟩ | ⟨site,_,observer,_⟩
  · exact consistent_complete_global_writes_only_C p profile initial a b pre e consistent complete w constraints
      thread event operation access byte value member memory written global physical
  · rw [observer] at written;cases written

/-- A real write to C cannot have a shared footprint. This is derived from
the interpreter's write spaces and actual allocation map, not alias denial. -/
theorem graph_write_to_C_is_global (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (e : ObservedExecution (kernel p profile initial)) (w : ConsistencyWitness)
    (id : Nat) (operation : MemoryOperation SymbolicByte) (access : MemoryAccess SymbolicByte)
    (byte : PhysicalByte) (value : SymbolicByte) (output : byte.allocation=2)
    (actual : (w.graph e).memory? id=some operation) (written : operation.write=some access)
    (physical : access.atPhysical (memory p).layout byte value) :
    access.footprint.space=.global p.launch.device := by
  rcases graph_memory_cases p profile initial e w.rf w.co w.sc id operation actual with
    ⟨thread,event,member,here,memory⟩ | ⟨site,_,observer,_⟩
  · have spaces:=run_write_spaces p profile thread (e.execution.oracle thread) (e.execution.steps thread)
      event operation access member memory written
    rcases spaces with global | shared
    · exact global
    · have bound:=shared_access_allocation_ge_four p thread access shared byte value physical
      omega
  · rw [observer] at written;cases written

#print axioms graph_global_writes_overlap_uniform
#print axioms graph_global_write_allocation_C
#print axioms graph_write_to_C_is_global
end AmpereTiledMatmul.Verification
