import Kernels.AmpereTiledMatmul.SharedCopyLayoutProof

namespace AmpereTiledMatmul.Verification
open PTX.Model
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

theorem classified_copy_memory (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (e : ObservedExecution (kernel p profile initial)) (w : ConsistencyWitness)
    (thread : ThreadCoord (geometry p)) (isB : Bool) (instruction id : Nat)
    (event : Event SymbolicByte) (access : MemoryAccess SymbolicByte)
    (here : (w.graph e).event? id=some event)
    (classified : SharedCopyWriteAt p thread isB instruction event access) :
    (w.graph e).memory? id=some
      ⟨.gpuThread ((geometry p).threadId thread),.store,⟨.weak,none,.generic⟩,none,some access⟩ := by
  simp [ExecutionGraph.memory?,here,Event.memory?,classified.2.1]

theorem store_selected_access_unique (issuer : ThreadId)
    (original selected : MemoryAccess SymbolicByte)
    (selection : (MemoryOperation.mk (.gpuThread issuer) .store ⟨.weak,none,.generic⟩ none (some original)).read=some selected ∨
      (MemoryOperation.mk (.gpuThread issuer) .store ⟨.weak,none,.generic⟩ none (some original)).write=some selected) :
    selected=original := by
  rcases selection with impossible | same
  · cases impossible
  · exact (Option.some.inj same).symm

theorem classified_same_copy_kind_uniform (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (e : ObservedExecution (kernel p profile initial)) (w : ConsistencyWitness)
    (first second : ThreadCoord (geometry p)) (hw : p.warps≤32) (isB : Bool)
    (firstInstruction secondInstruction firstId secondId : Nat)
    (firstEvent secondEvent : Event SymbolicByte) (firstAccess secondAccess : MemoryAccess SymbolicByte)
    (firstHere : (w.graph e).event? firstId=some firstEvent)
    (secondHere : (w.graph e).event? secondId=some secondEvent)
    (firstClass : SharedCopyWriteAt p first isB firstInstruction firstEvent firstAccess)
    (secondClass : SharedCopyWriteAt p second isB secondInstruction secondEvent secondAccess)
    (overlap : (w.graph e).toByteGraph.virtualOverlap firstId secondId) :
    (w.graph e).toByteGraph.uniformSize firstId secondId := by
  have firstMemory:=classified_copy_memory p profile initial e w first isB firstInstruction firstId firstEvent firstAccess firstHere firstClass
  have secondMemory:=classified_copy_memory p profile initial e w second isB secondInstruction secondId secondEvent secondAccess secondHere secondClass
  apply ByteGraph.uniformSize_of_aligned_overlap (w.graph e).toByteGraph firstId secondId _ _
    (if isB then 8 else 16) firstMemory secondMemory
    (by simp [MemoryOperation.wellFormed,MemoryAttributes.wellFormed])
    (by simp [MemoryOperation.wellFormed,MemoryAttributes.wellFormed]) _ _ overlap
  · intro access selected
    have same:=store_selected_access_unique ((geometry p).threadId first) firstAccess access selected
    subst access
    exact ⟨firstClass.2.2.2.1,by
      simpa only [firstClass.2.2.2.1] using classified_copy_aligned p first hw isB firstInstruction firstEvent firstAccess firstClass⟩
  · intro access selected
    have same:=store_selected_access_unique ((geometry p).threadId second) secondAccess access selected
    subst access
    exact ⟨secondClass.2.2.2.1,by
      simpa only [secondClass.2.2.2.1] using classified_copy_aligned p second hw isB secondInstruction secondEvent secondAccess secondClass⟩

theorem classified_A_B_no_virtual_overlap (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (e : ObservedExecution (kernel p profile initial)) (w : ConsistencyWitness)
    (first second : ThreadCoord (geometry p)) (hw : p.warps≤32)
    (firstInstruction secondInstruction firstId secondId : Nat)
    (firstEvent secondEvent : Event SymbolicByte) (firstAccess secondAccess : MemoryAccess SymbolicByte)
    (firstHere : (w.graph e).event? firstId=some firstEvent)
    (secondHere : (w.graph e).event? secondId=some secondEvent)
    (firstClass : SharedCopyWriteAt p first false firstInstruction firstEvent firstAccess)
    (secondClass : SharedCopyWriteAt p second true secondInstruction secondEvent secondAccess) :
    ¬(w.graph e).toByteGraph.virtualOverlap firstId secondId := by
  intro overlap
  obtain ⟨firstOperation,secondOperation,left,right,firstMemory,secondMemory,leftSelected,rightSelected,overlap⟩:=overlap
  have firstActual:=classified_copy_memory p profile initial e w first false firstInstruction firstId firstEvent firstAccess firstHere firstClass
  have secondActual:=classified_copy_memory p profile initial e w second true secondInstruction secondId secondEvent secondAccess secondHere secondClass
  have firstEq:=Option.some.inj (firstMemory.symm.trans firstActual)
  have secondEq:=Option.some.inj (secondMemory.symm.trans secondActual)
  rw [firstEq] at leftSelected
  rw [secondEq] at rightSelected
  have leftEq:=store_selected_access_unique ((geometry p).threadId first) firstAccess left leftSelected
  have rightEq:=store_selected_access_unique ((geometry p).threadId second) secondAccess right rightSelected
  rw [leftEq,rightEq] at overlap
  exact classified_A_B_copy_no_overlap p first second hw firstInstruction secondInstruction
    firstEvent secondEvent firstAccess secondAccess firstClass secondClass overlap

#print axioms classified_same_copy_kind_uniform
#print axioms classified_A_B_no_virtual_overlap
end AmpereTiledMatmul.Verification
