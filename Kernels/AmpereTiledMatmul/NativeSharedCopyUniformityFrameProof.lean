import Kernels.AmpereTiledMatmul.NativeGraphSharedWriteSourceProof
import Kernels.AmpereTiledMatmul.SharedCopyUniformityProof
import Kernels.AmpereTiledMatmul.SharedWriteUniformityProof

namespace AmpereTiledMatmul.NativeFrame
open PTX.Model Verification
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

/-- Pure source-layout facts stated for the actual graph, independent of
any original-layout consistency certificate. -/
theorem classified_copy_memory (p : Params) (g : ExecutionGraph SymbolicByte)
    (thread : ThreadCoord (geometry p)) (isB : Bool) (instruction id : Nat)
    (event : Event SymbolicByte) (access : MemoryAccess SymbolicByte)
    (here : g.event? id=some event)
    (classified : SharedCopyWriteAt p thread isB instruction event access) :
    g.memory? id=some
      ⟨.gpuThread ((geometry p).threadId thread),.store,⟨.weak,none,.generic⟩,none,some access⟩ := by
  simp [ExecutionGraph.memory?,here,Event.memory?,classified.2.1]

theorem classified_same_copy_kind_uniform (p : Params) (g : ExecutionGraph SymbolicByte)
    (first second : ThreadCoord (geometry p)) (hw : p.warps≤32) (isB : Bool)
    (firstInstruction secondInstruction firstId secondId : Nat)
    (firstEvent secondEvent : Event SymbolicByte) (firstAccess secondAccess : MemoryAccess SymbolicByte)
    (firstHere : g.event? firstId=some firstEvent)
    (secondHere : g.event? secondId=some secondEvent)
    (firstClass : SharedCopyWriteAt p first isB firstInstruction firstEvent firstAccess)
    (secondClass : SharedCopyWriteAt p second isB secondInstruction secondEvent secondAccess)
    (overlap : g.toByteGraph.virtualOverlap firstId secondId) :
    g.toByteGraph.uniformSize firstId secondId := by
  have firstMemory:=classified_copy_memory p g first isB firstInstruction firstId firstEvent firstAccess firstHere firstClass
  have secondMemory:=classified_copy_memory p g second isB secondInstruction secondId secondEvent secondAccess secondHere secondClass
  apply ByteGraph.uniformSize_of_aligned_overlap g.toByteGraph firstId secondId _ _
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

theorem classified_A_B_no_virtual_overlap (p : Params) (g : ExecutionGraph SymbolicByte)
    (first second : ThreadCoord (geometry p)) (hw : p.warps≤32)
    (firstInstruction secondInstruction firstId secondId : Nat)
    (firstEvent secondEvent : Event SymbolicByte) (firstAccess secondAccess : MemoryAccess SymbolicByte)
    (firstHere : g.event? firstId=some firstEvent)
    (secondHere : g.event? secondId=some secondEvent)
    (firstClass : SharedCopyWriteAt p first false firstInstruction firstEvent firstAccess)
    (secondClass : SharedCopyWriteAt p second true secondInstruction secondEvent secondAccess) :
    ¬g.toByteGraph.virtualOverlap firstId secondId := by
  intro overlap
  obtain ⟨firstOperation,secondOperation,left,right,firstMemory,secondMemory,leftSelected,rightSelected,overlap⟩:=overlap
  have firstActual:=classified_copy_memory p g first false firstInstruction firstId firstEvent firstAccess firstHere firstClass
  have secondActual:=classified_copy_memory p g second true secondInstruction secondId secondEvent secondAccess secondHere secondClass
  have firstEq:=Option.some.inj (firstMemory.symm.trans firstActual)
  have secondEq:=Option.some.inj (secondMemory.symm.trans secondActual)
  rw [firstEq] at leftSelected
  rw [secondEq] at rightSelected
  have leftEq:=store_selected_access_unique ((geometry p).threadId first) firstAccess left leftSelected
  have rightEq:=store_selected_access_unique ((geometry p).threadId second) secondAccess right rightSelected
  rw [leftEq,rightEq] at overlap
  exact classified_A_B_copy_no_overlap p first second hw firstInstruction secondInstruction
    firstEvent secondEvent firstAccess secondAccess firstClass secondClass overlap

theorem graph_shared_writes_overlap_uniform (p : Params) (profile : MachineProfile)
    (initial : InitialMemory) (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat)
    (pre : Pre p initial a b)
    (larger : MemoryEnvironment) (extension : Source.NativeMemoryExtends (memory p) larger)
    (e : ObservedExecution (extendedKernel p profile initial larger)) (complete : e.execution.Complete)
    (w : ConsistencyWitness) (constraints : CandidateConstraints e w)
    (firstId secondId : Nat) (firstOperation secondOperation : MemoryOperation SymbolicByte)
    (firstAccess secondAccess : MemoryAccess SymbolicByte) (cta : CTAId)
    (firstHere : (w.graph e).memory? firstId=some firstOperation)
    (secondHere : (w.graph e).memory? secondId=some secondOperation)
    (firstWritten : firstOperation.write=some firstAccess)
    (secondWritten : secondOperation.write=some secondAccess)
    (firstSpace : firstAccess.footprint.space=.shared cta)
    (secondSpace : secondAccess.footprint.space=.shared cta)
    (overlap : (w.graph e).toByteGraph.virtualOverlap firstId secondId) :
    (w.graph e).toByteGraph.uniformSize firstId secondId := by
  obtain ⟨first,firstEvent,firstSlice,_,_,_,firstEventHere,firstClass⟩:=
    graph_shared_write_source p profile initial a b pre larger extension e complete w constraints
      firstId firstOperation firstAccess cta firstHere firstWritten firstSpace
  obtain ⟨second,secondEvent,secondSlice,_,_,_,secondEventHere,secondClass⟩:=
    graph_shared_write_source p profile initial a b pre larger extension e complete w constraints
      secondId secondOperation secondAccess cta secondHere secondWritten secondSpace
  have hw:=pre.fullWarps.2
  rcases firstClass with firstClass | firstClass
  · rcases secondClass with secondClass | secondClass
    · exact classified_same_copy_kind_uniform p (w.graph e) first second hw false _ _ firstId secondId
        firstEvent secondEvent firstAccess secondAccess firstEventHere secondEventHere firstClass secondClass overlap
    · exact False.elim (classified_A_B_no_virtual_overlap p (w.graph e) first second hw _ _ firstId secondId
        firstEvent secondEvent firstAccess secondAccess firstEventHere secondEventHere firstClass secondClass overlap)
  · rcases secondClass with secondClass | secondClass
    · exact False.elim (classified_A_B_no_virtual_overlap p (w.graph e) second first hw _ _ secondId firstId
        secondEvent firstEvent secondAccess firstAccess secondEventHere firstEventHere secondClass firstClass
        (virtual_overlap_reversed (w.graph e) firstId secondId overlap))
    · exact classified_same_copy_kind_uniform p (w.graph e) first second hw true _ _ firstId secondId
        firstEvent secondEvent firstAccess secondAccess firstEventHere secondEventHere firstClass secondClass overlap

#print axioms classified_same_copy_kind_uniform
#print axioms classified_A_B_no_virtual_overlap
#print axioms graph_shared_writes_overlap_uniform
end AmpereTiledMatmul.NativeFrame
