import Kernels.AmpereTiledMatmul.NativeNonCReadCompleteFrameProof
import Kernels.AmpereTiledMatmul.NativeSharedCopyUniformityFrameProof
import Kernels.AmpereTiledMatmul.GlobalWriteUniformityProof

namespace AmpereTiledMatmul.NativeFrame
open PTX.Model Verification
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

theorem output_access_shape (p : Params) (c : Witness.ActiveInput p) (last : Fin 4 → ℝ) (j : Fin 4) :
    (Witness.outputAccess p c last j).footprint.size=4 ∧
      (Witness.outputAccess p c last j).footprint.base.toNat%4=0 := by
  have made:=(Witness.output_access_valid p c last j).1
  obtain ⟨address,resolved,space,base,size,_⟩:=MachineState.makeMemoryAccess_sound _ _ _ _ _ _ _ made
  have expected : (memory p).addressing.resolve ((geometry p).threadId c.thread) .global (outputStoreAddress p c.thread j)=
      some ⟨.global p.launch.device,outputStoreAddress p c.thread j⟩:=by
    change some (⟨.global p.launch.device,BitVec.ofNat 64 ((outputStoreAddress p c.thread j).toNat%2^64)⟩ : ByteAddress)=_
    rw [Nat.mod_eq_of_lt (outputStoreAddress p c.thread j).isLt]
    simp [BitVec.ofNat_toNat,BitVec.setWidth_eq]
  have same:=Option.some.inj (resolved.symm.trans expected)
  subst address
  refine ⟨size,?_⟩
  rw [base]
  exact Witness.output_pointer_aligned p c j

theorem output_access_allocation_C (p : Params) (c : Witness.ActiveInput p) (last : Fin 4 → ℝ) (j : Fin 4)
    (byte : PhysicalByte) (value : SymbolicByte)
    (physical : (Witness.outputAccess p c last j).atPhysical (memory p).layout byte value) : byte.allocation=2 := by
  obtain ⟨size,layout⟩:=global_access_byte_layout p c.thread (outputStoreAddress p c.thread j)
    (outputStorePayload last j) 4 2 (fun i=>4*outputElementIndex p c.thread j+i.val)
    (Witness.outputAccess p c last j) (Witness.output_access_valid p c last j).1
    (fun i=>output_store_byte_layout p c.initial c.a c.b c.pre c.thread c.active j i)
  obtain ⟨i,mapped,_⟩:=(MemoryAccess.atPhysical_iff_index _ _ _ _).mp physical
  exact congrArg PhysicalByte.allocation (Option.some.inj (mapped.symm.trans (layout i)))

section
variable (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat) (pre : Pre p initial a b)
    (larger : MemoryEnvironment) (extension : Source.NativeMemoryExtends (memory p) larger)
    (e : ObservedExecution (extendedKernel p profile initial larger)) (complete : e.execution.Complete)
    (w : ConsistencyWitness) (constraints : CandidateConstraints e w)
include pre extension complete constraints

/-- Actual global writes have the original checked four-byte shape and
generic store operation; their payload remains the real accumulator. -/
theorem global_write_shape (id : Nat) (operation : MemoryOperation SymbolicByte) (access : MemoryAccess SymbolicByte)
    (found : (w.graph e).memory? id=some operation) (written : operation.write=some access)
    (global : access.footprint.space=.global p.launch.device) :
    ∃ issuer,(w.graph e).memory? id=some ⟨.gpuThread issuer,.store,⟨.weak,none,.generic⟩,none,some access⟩ ∧
      access.footprint.size=4 ∧ access.footprint.base.toNat%4=0 := by
  obtain ⟨thread,active,entry,last,j,runEntry,here,sameAccess,final⟩:=
    graph_global_write_source p profile initial a b pre larger extension e complete w constraints
      id operation access found written global
  refine ⟨(geometry p).threadId thread,?_,?_⟩
  · rw [sameAccess]
    simp [ExecutionGraph.memory?,here,Event.memory?]
  · rw [sameAccess]
    exact output_access_shape p _ last j

theorem graph_global_writes_overlap_uniform (first second : Nat)
    (firstOperation secondOperation : MemoryOperation SymbolicByte)
    (firstAccess secondAccess : MemoryAccess SymbolicByte)
    (firstHere : (w.graph e).memory? first=some firstOperation)
    (secondHere : (w.graph e).memory? second=some secondOperation)
    (firstWritten : firstOperation.write=some firstAccess) (secondWritten : secondOperation.write=some secondAccess)
    (firstSpace : firstAccess.footprint.space=.global p.launch.device)
    (secondSpace : secondAccess.footprint.space=.global p.launch.device)
    (overlap : (w.graph e).toByteGraph.virtualOverlap first second) :
    (w.graph e).toByteGraph.uniformSize first second := by
  obtain ⟨firstThread,firstMemory,firstSize,firstAligned⟩:=global_write_shape p profile initial a b pre larger extension
    e complete w constraints first firstOperation firstAccess firstHere firstWritten firstSpace
  obtain ⟨secondThread,secondMemory,secondSize,secondAligned⟩:=global_write_shape p profile initial a b pre larger extension
    e complete w constraints second secondOperation secondAccess secondHere secondWritten secondSpace
  apply ByteGraph.uniformSize_of_aligned_overlap (w.graph e).toByteGraph first second _ _ 4 firstMemory secondMemory
    (by simp [MemoryOperation.wellFormed,MemoryAttributes.wellFormed])
    (by simp [MemoryOperation.wellFormed,MemoryAttributes.wellFormed]) _ _ overlap
  · intro access selected
    have same:=store_selected_access_unique firstThread firstAccess access selected
    subst access;exact ⟨firstSize,firstAligned⟩
  · intro access selected
    have same:=store_selected_access_unique secondThread secondAccess access selected
    subst access;exact ⟨secondSize,secondAligned⟩

theorem graph_global_write_allocation_C (id : Nat) (operation : MemoryOperation SymbolicByte)
    (access : MemoryAccess SymbolicByte) (byte : PhysicalByte) (value : SymbolicByte)
    (found : (w.graph e).memory? id=some operation) (written : operation.write=some access)
    (global : access.footprint.space=.global p.launch.device)
    (physical : access.atPhysical larger.layout byte value) : byte.allocation=2 := by
  rcases graph_memory_cases p profile initial larger e w id operation found with
    ⟨event,member,here,memory⟩ | ⟨site,inside,observer,_⟩
  · have oldPhysical:=(program_access_physical_iff p profile initial a b pre larger extension e complete w constraints
      event operation access member memory (Or.inr written) byte value).mpr physical
    obtain ⟨thread,active,entry,last,j,runEntry,foundEvent,sameAccess,final⟩:=
      graph_global_write_source p profile initial a b pre larger extension e complete w constraints
        id operation access found written global
    rw [sameAccess] at oldPhysical
    exact output_access_allocation_C p _ last j byte value oldPhysical
  · rw [observer] at written;cases written

/-- A real write to C cannot originate from an own-CTA shared access.
Physical aliases in the enlarged observation domain are not forbidden. -/
theorem graph_write_to_C_is_global (id : Nat) (operation : MemoryOperation SymbolicByte)
    (access : MemoryAccess SymbolicByte) (byte : PhysicalByte) (value : SymbolicByte) (output : byte.allocation=2)
    (found : (w.graph e).memory? id=some operation) (written : operation.write=some access)
    (physical : access.atPhysical larger.layout byte value) : access.footprint.space=.global p.launch.device := by
  rcases graph_memory_cases p profile initial larger e w id operation found with
    ⟨event,member,here,memory⟩ | ⟨site,inside,observer,_⟩
  · obtain ⟨thread,inThread⟩:=(e.execution.event_mem event).mp member
    have oldMember : event∈(originalCandidate e.execution).threadEvents thread:=by
      rw [thread_events_eq p profile initial a b pre larger extension e complete w constraints thread]
      exact inThread
    have spaces:=run_write_spaces p profile thread (e.execution.oracle thread) (e.execution.steps thread)
      event operation access oldMember memory written
    rcases spaces with global | shared
    · exact global
    · have oldPhysical:=(program_access_physical_iff p profile initial a b pre larger extension e complete w constraints
        event operation access member memory (Or.inr written) byte value).mpr physical
      have bound:=shared_access_allocation_ge_four p thread access shared byte value oldPhysical
      omega
  · rw [observer] at written;cases written

end
#print axioms output_access_shape
#print axioms output_access_allocation_C
#print axioms graph_global_writes_overlap_uniform
#print axioms graph_global_write_allocation_C
#print axioms graph_write_to_C_is_global
end AmpereTiledMatmul.NativeFrame
