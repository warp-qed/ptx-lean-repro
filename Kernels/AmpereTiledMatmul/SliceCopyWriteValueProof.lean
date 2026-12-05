import Kernels.AmpereTiledMatmul.SliceCopyClockProof

namespace AmpereTiledMatmul.Verification
open PTX.Model
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

/-- Every original-Pre actual K slice has its real A/B shared write IDs, and
their actual byte payloads are the original input matrix storage bytes.
The execution and Oracle are arbitrary accepted ones, not chosen witnesses. -/
theorem consistent_actual_slice_copy_write_values (p : Params) (profile : MachineProfile)
    (initial : InitialMemory) (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat)
    (pre : Pre p initial a b) (e : ObservedExecution (kernel p profile initial))
    (consistent : Consistent e) (complete : e.execution.Complete)
    (w : ConsistencyWitness) (constraints : CandidateConstraints e w)
    (thread : ThreadCoord (geometry p)) (active : tileInactive p thread p.m p.n=false)
    (slice : Nat) (before : slice<p.k.toNat/16) :
    ∃ (writeA writeB : MemoryAccess SymbolicByte)
      (sizeA : writeA.footprint.size=16) (sizeB : writeB.footprint.size=8) (effectA effectB : Nat),
      (w.graph e).event? effectA=some
        ⟨.asynchronous ((geometry p).threadId thread) (78+15*slice) 0 1,
         .memory ⟨.gpuThread ((geometry p).threadId thread),.store,⟨.weak,none,.generic⟩,none,some writeA⟩⟩ ∧
      (w.graph e).event? effectB=some
        ⟨.asynchronous ((geometry p).threadId thread) (79+15*slice) 0 1,
         .memory ⟨.gpuThread ((geometry p).threadId thread),.store,⟨.weak,none,.generic⟩,none,some writeB⟩⟩ ∧
      (∀ i : Fin writeA.footprint.size,writeA.payload i=initial ⟨0,aCopyByteOffset p thread slice (i.cast sizeA)⟩) ∧
      (∀ i : Fin writeB.footprint.size,writeB.payload i=initial ⟨1,bCopyByteOffset p thread slice (i.cast sizeB)⟩) := by
  obtain ⟨copyStart,afterA,afterB,readA,readB,writeA,writeB,queryA,queryB,runStart,runA,runB,dataA,dataB,events,_,_⟩:=
    consistent_actual_slice_copies p profile initial a b pre e consistent complete w constraints thread active slice before
  obtain ⟨_,minimum,_,_,_⟩:=consistent_active_complete_output_trace p profile initial a b pre e consistent complete w constraints thread active
  have prefixBound : 79+15*slice≤e.execution.steps thread:=by omega
  have membersA : ∀ event∈cpAsyncEvents ((geometry p).threadId thread) copyStart.instruction (some readA) writeA,
      event∈afterB.events:=by
    intro event member
    rw [events]
    exact List.mem_append_left _ (List.mem_append_right _ member)
  have membersB : ∀ event∈cpAsyncEvents ((geometry p).threadId thread) (copyStart.instruction+1) (some readB) writeB,
      event∈afterB.events:=by
    intro event member
    rw [events]
    exact List.mem_append_right _ member
  obtain ⟨_,sizeA,_,valuesA⟩:=a_copy_values_from_actual_prefix p profile initial a b pre e consistent complete w constraints
    thread active slice before copyStart readA writeA queryA copyStart.instruction dataA
    (79+15*slice) afterB prefixBound runB membersA
  obtain ⟨_,sizeB,_,valuesB⟩:=b_copy_values_from_actual_prefix p profile initial a b pre e consistent complete w constraints
    thread active slice before afterA readB writeB queryB (copyStart.instruction+1) dataB
    (79+15*slice) afterB prefixBound runB membersB
  obtain ⟨_,effectA,_,_,actualA,_,_⟩:=observed_copy_issue_write p profile initial e w consistent.1 thread
    (79+15*slice) afterB prefixBound runB copyStart.instruction (some readA) writeA membersA
  obtain ⟨_,effectB,_,_,actualB,_,_⟩:=observed_copy_issue_write p profile initial e w consistent.1 thread
    (79+15*slice) afterB prefixBound runB (copyStart.instruction+1) (some readB) writeB membersB
  have clock : copyStart.instruction=78+15*slice:=by
    rw [←runStart]
    exact consistent_slice_copy_start_instruction p profile initial a b pre e consistent complete w constraints thread active slice before
  have clockB : copyStart.instruction+1=79+15*slice:=by rw [clock];omega
  rw [clock] at actualA
  rw [clockB] at actualB
  exact ⟨writeA,writeB,sizeA,sizeB,effectA,effectB,actualA,actualB,valuesA,valuesB⟩

#print axioms consistent_actual_slice_copy_write_values
end AmpereTiledMatmul.Verification
