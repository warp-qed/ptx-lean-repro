import Kernels.AmpereTiledMatmul.NativeMmaSourceIdentityFrameProof

namespace AmpereTiledMatmul.NativeFrame
open PTX.Model Verification
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

noncomputable def sourceMmaGenerationList (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (larger : MemoryEnvironment) (extension : Source.NativeMemoryExtends (memory p) larger)
    (e : ObservedExecution (extendedKernel p profile initial larger)) (w : ConsistencyWitness)
    (thread : ThreadCoord (geometry p)) : List Nat :=
  (List.range (p.k.toNat/16)).map (fun slice=>
    mmaPointGeneration (w.graph e) w.mma ⟨(geometry p).threadId thread,85+15*slice,0,0⟩)

theorem consistent_source_mma_generation_lt (p : Params) (profile : MachineProfile)
    (initial : InitialMemory) (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat)
    (pre : Pre p initial a b) (larger : MemoryEnvironment) (extension : Source.NativeMemoryExtends (memory p) larger)
    (e : ObservedExecution (extendedKernel p profile initial larger))
    (complete : e.execution.Complete)
    (w : ConsistencyWitness) (constraints : CandidateConstraints e w)
    (thread : ThreadCoord (geometry p)) (active : tileInactive p thread p.m p.n=false)
    (first last : Nat) (firstBound : first<p.k.toNat/16) (lastBound : last<p.k.toNat/16) (before : first<last) :
    mmaPointGeneration (w.graph e) w.mma ⟨(geometry p).threadId thread,85+15*first,0,0⟩ <
      mmaPointGeneration (w.graph e) w.mma ⟨(geometry p).threadId thread,85+15*last,0,0⟩ := by
  obtain ⟨firstInput,firstOutput,firstData,firstId,_,_,_,_,firstHere⟩:=
    consistent_actual_slice_mma_event p profile initial a b pre larger extension e complete w constraints thread active first firstBound
  obtain ⟨lastInput,lastOutput,lastData,lastId,_,_,_,_,lastHere⟩:=
    consistent_actual_slice_mma_event p profile initial a b pre larger extension e complete w constraints thread active last lastBound
  have po : (w.graph e).po firstId lastId:=
    ⟨_,_,mma_program_point (w.graph e) firstId _ _ firstHere,mma_program_point (w.graph e) lastId _ _ lastHere,
      rfl,Or.inl (by change 85+15*first<85+15*last;omega)⟩
  rw [mma_generation_of_actual (w.graph e) w.mma constraints.programPoints firstId _ _ firstHere,
    mma_generation_of_actual (w.graph e) w.mma constraints.programPoints lastId _ _ lastHere]
  exact constraints.mma.generationOrder firstId lastId _ _ _ _ firstHere lastHere po

theorem consistent_source_mma_generations_ordered (p : Params) (profile : MachineProfile)
    (initial : InitialMemory) (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat)
    (pre : Pre p initial a b) (larger : MemoryEnvironment) (extension : Source.NativeMemoryExtends (memory p) larger)
    (e : ObservedExecution (extendedKernel p profile initial larger))
    (complete : e.execution.Complete)
    (w : ConsistencyWitness) (constraints : CandidateConstraints e w)
    (thread : ThreadCoord (geometry p)) (active : tileInactive p thread p.m p.n=false) :
    (sourceMmaGenerationList p profile initial larger extension e w thread).Pairwise (· < ·) := by
  unfold sourceMmaGenerationList
  apply List.pairwise_map.mpr
  apply List.Pairwise.imp_of_mem _ (List.pairwise_lt_range (n:=p.k.toNat/16))
  intro first last firstMember lastMember before
  exact consistent_source_mma_generation_lt p profile initial a b pre larger extension e complete w constraints
    thread active first last (List.mem_range.mp firstMember) (List.mem_range.mp lastMember) before

theorem source_mma_generation_length (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (larger : MemoryEnvironment) (extension : Source.NativeMemoryExtends (memory p) larger)
    (e : ObservedExecution (extendedKernel p profile initial larger)) (w : ConsistencyWitness) (thread : ThreadCoord (geometry p)) :
    (sourceMmaGenerationList p profile initial larger extension e w thread).length=p.k.toNat/16 := by
  simp only [sourceMmaGenerationList,List.length_map,List.length_range]

#print axioms consistent_source_mma_generations_ordered
end AmpereTiledMatmul.NativeFrame
