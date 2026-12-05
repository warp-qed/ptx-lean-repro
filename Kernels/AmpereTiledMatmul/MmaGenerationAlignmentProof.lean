import Kernels.AmpereTiledMatmul.MmaGenerationOrderProof

namespace AmpereTiledMatmul.Verification
open PTX.Model
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

theorem thread_id_equal_from_fields (first second : ThreadId)
    (cta : first.cta=second.cta) (warp : first.warp=second.warp) (lane : first.lane=second.lane) :
    first=second := by
  calc
    first=⟨first.cta,first.warp,first.lane⟩:=rfl
    _=⟨second.cta,second.warp,second.lane⟩:=by rw [cta,warp,lane]
    _=second:=rfl

theorem source_mma_generation_peer_present (p : Params) (profile : MachineProfile)
    (initial : InitialMemory) (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat)
    (pre : Pre p initial a b) (e : ObservedExecution (kernel p profile initial))
    (consistent : Consistent e) (complete : e.execution.Complete)
    (w : ConsistencyWitness) (constraints : CandidateConstraints e w)
    (first peer : ThreadCoord (geometry p)) (firstActive : tileInactive p first p.m p.n=false)
    (sameCTA : ((geometry p).threadId peer).cta=((geometry p).threadId first).cta)
    (sameWarp : ((geometry p).threadId peer).warp=((geometry p).threadId first).warp) :
    ∀ generation∈sourceMmaGenerationList p profile initial e w first,
      generation∈sourceMmaGenerationList p profile initial e w peer := by
  intro generation member
  unfold sourceMmaGenerationList at member
  obtain ⟨slice,sliceMember,rfl⟩:=List.mem_map.mp member
  have before:=List.mem_range.mp sliceMember
  obtain ⟨input,output,d,id,_,_,_,_,actual⟩:=
    consistent_actual_slice_mma_event p profile initial a b pre e consistent complete w constraints first firstActive slice before
  obtain ⟨group,valid,_⟩:=constraints.mma.complete id _ _ actual
  let lane:=((geometry p).threadId peer).lane
  have groupMember:=valid lane
  have emitter : (group.point lane).thread=(geometry p).threadId peer:=
    thread_id_equal_from_fields _ _ (groupMember.2.1.trans sameCTA.symm)
      (groupMember.2.2.1.trans sameWarp.symm) groupMember.2.2.2.1
  obtain ⟨actualThread,peerSlice,_,peerBound,pointEq⟩:=
    graph_actual_mma_slice p profile initial a b pre e consistent complete w constraints
      (group.id lane) (group.point lane) (group.record lane) groupMember.1
  have sourceThread : actualThread=peer:=
    (geometry p).threadId_injective ((congrArg ProgramPoint.thread pointEq).symm.trans emitter)
  rw [sourceThread] at pointEq
  have peerHere : (w.graph e).mma16816? (group.id lane)=some
      (⟨(geometry p).threadId peer,85+15*peerSlice,0,0⟩,group.record lane):=by
    simpa only [pointEq] using groupMember.1
  have peerGeneration:=mma_generation_of_actual (w.graph e) w.mma constraints.programPoints
    (group.id lane) _ _ peerHere
  have firstGeneration:=mma_generation_of_actual (w.graph e) w.mma constraints.programPoints id _ _ actual
  unfold sourceMmaGenerationList
  exact List.mem_map.mpr ⟨peerSlice,List.mem_range.mpr peerBound,
    peerGeneration.trans (groupMember.2.2.2.2.1.trans firstGeneration.symm)⟩

/-- Actual complete warp matching and equal finite source lengths force
equal sparse generation lists. No generation is assumed dense or zero-based. -/
theorem consistent_source_mma_generation_lists_equal (p : Params) (profile : MachineProfile)
    (initial : InitialMemory) (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat)
    (pre : Pre p initial a b) (e : ObservedExecution (kernel p profile initial))
    (consistent : Consistent e) (complete : e.execution.Complete)
    (w : ConsistencyWitness) (constraints : CandidateConstraints e w)
    (first second : ThreadCoord (geometry p))
    (firstActive : tileInactive p first p.m p.n=false) (secondActive : tileInactive p second p.m p.n=false)
    (sameCTA : ((geometry p).threadId first).cta=((geometry p).threadId second).cta)
    (sameWarp : ((geometry p).threadId first).warp=((geometry p).threadId second).warp) :
    sourceMmaGenerationList p profile initial e w first=sourceMmaGenerationList p profile initial e w second := by
  apply ExecutionGraph.barrier_generation_lists_equal
  · exact consistent_source_mma_generations_ordered p profile initial a b pre e consistent complete w constraints first firstActive
  · exact consistent_source_mma_generations_ordered p profile initial a b pre e consistent complete w constraints second secondActive
  · rw [source_mma_generation_length,source_mma_generation_length]
  · intro generation member
    exact Or.inl (source_mma_generation_peer_present p profile initial a b pre e consistent complete w constraints
      first second firstActive sameCTA.symm sameWarp.symm generation member)
  · intro generation member
    exact Or.inl (source_mma_generation_peer_present p profile initial a b pre e consistent complete w constraints
      second first secondActive sameCTA sameWarp generation member)

#print axioms source_mma_generation_peer_present
#print axioms consistent_source_mma_generation_lists_equal
end AmpereTiledMatmul.Verification
