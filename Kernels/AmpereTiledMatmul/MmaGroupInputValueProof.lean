import Kernels.AmpereTiledMatmul.MmaSliceAlignmentProof

namespace AmpereTiledMatmul.Verification
open PTX.Model
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

theorem same_warp_tile_index (p : Params) (first second : ThreadCoord (geometry p))
    (sameCTA : ((geometry p).threadId first).cta=((geometry p).threadId second).cta)
    (sameWarp : ((geometry p).threadId first).warp=((geometry p).threadId second).warp) :
    tileIndex p first=tileIndex p second := by
  have blocks : first.block.x.val=second.block.x.val:=by
    rw [←thread_id_cta_block,←thread_id_cta_block]
    exact congrArg CTAId.block sameCTA
  have warps : warpRank p first=warpRank p second:=
    (thread_id_warp p first).symm.trans (sameWarp.trans (thread_id_warp p second))
  simp only [tileIndex,blocks,warps]

theorem a_input_tiles_same_tile (p : Params) (initial : InitialMemory)
    (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat)
    (pre : Pre p initial a b) (first second : ThreadCoord (geometry p))
    (firstActive : tileInactive p first p.m p.n=false) (secondActive : tileInactive p second p.m p.n=false)
    (slice : Nat) (before : slice<p.k.toNat/16) (same : tileIndex p first=tileIndex p second) :
    aInputTile p initial a b pre first firstActive slice before=
      aInputTile p initial a b pre second secondActive slice before := by
  funext row k
  simp only [aInputTile,same]

theorem b_input_tiles_same_tile (p : Params) (initial : InitialMemory)
    (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat)
    (pre : Pre p initial a b) (first second : ThreadCoord (geometry p))
    (firstActive : tileInactive p first p.m p.n=false) (secondActive : tileInactive p second p.m p.n=false)
    (slice : Nat) (before : slice<p.k.toNat/16) (same : tileIndex p first=tileIndex p second) :
    bInputTile p initial a b pre first firstActive slice before=
      bInputTile p initial a b pre second secondActive slice before := by
  funext k column
  simp only [bInputTile,same]

/-- Every actual fragment supplier in the matched group uses the same
original matrix tile and K slice as the reference MMA. -/
theorem matched_mma_member_input_values (p : Params) (profile : MachineProfile)
    (initial : InitialMemory) (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat)
    (pre : Pre p initial a b) (e : ObservedExecution (kernel p profile initial))
    (consistent : Consistent e) (complete : e.execution.Complete)
    (w : ConsistencyWitness) (constraints : CandidateConstraints e w)
    (thread : ThreadCoord (geometry p)) (active : tileInactive p thread p.m p.n=false)
    (slice : Nat) (before : slice<p.k.toNat/16) (id : Nat) (record : Mma16816Record)
    (actual : (w.graph e).mma16816? id=some (⟨(geometry p).threadId thread,85+15*slice,0,0⟩,record))
    (group : Mma16816Group)
    (valid : (w.graph e).validMma16816Group w.mma id
      ⟨(geometry p).threadId thread,85+15*slice,0,0⟩ record group)
    (lane : Fin 32) :
    (∀ element : Fin 8,(group.record lane).a element=aInputTile p initial a b pre thread active slice before
      (mma16816A lane element).row (mma16816A lane element).column) ∧
    (∀ element : Fin 4,(group.record lane).b element=bInputTile p initial a b pre thread active slice before
      (mma16816B lane element).row (mma16816B lane element).column) := by
  have member:=valid lane
  obtain ⟨peer,peerSlice,peerActive,peerBound,pointEq⟩:=graph_actual_mma_slice p profile initial a b pre e consistent complete
    w constraints (group.id lane) (group.point lane) (group.record lane) member.1
  have emitter : (group.point lane).thread=(geometry p).threadId peer:=congrArg ProgramPoint.thread pointEq
  have peerCTA : ((geometry p).threadId peer).cta=((geometry p).threadId thread).cta:=
    (congrArg ThreadId.cta emitter).symm.trans member.2.1
  have peerWarp : ((geometry p).threadId peer).warp=((geometry p).threadId thread).warp:=
    (congrArg ThreadId.warp emitter).symm.trans member.2.2.1
  have peerLane : ((geometry p).threadId peer).lane=lane:=
    (congrArg ThreadId.lane emitter).symm.trans member.2.2.2.1
  have peerHere : (w.graph e).mma16816? (group.id lane)=some
      (⟨(geometry p).threadId peer,85+15*peerSlice,0,0⟩,group.record lane):=by
    simpa only [pointEq] using member.1
  have sliceEq:=matched_mma_slices_equal p profile initial a b pre e consistent complete w constraints
    thread peer active peerActive peerCTA.symm peerWarp.symm slice peerSlice before peerBound id (group.id lane)
    record (group.record lane) actual peerHere member.2.2.2.2.1.symm
  subst peerSlice
  have fragments:=graph_source_mma_operands p profile initial a b pre e consistent complete w constraints
    peer peerActive slice before (group.id lane) (group.record lane) peerHere
  have tileEq:=same_warp_tile_index p peer thread peerCTA peerWarp
  have tileA:=a_input_tiles_same_tile p initial a b pre peer thread peerActive active slice before tileEq
  have tileB:=b_input_tiles_same_tile p initial a b pre peer thread peerActive active slice before tileEq
  constructor
  · intro element
    have value:=fragments.1 element
    rw [tileA,peerLane] at value
    exact value
  · intro element
    have value:=fragments.2 element
    rw [tileB,peerLane] at value
    exact value

#print axioms matched_mma_member_input_values
end AmpereTiledMatmul.Verification
