import Kernels.AmpereTiledMatmul.NativeMmaSliceAlignmentFrameProof
import Kernels.AmpereTiledMatmul.MmaGroupInputValueProof

namespace AmpereTiledMatmul.NativeFrame
open PTX.Model Verification
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

/-- Every actual fragment supplier in the matched group uses the same
original matrix tile and K slice as the reference MMA. -/
theorem matched_mma_member_input_values (p : Params) (profile : MachineProfile)
    (initial : InitialMemory) (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat)
    (pre : Pre p initial a b) (larger : MemoryEnvironment) (extension : Source.NativeMemoryExtends (memory p) larger)
    (e : ObservedExecution (extendedKernel p profile initial larger))
    (complete : e.execution.Complete)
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
  obtain ⟨peer,peerSlice,peerActive,peerBound,pointEq⟩:=graph_actual_mma_slice p profile initial a b pre larger extension e complete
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
  have sliceEq:=matched_mma_slices_equal p profile initial a b pre larger extension e complete w constraints
    thread peer active peerActive peerCTA.symm peerWarp.symm slice peerSlice before peerBound id (group.id lane)
    record (group.record lane) actual peerHere member.2.2.2.2.1.symm
  subst peerSlice
  have fragments:=graph_source_mma_operands p profile initial a b pre larger extension e complete w constraints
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
end AmpereTiledMatmul.NativeFrame
