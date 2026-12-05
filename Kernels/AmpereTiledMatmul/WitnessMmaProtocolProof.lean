import Kernels.AmpereTiledMatmul.WitnessMmaSourceProof

namespace AmpereTiledMatmul.Witness
open PTX.Model
open Verification
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

/-- ANY group admitted by the ORIGINAL generic matching rule uses exactly
the actual peer records. No protocol result axiom is assumed here. -/
theorem any_group_record_identity (p : Params) (profile : MachineProfile)
    (c : ActiveInput p) (slice : Fin (p.k.toNat/16))
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (group : Mma16816Group)
    (valid : ((observed p profile c.initial c.a c.b c.pre).toGraph rf co sc).validMma16816Group
      (sourceMmaMatching (observed p profile c.initial c.a c.b c.pre))
      (sourceMmaEvent p profile c slice).id (sourceMmaPoint p c slice)
        (sourceMmaRecord p profile c slice) group) :
    group.record=(sourceMmaGroup p profile c slice).record := by
  let e:=observed p profile c.initial c.a c.b c.pre
  have own:=(sourceMmaEvent p profile c slice).found rf co sc
  have ownGeneration:=source_mma_generation e rf co sc (sourceMmaEvent p profile c slice).id
    (sourceMmaPoint p c slice) (sourceMmaRecord p profile c slice) slice.val own rfl
  funext lane
  have member:=valid lane
  obtain ⟨thread,otherSlice,_,_,pointEq⟩:=
    graph_mma_slice p profile c.initial c.a c.b c.pre rf co sc
      (group.id lane) (group.point lane) (group.record lane) member.1
  have memberClock : (group.point lane).instruction=85+15*otherSlice:=by rw [pointEq]
  have memberGeneration:=source_mma_generation e rf co sc (group.id lane)
    (group.point lane) (group.record lane) otherSlice member.1 memberClock
  have sliceEq : otherSlice=slice.val:=
    memberGeneration.symm.trans (member.2.2.2.2.1.trans ownGeneration)
  have peerThread : (group.point lane).thread=(geometry p).threadId (warpPeer p c.thread lane):=by
    apply thread_id_equal_from_fields
    · exact member.2.1.trans (warp_peer_cta p c.thread lane).symm
    · exact member.2.2.1.trans (warp_peer_warp p c.thread lane).symm
    · exact member.2.2.2.1.trans (warp_peer_lane p c.thread lane).symm
  let peer:=peerInput p c lane
  have peerPoint : group.point lane=sourceMmaPoint p peer slice:=by
    rw [pointEq] at peerThread ⊢
    change (geometry p).threadId thread=(geometry p).threadId (warpPeer p c.thread lane) at peerThread
    change ProgramPoint.mk ((geometry p).threadId thread) (85+15*otherSlice) 0 0=
      ProgramPoint.mk ((geometry p).threadId (warpPeer p c.thread lane)) (85+15*slice.val) 0 0
    rw [peerThread,sliceEq]
  have peerHere:=member.1
  rw [peerPoint] at peerHere
  have identity:=source_mma_record_identity p profile peer slice rf co sc
    (group.id lane) (group.record lane) peerHere
  exact identity.2

theorem graph_mma_result (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat) (pre : Pre p initial a b)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (id : Nat) (point : ProgramPoint) (record : Mma16816Record) (group : Mma16816Group)
    (found : ((observed p profile initial a b pre).toGraph rf co sc).mma16816? id=some (point,record))
    (valid : ((observed p profile initial a b pre).toGraph rf co sc).validMma16816Group
      (sourceMmaMatching (observed p profile initial a b pre)) id point record group)
    (element : Fin 4) :
    record.result element=mma16816Expected group.record point.thread.lane element := by
  obtain ⟨thread,active,slice,pointEq,idEq,recordEq⟩:=
    graph_mma_source p profile initial a b pre rf co sc id point record found
  let c : ActiveInput p:=⟨initial,a,b,pre,thread,active⟩
  rw [idEq,pointEq,recordEq] at valid
  have records:=any_group_record_identity p profile c slice rf co sc group valid
  rw [pointEq,recordEq,records]
  exact source_group_result p profile c slice element

/-- All five ORIGINAL generic MMA protocol fields on the actual complete
execution, for arbitrary memory-relation witnesses. This does not yet assert
the other 21 constraints or final Consistent. -/
theorem observed_mma_protocol (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat) (pre : Pre p initial a b)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat) :
    ((observed p profile initial a b pre).toGraph rf co sc).Mma16816Protocol (geometry p)
      (sourceMmaMatching (observed p profile initial a b pre)) :=
  ⟨graph_mma_form p profile initial a b pre rf co sc,
   graph_mma_group_complete p profile initial a b pre rf co sc,
   graph_mma_matching_unique p profile initial a b pre rf co sc,
   graph_mma_generation_order p profile initial a b pre rf co sc,
   graph_mma_result p profile initial a b pre rf co sc⟩

#print axioms any_group_record_identity
#print axioms graph_mma_result
#print axioms observed_mma_protocol
end AmpereTiledMatmul.Witness
