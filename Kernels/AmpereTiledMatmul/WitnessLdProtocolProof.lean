import Kernels.AmpereTiledMatmul.WitnessLdAddressProof

namespace AmpereTiledMatmul.Witness
open PTX.Model
open Verification
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

/-- Every member of ANY valid load group is the actual warp peer at the
same source load and K slice, including the complete x2 group. -/
theorem any_ld_group_record_identity (p : Params) (profile : MachineProfile)
    (c : ActiveInput p) (slice : Fin (p.k.toNat/16)) (side : Bool)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (group : LdMatrixGroup)
    (valid : ((observed p profile c.initial c.a c.b c.pre).toGraph rf co sc).validLdMatrixGroup
      (sourceLdMatching (observed p profile c.initial c.a c.b c.pre))
      (sourceLdId p profile c slice side) (sourceLdPoint p c slice side)
        (sourceLdRecord p c slice side) group) :
    group.record=(sourceLdGroup p profile c slice side).record := by
  let e:=observed p profile c.initial c.a c.b c.pre
  have own:=source_ld_found p profile c slice side rf co sc
  have ownGeneration:=source_ld_generation e rf co sc (sourceLdId p profile c slice side)
    (sourceLdPoint p c slice side) (sourceLdRecord p c slice side) slice.val side own rfl
  funext lane
  have member:=valid lane
  obtain ⟨thread,active,otherSlice,otherSide,pointEq⟩:=
    graph_ld_source_point p profile c.initial c.a c.b c.pre rf co sc
      (group.id lane) (group.point lane) (group.record lane) member.1
  have memberGeneration:=source_ld_generation e rf co sc (group.id lane)
    (group.point lane) (group.record lane) otherSlice.val otherSide member.1 (by rw [pointEq];rfl)
  have numeric : 2*otherSlice.val+(if otherSide then 1 else 0)=
      2*slice.val+(if side then 1 else 0):=
    memberGeneration.symm.trans (member.2.2.2.2.1.trans ownGeneration)
  obtain ⟨sliceEq,sideEq⟩:=ld_index_injective otherSlice.val slice.val otherSide side numeric
  have peerThread : (group.point lane).thread=(geometry p).threadId (warpPeer p c.thread lane):=by
    apply thread_id_equal_from_fields
    · exact member.2.1.trans (warp_peer_cta p c.thread lane).symm
    · exact member.2.2.1.trans (warp_peer_warp p c.thread lane).symm
    · exact member.2.2.2.1.trans (warp_peer_lane p c.thread lane).symm
  let peer:=peerInput p c lane
  have peerPoint : group.point lane=sourceLdPoint p peer slice side:=by
    rw [pointEq] at peerThread ⊢
    change (geometry p).threadId thread=(geometry p).threadId (warpPeer p c.thread lane) at peerThread
    simp only [sourceLdPoint,peerInput,peer,peerThread,sliceEq,sideEq]
  have peerHere:=member.1
  rw [peerPoint] at peerHere
  exact (source_ld_record_identity p profile peer slice side rf co sc
    (group.id lane) (group.record lane) peerHere).2

theorem graph_ld_form (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat) (pre : Pre p initial a b)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (id : Nat) (point : ProgramPoint) (record : LdMatrixRecord)
    (found : ((observed p profile initial a b pre).toGraph rf co sc).ldMatrix? id=some (point,record)) :
    record.format.isHalf=true ∧ (point.thread.lane.val<8*record.count.registers →
      ∃ address,record.address=some address ∧ address.space=.shared point.thread.cta) := by
  obtain ⟨thread,active,slice,side,pointEq,_,recordEq⟩:=
    graph_ld_source p profile initial a b pre rf co sc id point record found
  rw [pointEq,recordEq]
  exact source_ld_form p ⟨initial,a,b,pre,thread,active⟩ slice side

theorem graph_ld_row_alignment (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat) (pre : Pre p initial a b)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (id : Nat) (point : ProgramPoint) (record : LdMatrixRecord)
    (found : ((observed p profile initial a b pre).toGraph rf co sc).ldMatrix? id=some (point,record)) :
    point.thread.lane.val<8*record.count.registers →
      ∀ address,record.address=some address → address.offset.toNat%16=0 := by
  obtain ⟨thread,active,slice,side,pointEq,_,recordEq⟩:=
    graph_ld_source p profile initial a b pre rf co sc id point record found
  rw [pointEq,recordEq]
  exact source_ld_row_alignment p ⟨initial,a,b,pre,thread,active⟩ slice side

theorem graph_ld_group_complete (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat) (pre : Pre p initial a b)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (id : Nat) (point : ProgramPoint) (record : LdMatrixRecord)
    (found : ((observed p profile initial a b pre).toGraph rf co sc).ldMatrix? id=some (point,record)) :
    ∃ group,((observed p profile initial a b pre).toGraph rf co sc).validLdMatrixGroup
      (sourceLdMatching (observed p profile initial a b pre)) id point record group ∧
      ∀ lane,(group.point lane).thread∈(geometry p).threads := by
  obtain ⟨thread,active,slice,side,pointEq,idEq,recordEq⟩:=
    graph_ld_source p profile initial a b pre rf co sc id point record found
  let c : ActiveInput p:=⟨initial,a,b,pre,thread,active⟩
  obtain ⟨valid,launched⟩:=source_ld_group_valid p profile c slice side rf co sc
  refine ⟨sourceLdGroup p profile c slice side,?_,launched⟩
  rw [idEq,pointEq,recordEq]
  exact valid

theorem graph_ld_sources (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat) (pre : Pre p initial a b)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (id : Nat) (point : ProgramPoint) (record : LdMatrixRecord) (group : LdMatrixGroup)
    (found : ((observed p profile initial a b pre).toGraph rf co sc).ldMatrix? id=some (point,record))
    (valid : ((observed p profile initial a b pre).toGraph rf co sc).validLdMatrixGroup
      (sourceLdMatching (observed p profile initial a b pre)) id point record group) :
    ∀ matrix half,some (record.source (ldMatrixComponentIndex record.count matrix half))=
      ldMatrixExpectedAddress record.count record.transpose point.thread.lane matrix half
        (fun lane=>(group.record lane).address) := by
  obtain ⟨thread,active,slice,side,pointEq,idEq,recordEq⟩:=
    graph_ld_source p profile initial a b pre rf co sc id point record found
  let c : ActiveInput p:=⟨initial,a,b,pre,thread,active⟩
  rw [idEq,pointEq,recordEq] at valid
  have records:=any_ld_group_record_identity p profile c slice side rf co sc group valid
  rw [pointEq,recordEq,records]
  exact source_ld_sources p profile c slice side

/-- All SIX original generic ldMatrix protocol fields on this actual complete
execution, without assuming Consistent or any collective protocol. -/
theorem observed_ld_protocol (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat) (pre : Pre p initial a b)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat) :
    ((observed p profile initial a b pre).toGraph rf co sc).LdMatrixProtocol (geometry p)
      (sourceLdMatching (observed p profile initial a b pre)) :=
  ⟨graph_ld_form p profile initial a b pre rf co sc,
   graph_ld_row_alignment p profile initial a b pre rf co sc,
   graph_ld_group_complete p profile initial a b pre rf co sc,
   graph_ld_matching_unique p profile initial a b pre rf co sc,
   graph_ld_generation_order p profile initial a b pre rf co sc,
   graph_ld_sources p profile initial a b pre rf co sc⟩

#print axioms any_ld_group_record_identity
#print axioms graph_ld_sources
#print axioms observed_ld_protocol
end AmpereTiledMatmul.Witness
