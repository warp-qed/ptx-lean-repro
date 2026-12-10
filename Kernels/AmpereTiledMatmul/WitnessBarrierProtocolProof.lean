import Kernels.AmpereTiledMatmul.WitnessBarrierWitnessProof

namespace AmpereTiledMatmul.Witness
open PTX.Model
open Verification
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

theorem graph_full_barrier_count (returning : Bool) (p : Params) (profile : MachineProfile)
    (initial : InitialMemory) (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat)
    (pre : Pre p initial a b)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (id : Nat) (point : ProgramPoint) (use : BarrierUse)
    (found : barrierLookup ((observed p profile initial a b pre).toGraph rf co sc)
      returning id=some (point,use)) : use.validCount := by
  obtain ⟨_,_,_,_,_,useEq⟩:=
    graph_barrier_source returning p profile initial a b pre rf co sc id point use found
  rw [useEq]
  trivial

/-- All SIX original full-CTA protocol fields on this actual complete graph.
Inactive threads use the actual ret exemption; active threads supply actual
same-generation arrival IDs. No Consistent or barrier rules are assumed. -/
theorem observed_barrier_protocol (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat) (pre : Pre p initial a b)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat) :
    ((observed p profile initial a b pre).toGraph rf co sc).FullCTABarrierRules (geometry p)
      (sourceBarrierMatching (observed p profile initial a b pre)) where
  resourceBounds:=by
    intro id point use found
    obtain ⟨_,_,_,_,_,useEq⟩:=
      graph_barrier_source false p profile initial a b pre rf co sc id point use found
    rw [useEq]
    decide
  ownArrival:=by
    intro id point use found
    obtain ⟨thread,active,slice,side,pointEq,useEq,idEq⟩:=
      graph_barrier_source_identity true p profile initial a b pre rf co sc id point use found
    let c : ActiveInput p:=⟨initial,a,b,pre,thread,active⟩
    rw [pointEq,useEq,idEq]
    refine ⟨sourceBarrierId false p profile c slice side,?_,source_barrier_pair_po p profile c slice side rf co sc⟩
    exact ⟨sourceBarrierPoint p thread slice.val side false,⟨0,none,true⟩,
      source_barrier_found false p profile c slice side rf co sc,rfl,rfl,
      (source_barrier_id_generation false p profile c slice side rf co sc).trans
        (source_barrier_id_generation true p profile c slice side rf co sc).symm⟩
  uniqueArrival:=by
    intro first second firstPoint secondPoint firstUse secondUse firstHere secondHere sameThread _ sameGeneration
    exact graph_barrier_matching_unique false p profile initial a b pre rf co sc
      first second firstPoint secondPoint firstUse secondUse firstHere secondHere sameThread sameGeneration
  generationOrder:=by
    intro first second firstPoint secondPoint firstUse secondUse firstHere secondHere _ _ ordered
    exact graph_barrier_generation_order false p profile initial a b pre rf co sc
      first second firstPoint secondPoint firstUse secondUse firstHere secondHere ordered
  ready:=by
    intro id point use found _ tid member _
    obtain ⟨thread,active,slice,side,pointEq,useEq,idEq⟩:=
      graph_barrier_source_identity true p profile initial a b pre rf co sc id point use found
    let c : ActiveInput p:=⟨initial,a,b,pre,thread,active⟩
    rw [useEq,idEq]
    change tid∈(geometry p).threadCoords.map (geometry p).threadId at member
    obtain ⟨peer,_,rfl⟩:=List.mem_map.mp member
    cases activity : tileInactive p peer p.m p.n with
    | true=>
      right
      exact inactive_exited_before_generation p profile initial a b pre rf co sc peer activity
        (sourceBarrierMatching (observed p profile initial a b pre)) 0 _
    | false=>
      left
      let peerInput : ActiveInput p:=⟨initial,a,b,pre,peer,activity⟩
      refine ⟨sourceBarrierId false p profile peerInput slice side,
        sourceBarrierPoint p peer slice.val side false,⟨0,none,true⟩,
        source_barrier_found false p profile peerInput slice side rf co sc,rfl,rfl,?_⟩
      exact (source_barrier_id_generation false p profile peerInput slice side rf co sc).trans
        (source_barrier_id_generation true p profile c slice side rf co sc).symm
  namedCountReady:=by
    intro id point use n found countEq
    obtain ⟨_,_,_,_,_,useEq,_⟩:=
      graph_barrier_source_identity true p profile initial a b pre rf co sc id point use found
    rw [useEq] at countEq
    cases countEq
  pairedReturn:=by
    intro id point use found
    obtain ⟨thread,active,slice,side,pointEq,useEq,idEq⟩:=
      graph_barrier_source_identity true p profile initial a b pre rf co sc id point use found
    let c : ActiveInput p:=⟨initial,a,b,pre,thread,active⟩
    rw [pointEq,useEq,idEq]
    refine ⟨rfl,rfl,sourceBarrierId false p profile c slice side,
      source_barrier_found false p profile c slice side rf co sc,?_⟩
    exact (source_barrier_id_generation false p profile c slice side rf co sc).trans
      (source_barrier_id_generation true p profile c slice side rf co sc).symm

#print axioms graph_full_barrier_count
#print axioms observed_barrier_protocol
end AmpereTiledMatmul.Witness
