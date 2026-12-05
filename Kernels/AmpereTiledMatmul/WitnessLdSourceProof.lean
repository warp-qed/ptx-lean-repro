import Kernels.AmpereTiledMatmul.WitnessLdMatchingProof

namespace AmpereTiledMatmul.Witness
open PTX.Model
open Verification
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

theorem ld_event_point (g : ExecutionGraph SymbolicByte) (id : Nat)
    (point : ProgramPoint) (record : LdMatrixRecord)
    (found : g.ldMatrix? id=some (point,record)) :
    (g.event? id).bind ldEventPoint=some point := by
  unfold ExecutionGraph.ldMatrix? at found
  cases actual : g.event? id with
  | none=>simp only [actual] at found;cases found
  | some item=>
    rcases item with ⟨origin,kind⟩
    cases origin <;> cases kind <;> simp_all [ldEventPoint]

theorem ld_id_unique_of_projection (g : ExecutionGraph SymbolicByte)
    (unique : (ldPoints g.events).Nodup) (x y : Nat)
    (point : ProgramPoint) (rx ry : LdMatrixRecord)
    (first : g.ldMatrix? x=some (point,rx))
    (second : g.ldMatrix? y=some (point,ry)) : x=y := by
  have hx:=ld_event_point g x point rx first
  have hy:=ld_event_point g y point ry second
  have hpairs:=List.pairwise_filterMap.mp
    (show List.Pairwise (fun p q : ProgramPoint=>p≠q)
      (g.events.filterMap ldEventPoint) from unique)
  cases hxe : g.event? x with
  | none=>simp [hxe] at hx
  | some ex=>
    cases hye : g.event? y with
    | none=>simp [hye] at hy
    | some ey=>
      simp only [hxe,Option.bind_some] at hx
      simp only [hye,Option.bind_some] at hy
      obtain ⟨hxb,hxval⟩:=List.getElem?_eq_some_iff.mp hxe
      obtain ⟨hyb,hyval⟩:=List.getElem?_eq_some_iff.mp hye
      by_contra different
      rcases Nat.lt_or_gt_of_ne different with less|greater
      · have bad:=hpairs.rel_getElem_of_lt hxb hyb less
        rw [hxval,hyval] at bad
        exact bad point hx point hy rfl
      · have bad:=hpairs.rel_getElem_of_lt hyb hxb greater
        rw [hyval,hxval] at bad
        exact bad point hy point hx rfl

/-- Reverse coverage of every actual ldMatrix control, including all whole
graph threads and observer/boundary events; no consistency premises. -/
theorem graph_ld_source_point (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat) (pre : Pre p initial a b)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (id : Nat) (point : ProgramPoint) (record : LdMatrixRecord)
    (found : ((observed p profile initial a b pre).toGraph rf co sc).ldMatrix? id=some (point,record)) :
    ∃ (thread : ThreadCoord (geometry p)) (active : tileInactive p thread p.m p.n=false)
      (slice : Fin (p.k.toNat/16)) (side : Bool),
      point=sourceLdPoint p ⟨initial,a,b,pre,thread,active⟩ slice side := by
  let e:=observed p profile initial a b pre
  have projection:=ld_event_point (e.toGraph rf co sc) id point record found
  have projected : point∈ldPoints e.events:=by
    cases actual : (e.toGraph rf co sc).event? id with
    | none=>simp [actual] at projection
    | some event=>
      have eventMember : event∈e.events:=List.mem_iff_getElem?.mpr ⟨id,actual⟩
      have selected : ldEventPoint event=some point:=by
        simpa only [actual,Option.bind_some] using projection
      exact List.mem_filterMap.mpr ⟨event,eventMember,selected⟩
  change point∈ldPoints (observed p profile initial a b pre).events at projected
  rw [observed_ld_projection] at projected
  obtain ⟨thread,_,member⟩:=List.mem_flatMap.mp projected
  cases active : tileInactive p thread p.m p.n with
  | true=>
    simp only [activeLdPoints,active,↓reduceIte] at member
    exact False.elim (List.not_mem_nil member)
  | false=>
    simp only [activeLdPoints,active,↓reduceIte] at member
    obtain ⟨slice,bound,either⟩:=source_ld_points_cases p thread (p.k.toNat/16) point member
    rcases either with first|second
    · exact ⟨thread,active,⟨slice,bound⟩,false,first⟩
    · exact ⟨thread,active,⟨slice,bound⟩,true,second⟩

theorem source_ld_record_identity (p : Params) (profile : MachineProfile)
    (c : ActiveInput p) (slice : Fin (p.k.toNat/16)) (side : Bool)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (id : Nat) (record : LdMatrixRecord)
    (found : ((observed p profile c.initial c.a c.b c.pre).toGraph rf co sc).ldMatrix? id=
      some (sourceLdPoint p c slice side,record)) :
    id=sourceLdId p profile c slice side ∧ record=sourceLdRecord p c slice side := by
  let e:=observed p profile c.initial c.a c.b c.pre
  have canonical:=source_ld_found p profile c slice side rf co sc
  have idEq:=ld_id_unique_of_projection _ (observed_ld_projection_nodup p profile c.initial c.a c.b c.pre)
    id (sourceLdId p profile c slice side) (sourceLdPoint p c slice side)
      record (sourceLdRecord p c slice side) found canonical
  refine ⟨idEq,?_⟩
  change (e.toGraph rf co sc).ldMatrix? id=some (sourceLdPoint p c slice side,record) at found
  rw [idEq] at found
  exact congrArg Prod.snd (Option.some.inj (found.symm.trans canonical))

theorem graph_ld_source (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat) (pre : Pre p initial a b)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (id : Nat) (point : ProgramPoint) (record : LdMatrixRecord)
    (found : ((observed p profile initial a b pre).toGraph rf co sc).ldMatrix? id=some (point,record)) :
    ∃ (thread : ThreadCoord (geometry p)) (active : tileInactive p thread p.m p.n=false)
      (slice : Fin (p.k.toNat/16)) (side : Bool),
      let c : ActiveInput p:=⟨initial,a,b,pre,thread,active⟩
      point=sourceLdPoint p c slice side ∧ id=sourceLdId p profile c slice side ∧
        record=sourceLdRecord p c slice side := by
  obtain ⟨thread,active,slice,side,pointEq⟩:=
    graph_ld_source_point p profile initial a b pre rf co sc id point record found
  let c : ActiveInput p:=⟨initial,a,b,pre,thread,active⟩
  rw [pointEq] at found
  obtain ⟨idEq,recordEq⟩:=source_ld_record_identity p profile c slice side rf co sc id record found
  exact ⟨thread,active,slice,side,pointEq,idEq,recordEq⟩

#print axioms graph_ld_source_point
#print axioms source_ld_record_identity
#print axioms graph_ld_source
end AmpereTiledMatmul.Witness
