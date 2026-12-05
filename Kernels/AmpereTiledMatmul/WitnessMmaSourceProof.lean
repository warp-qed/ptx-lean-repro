import Kernels.AmpereTiledMatmul.WitnessMmaUniquenessProof

namespace AmpereTiledMatmul.Witness
open PTX.Model
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

/-- Every actual whole-graph MMA is identified with its interpreter source
record. There are no assumed collective laws or Consistent premises. -/
theorem graph_mma_source (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat) (pre : Pre p initial a b)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (id : Nat) (point : ProgramPoint) (record : Mma16816Record)
    (found : ((observed p profile initial a b pre).toGraph rf co sc).mma16816? id=some (point,record)) :
    ∃ (thread : ThreadCoord (geometry p)) (active : tileInactive p thread p.m p.n=false)
      (slice : Fin (p.k.toNat/16)),
      let c : ActiveInput p:=⟨initial,a,b,pre,thread,active⟩
      point=sourceMmaPoint p c slice ∧ id=(sourceMmaEvent p profile c slice).id ∧
        record=sourceMmaRecord p profile c slice := by
  obtain ⟨thread,slice,active,bound,pointEq⟩:=
    graph_mma_slice p profile initial a b pre rf co sc id point record found
  let c : ActiveInput p:=⟨initial,a,b,pre,thread,active⟩
  let index : Fin (p.k.toNat/16):=⟨slice,bound⟩
  have sourcePoint : point=sourceMmaPoint p c index:=pointEq
  rw [sourcePoint] at found
  obtain ⟨idEq,recordEq⟩:=source_mma_record_identity p profile c index rf co sc id record found
  exact ⟨thread,active,index,sourcePoint,idEq,recordEq⟩

theorem graph_mma_form (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat) (pre : Pre p initial a b)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (id : Nat) (point : ProgramPoint) (record : Mma16816Record)
    (found : ((observed p profile initial a b pre).toGraph rf co sc).mma16816? id=some (point,record)) :
    record.format.isHalf=true := by
  obtain ⟨thread,active,slice,_,_,recordEq⟩:=
    graph_mma_source p profile initial a b pre rf co sc id point record found
  rw [recordEq]
  rfl

theorem graph_mma_group_complete (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat) (pre : Pre p initial a b)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (id : Nat) (point : ProgramPoint) (record : Mma16816Record)
    (found : ((observed p profile initial a b pre).toGraph rf co sc).mma16816? id=some (point,record)) :
    ∃ group,((observed p profile initial a b pre).toGraph rf co sc).validMma16816Group
      (sourceMmaMatching (observed p profile initial a b pre)) id point record group ∧
      ∀ lane,(group.point lane).thread∈(geometry p).threads := by
  obtain ⟨thread,active,slice,pointEq,idEq,recordEq⟩:=
    graph_mma_source p profile initial a b pre rf co sc id point record found
  let c : ActiveInput p:=⟨initial,a,b,pre,thread,active⟩
  obtain ⟨valid,launched⟩:=source_mma_group_valid p profile c slice rf co sc
  refine ⟨sourceMmaGroup p profile c slice,?_,launched⟩
  rw [idEq,pointEq,recordEq]
  exact valid

#print axioms graph_mma_source
#print axioms graph_mma_form
#print axioms graph_mma_group_complete
end AmpereTiledMatmul.Witness
