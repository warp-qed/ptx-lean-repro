import Tests.Execution.TensorMapHistory.WriteInventoryProof
import Tests.Execution.TensorMapHistory.LayoutProof
namespace PTX.Model.Tests.TensorMapHistory
set_option maxRecDepth 65536
set_option maxHeartbeats 4000000
attribute [local irreducible] history

theorem shared_address_preserved (profile : MachineProfile) (first second : BitVec 64)
    (slot : Fin 2) (word : BitVec 64) (i : Fin 8) :
    memoryPlan.layout (history profile first second) 1 (memory 1).layout
      ((sharedAccess slot word).footprint.byteAt i)=some ⟨6,8*slot.val+i.val⟩ := by
  have localAddress : (memory 1).layout ((sharedAccess slot word).footprint.byteAt i)=
      some ⟨6,8*slot.val+i.val⟩:=by fin_cases slot <;> fin_cases i <;> rfl
  unfold SequentialMemoryPlan.layout
  rw [localAddress]
  exact private_resolution profile first second 1 ⟨6,8*slot.val+i.val⟩
    (Or.inr ⟨rfl,Or.inr rfl⟩)

theorem descriptor_physical_iff (profile : MachineProfile) (first second : BitVec 64)
    (stage grid : Nat) (map : TensorMap2D) (byte : PhysicalByte) (value : SymbolicByte) :
    (descriptorAccess map).atPhysical
      (memoryPlan.layout (history profile first second) stage (memory grid).layout) byte value ↔
      ∃ i : Fin 128,byte=⟨0,i.val⟩ ∧ value=.tensorMapFragment map i := by
  rw [MemoryAccess.atPhysical_iff_index]
  constructor
  · rintro ⟨i,located,payload⟩
    change memoryPlan.layout (history profile first second) stage (memory grid).layout
      (descriptorSite i).address=some byte at located
    have actual:=descriptor_address_preserved profile first second stage grid i
    have equal:=actual.symm.trans located
    exact ⟨i,(Option.some.inj equal).symm,payload.symm⟩
  · rintro ⟨i,rfl,rfl⟩
    exact ⟨i,descriptor_address_preserved profile first second stage grid i,rfl⟩

theorem shared_physical_iff (profile : MachineProfile) (first second : BitVec 64)
    (slot : Fin 2) (word : BitVec 64) (byte : PhysicalByte) (value : SymbolicByte) :
    (sharedAccess slot word).atPhysical
      (memoryPlan.layout (history profile first second) 1 (memory 1).layout) byte value ↔
      ∃ i : Fin 8,byte=⟨6,8*slot.val+i.val⟩ ∧ value=integerBytes 8 word i := by
  rw [MemoryAccess.atPhysical_iff_index]
  constructor
  · rintro ⟨i,located,payload⟩
    have actual:=shared_address_preserved profile first second slot word i
    have equal:=actual.symm.trans located
    exact ⟨i,(Option.some.inj equal).symm,payload.symm⟩
  · rintro ⟨i,rfl,rfl⟩
    exact ⟨i,shared_address_preserved profile first second slot word i,rfl⟩

/-- The exact three write facets have disjoint physical byte ranges. The
128B descriptor replacement remains non-atomic and retains its read facet. -/
theorem actual_write_bytes (w : ConsistencyWitness) (profile : MachineProfile)
    (first second : BitVec 64) (id : Nat) (byte : PhysicalByte) (value : SymbolicByte)
    (written : (w.graph (.stream (history profile first second) memoryPlan)).toByteGraph.writes id byte value) :
    (id=4 ∧ ∃ i : Fin 128,byte=⟨0,i.val⟩ ∧ value=.tensorMapFragment newMap i) ∨
      (id=179 ∧ ∃ i : Fin 8,byte=⟨6,i.val⟩ ∧ value=integerBytes 8 first i) ∨
      (id=181 ∧ ∃ i : Fin 8,byte=⟨6,8+i.val⟩ ∧ value=integerBytes 8 second i) := by
  obtain ⟨op,selected,access,facet,physical⟩:=written
  change (w.graph (.stream (history profile first second) memoryPlan)).memory? id=some op at selected
  have inventory : ((w.graph (.stream (history profile first second) memoryPlan)).memory? id).bind
      (fun operation=>operation.write)=some access:=by rw [selected];exact facet
  rcases actual_write_facet w profile first second id access inventory with
    ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · have layout:=graph_producer_layout w profile first second ⟨4,by decide⟩
    change (w.graph (.stream (history profile first second) memoryPlan)).layoutAt 4=_ at layout
    change (descriptorAccess newMap).atPhysical
      ((w.graph (.stream (history profile first second) memoryPlan)).layoutAt 4) byte value at physical
    rw [layout] at physical
    exact Or.inl ⟨rfl,(descriptor_physical_iff profile first second 0 0 newMap byte value).mp physical⟩
  · have layout:=graph_consumer_layout w profile first second ⟨11,by decide⟩
    change (w.graph (.stream (history profile first second) memoryPlan)).layoutAt 179=_ at layout
    change (sharedAccess ⟨0,by decide⟩ first).atPhysical
      ((w.graph (.stream (history profile first second) memoryPlan)).layoutAt 179) byte value at physical
    rw [layout] at physical
    obtain ⟨i,located,payload⟩:=(shared_physical_iff profile first second ⟨0,by decide⟩ first byte value).mp physical
    exact Or.inr (Or.inl ⟨rfl,i,by simpa only [Fin.val_zero,Nat.mul_zero,Nat.zero_add] using located,payload⟩)
  · have layout:=graph_consumer_layout w profile first second ⟨13,by decide⟩
    change (w.graph (.stream (history profile first second) memoryPlan)).layoutAt 181=_ at layout
    change (sharedAccess ⟨1,by decide⟩ second).atPhysical
      ((w.graph (.stream (history profile first second) memoryPlan)).layoutAt 181) byte value at physical
    rw [layout] at physical
    obtain ⟨i,located,payload⟩:=(shared_physical_iff profile first second ⟨1,by decide⟩ second byte value).mp physical
    exact Or.inr (Or.inr ⟨rfl,i,located,payload⟩)

theorem history_single_writer (profile : MachineProfile) (first second : BitVec 64) :
    ∀ x y byte vx vy,(baseGraph profile first second).toByteGraph.writes x byte vx →
      (baseGraph profile first second).toByteGraph.writes y byte vy → x=y ∧ vx=vy := by
  intro x y byte vx vy left right
  let w : ConsistencyWitness:=
    {historyWitness profile first second with rf:=fun _ _ _=>False,co:=fun _ _ _=>False}
  have leftI:=actual_write_bytes w profile first second x byte vx left
  have rightI:=actual_write_bytes w profile first second y byte vy right
  rcases leftI with ⟨rfl,i,locatedI,rfl⟩ | ⟨rfl,i,locatedI,rfl⟩ | ⟨rfl,i,locatedI,rfl⟩ <;>
    rcases rightI with ⟨rfl,j,locatedJ,rfl⟩ | ⟨rfl,j,locatedJ,rfl⟩ | ⟨rfl,j,locatedJ,rfl⟩
  all_goals have equal : PhysicalByte.mk _ _=PhysicalByte.mk _ _:=locatedI.symm.trans locatedJ
  all_goals simp only [PhysicalByte.mk.injEq] at equal
  all_goals try omega
  all_goals
    have index : i=j:=Fin.ext (by omega)
    subst j
    exact ⟨rfl,rfl⟩

#print axioms actual_write_bytes
#print axioms history_single_writer
end PTX.Model.Tests.TensorMapHistory
