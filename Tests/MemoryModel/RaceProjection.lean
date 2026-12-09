import Common.Proof.Correspondence.RaceSpecification

namespace PTX.Model.Tests.RaceProjection
open PTX.Model

/-- Mapped, well-formed relation-level boundary with explicitly supplied
byte cause. It is not a step-generated/full-Consistent or hardware witness. -/
def access : MemoryAccess Nat :=
  ⟨⟨.global 0,0,2,by decide,by decide⟩,fun _=>0⟩
def writer : MemoryOperation Nat :=
  ⟨.gpuThread ⟨⟨⟨0,0,0⟩,0⟩,0,0⟩,.store,⟨.weak,none,.generic⟩,none,some access⟩
def reader : MemoryOperation Nat :=
  ⟨.gpuThread ⟨⟨⟨0,0,0⟩,1⟩,0,0⟩,.load,⟨.weak,none,.generic⟩,some access,none⟩
def layout (a : ByteAddress) : Option PhysicalByte :=
  if a.space=.global 0 then some ⟨0,a.offset.toNat⟩ else none
def graph : ByteGraph Nat :=
  ⟨layout,fun _=>0,fun id=>if id=0 then some writer else
    if id=1 then some reader else none,fun _ _ _=>False,fun _ _ _=>False,none⟩
def po (_ _ : Nat) : Prop:=False
def cause (byte : PhysicalByte) (x y : Nat) : Prop :=
  byte=⟨0,0⟩ ∧ x=0 ∧ y=1

theorem represented_operations_well_formed :
    writer.wellFormed ∧ reader.wellFormed := by
  simp [writer,reader,MemoryOperation.wellFormed,MemoryAttributes.wellFormed]

theorem represented_access_is_mapped : access.footprint.allocated layout := by
  intro address inside
  exact ⟨⟨0,address.offset.toNat⟩,by simp [layout,inside.1,access]⟩

theorem second_byte_has_a_race : graph.raceAt po cause ⟨0,1⟩ 0 1 := by
  refine ⟨⟨by decide,?_,Or.inl ⟨⟨0,?_⟩,Or.inl ⟨0,?_⟩⟩⟩,?_,?_,?_⟩
  · exact ⟨writer,reader,access,access,rfl,rfl,Or.inr rfl,Or.inl rfl,
      ⟨.global 0,1⟩,by decide,by decide⟩
  · refine ⟨writer,rfl,access,rfl,⟨.global 0,1⟩,?_,rfl⟩
    exact access.atAddress_byteAt ⟨1,by decide⟩
  · refine ⟨reader,rfl,access,rfl,⟨.global 0,1⟩,?_,rfl⟩
    exact access.atAddress_byteAt ⟨1,by decide⟩
  · simp [cause]
  · simp [cause]
  · simp [ByteGraph.strong,graph,writer,reader,MemoryOperation.morallyStrong,
      po,MemoryAttributes.effectiveScope]

theorem projected_operation_is_ordered : ByteGraph.ByteUnionCause cause 0 1 :=
  ⟨⟨0,0⟩,rfl,rfl,rfl⟩

/-- Even complete virtual overlap and mapped legal operations do not make
the byte-race and projected-operation-race presentations equivalent. -/
theorem byte_race_without_projected_operation_race :
    graph.dataRace po cause 0 1 ∧ ¬graph.OperationRaceSpecification po cause 0 1 := by
  refine ⟨⟨⟨0,1⟩,second_byte_has_a_race⟩,?_⟩
  intro specification
  exact specification.2.1 projected_operation_is_ordered

#print axioms represented_operations_well_formed
#print axioms represented_access_is_mapped
#print axioms byte_race_without_projected_operation_race
end PTX.Model.Tests.RaceProjection
