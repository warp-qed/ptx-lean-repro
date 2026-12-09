import Common.Proof.Correspondence.ConflictSpecification

namespace PTX.Model.Tests.ConflictMapping
open PTX.Model

/-- Deliberately unmapped ByteGraph boundary. This is not a successful
execution or a complete candidate. It checks why allocation is essential
to the virtual/physical conflict correspondence. -/
def access : MemoryAccess Nat :=
  ⟨⟨.global 0,0,1,by decide,by decide⟩,fun _=>0⟩
def writer : MemoryOperation Nat :=
  ⟨.gpuThread ⟨⟨⟨0,0,0⟩,0⟩,0,0⟩,.store,⟨.weak,none,.generic⟩,none,some access⟩
def reader : MemoryOperation Nat :=
  ⟨.gpuThread ⟨⟨⟨0,0,0⟩,1⟩,0,0⟩,.load,⟨.weak,none,.generic⟩,some access,none⟩
def graph : ByteGraph Nat :=
  ⟨fun _=>none,fun _=>0,fun id=>if id=0 then some writer else
    if id=1 then some reader else none,fun _ _ _=>False,fun _ _ _=>False,none⟩

theorem unmapped_virtual_conflict : graph.VirtualConflictSpecification 0 1 := by
  refine ⟨by decide,?_,Or.inl ⟨writer,access,rfl,rfl⟩⟩
  exact ⟨writer,reader,access,access,rfl,rfl,Or.inr rfl,Or.inl rfl,
    ⟨.global 0,0⟩,by decide,by decide⟩

theorem unmapped_no_physical_conflict : ¬graph.conflict 0 1 := by
  rintro ⟨byte,_,_,facets⟩
  rcases facets with ⟨⟨value,op,_,a,_,address,_,mapping⟩,_⟩ |
    ⟨_,value,op,_,a,_,address,_,mapping⟩
  all_goals cases mapping

/-- Actual successful access creation cannot emit the missing-allocation
component used above. No Oracle/value correctness assumption is needed. -/
theorem successful_access_has_a_mapped_byte
    (environment : MemoryEnvironment) (thread : ThreadId)
    (space : AddressSpace) (raw : BitVec 64) (payload : EncodedScalar)
    (alignment : Nat) (result : MemoryAccess SymbolicByte)
    (success : MachineState.makeMemoryAccess environment thread space raw payload alignment=.ok result) :
    ∃ address byte,result.footprint.contains address ∧ environment.layout address=some byte := by
  have allocated:=MachineState.makeMemoryAccess_allocated environment thread
    space raw payload alignment result success
  let first : Fin result.footprint.size:=⟨0,result.footprint.positive⟩
  have inside : result.footprint.contains (result.footprint.byteAt first) := by
    exact result.footprint.at_mem first
  obtain ⟨byte,mapping⟩:=allocated _ inside
  exact ⟨_,byte,inside,mapping⟩

#print axioms unmapped_virtual_conflict
#print axioms unmapped_no_physical_conflict
#print axioms successful_access_has_a_mapped_byte
end PTX.Model.Tests.ConflictMapping
