import Kernels.HopperMatmulParam.TaggedSharedWriteProof
namespace HopperMatmulParam
open PTX.Model
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768

theorem shared_address_eq_canonical
    (p : Params) (initial : InitialMemory) (address : ByteAddress) (byte : PhysicalByte)
    (space : address.space=.shared ((geometry p).threadId (coord p 0)).cta)
    (layout : (memory p initial).layout address=some byte) :
    address=sharedPhysicalAddress p byte := by
  have form : (memory p initial).layout address=
      if address.offset.toNat < 4624 then some ⟨6,address.offset.toNat⟩ else none := by
    simp [memory,space,thread_cta]
  rw [form] at layout
  have actual : (⟨6,address.offset.toNat⟩ : PhysicalByte)=byte := by
    split at layout
    · exact Option.some.inj layout
    · cases layout
  have offsetEq:=congrArg PhysicalByte.offset actual
  rcases address with ⟨actualSpace,offset⟩
  change actualSpace=.shared ((geometry p).threadId (coord p 0)).cta at space
  change offset.toNat=byte.offset at offsetEq
  subst actualSpace
  change (⟨_,offset⟩ : ByteAddress)=⟨_,BitVec.ofNat 64 byte.offset⟩
  congr 1
  apply BitVec.eq_of_toNat_eq
  change offset.toNat=byte.offset%(2^64)
  rw [←offsetEq,Nat.mod_eq_of_lt offset.isLt]

theorem shared_access_value_at_physical_address
    (p : Params) (initial : InitialMemory) (access : MemoryAccess SymbolicByte)
    (space : access.footprint.space=.shared ((geometry p).threadId (coord p 0)).cta)
    (byte : PhysicalByte) (value : SymbolicByte)
    (physical : access.atPhysical (memory p initial).layout byte value) :
    access.atAddress (sharedPhysicalAddress p byte)=some value := by
  obtain ⟨address,readValue,layout⟩:=physical
  have contains : access.footprint.contains address := by
    by_contra missing
    simp [MemoryAccess.atAddress,missing] at readValue
  have actualSpace:=contains.1.trans space
  have equal:=shared_address_eq_canonical p initial address byte actualSpace layout
  simpa only [equal] using readValue

/-- A real shared writer has one byte value at one physical address. Shared
layout injectivity, rather than an arbitrary layout assumption, proves it. -/
theorem TaggedSharedWrite.unique_value
    {p : Params} {profile : MachineProfile} {initial : InitialMemory}
    {e : ObservedExecution (kernel p profile initial)} {w : ConsistencyWitness}
    {copies : SourceCopyInventory p profile initial e w} {id : Nat}
    {byte : PhysicalByte} {value : SymbolicByte}
    (tag : TaggedSharedWrite copies id byte value) :
    ∀ actual,(w.graph e).toByteGraph.writes id byte actual → actual=value := by
  intro actual written
  obtain ⟨operation,found,access,selected,physical⟩:=written
  have opEq:=Option.some.inj (found.symm.trans tag.found)
  subst operation
  have accessEq:=Option.some.inj (selected.symm.trans tag.selected)
  subst access
  have endpoint:=shared_access_canonical_endpoint p initial (coord p 0) _ tag.payload tag.access
    tag.made byte value tag.physical
  have space : tag.access.footprint.space=.shared ((geometry p).threadId (coord p 0)).cta :=
    endpoint.2.1.symm
  have known:=shared_access_value_at_physical_address p initial tag.access space byte value tag.physical
  have observed:=shared_access_value_at_physical_address p initial tag.access space byte actual physical
  exact Option.some.inj (observed.symm.trans known)

#print axioms shared_access_value_at_physical_address
#print axioms TaggedSharedWrite.unique_value
end HopperMatmulParam
