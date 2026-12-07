import Kernels.HopperMatmulParam.SharedCopyAddressEndpointProof
namespace HopperMatmulParam
open PTX.Model
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768

/-- Direct shared layout facts for an actual recorded access. This applies
equally to real WGMMA reads and TMA writes, with no fabricated constructor. -/
theorem shared_physical_facet
    (p : Params) (initial : InitialMemory) (access : MemoryAccess SymbolicByte)
    (raw : BitVec 64)
    (space : access.footprint.space=.shared ((geometry p).threadId (coord p 0)).cta)
    (base : access.footprint.base=raw) (size : access.footprint.size=2)
    (byte : PhysicalByte) (value : SymbolicByte)
    (physical : access.atPhysical (memory p initial).layout byte value) :
    byte.allocation=6 ∧ raw.toNat ≤ byte.offset ∧ byte.offset < raw.toNat+2 ∧
      (memory p initial).layout (sharedPhysicalAddress p byte)=some byte ∧
      access.footprint.contains (sharedPhysicalAddress p byte) := by
  obtain ⟨virtual,readValue,layout⟩:=physical
  have contains : access.footprint.contains virtual := by
    by_contra missing
    simp [MemoryAccess.atAddress,missing] at readValue
  have virtualSpace : virtual.space=.shared ((geometry p).threadId (coord p 0)).cta :=
    contains.1.trans space
  have form : (memory p initial).layout virtual=
      if virtual.offset.toNat < 4624 then some ⟨6,virtual.offset.toNat⟩ else none := by
    simp [memory,virtualSpace,thread_cta]
  rw [form] at layout
  have physicalEq : (⟨6,virtual.offset.toNat⟩ : PhysicalByte)=byte := by
    split at layout
    · exact Option.some.inj layout
    · cases layout
  have offsetEq:=congrArg PhysicalByte.offset physicalEq
  change virtual.offset.toNat=byte.offset at offsetEq
  have allocation : byte.allocation=6 := (congrArg PhysicalByte.allocation physicalEq).symm
  have bounds:=contains.2
  rw [base,size] at bounds
  have lower : raw.toNat ≤ byte.offset := by rw [←offsetEq];exact bounds.1
  have upper : byte.offset < raw.toNat+2 := by rw [←offsetEq];exact bounds.2
  have virtualEq : virtual=sharedPhysicalAddress p byte := by
    rcases virtual with ⟨actualSpace,offset⟩
    change actualSpace=.shared ((geometry p).threadId (coord p 0)).cta at virtualSpace
    change offset.toNat=byte.offset at offsetEq
    subst actualSpace
    change (⟨_,offset⟩ : ByteAddress)=⟨_,BitVec.ofNat 64 byte.offset⟩
    congr 1
    apply BitVec.eq_of_toNat_eq
    change offset.toNat=byte.offset%(2^64)
    rw [←offsetEq,Nat.mod_eq_of_lt offset.isLt]
  refine ⟨allocation,lower,upper,?_,?_⟩
  · rw [←virtualEq,form]
    exact layout
  · rw [←virtualEq]
    exact contains

#print axioms shared_physical_facet
end HopperMatmulParam
