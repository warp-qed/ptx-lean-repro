import Kernels.HopperMatmulParam.SharedCopyAddressProof
namespace HopperMatmulParam
open PTX.Model
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768

def sharedPhysicalAddress (p : Params) (byte : PhysicalByte) : ByteAddress :=
  ⟨.shared ((geometry p).threadId (coord p 0)).cta,BitVec.ofNat 64 byte.offset⟩

/-- This kernel launches one CTA and gives shared storage a single direct
physical layout. A real access to a physical shared byte therefore retains
its unique virtual address; no alias-fence shortcut is assumed. -/
theorem shared_access_canonical_endpoint
    (p : Params) (initial : InitialMemory) (thread : ThreadCoord (geometry p))
    (raw : BitVec 64) (payload : EncodedScalar) (access : MemoryAccess SymbolicByte)
    (made : MachineState.makeMemoryAccess (memory p initial) ((geometry p).threadId thread)
      .sharedCTA raw payload payload.size=.ok access)
    (byte : PhysicalByte) (value : SymbolicByte)
    (physical : access.atPhysical (memory p initial).layout byte value) :
    (memory p initial).layout (sharedPhysicalAddress p byte)=some byte ∧
      access.footprint.contains (sharedPhysicalAddress p byte) := by
  obtain ⟨address,resolved,spaceEq,rest⟩:=MachineState.makeMemoryAccess_sound
    (memory p initial) ((geometry p).threadId thread) .sharedCTA raw payload payload.size access made
  have projected:=congrArg (Option.map ByteAddress.space) resolved
  change some (MemorySpace.shared ((geometry p).threadId thread).cta)=some address.space at projected
  have accessSpace : access.footprint.space=.shared ((geometry p).threadId (coord p 0)).cta := by
    rw [spaceEq,←Option.some.inj projected,thread_cta p thread,thread_cta p (coord p 0)]
  obtain ⟨virtual,readValue,layout⟩:=physical
  have contains : access.footprint.contains virtual := by
    by_contra missing
    simp [MemoryAccess.atAddress,missing] at readValue
  have virtualSpace : virtual.space=.shared ((geometry p).threadId (coord p 0)).cta :=
    contains.1.trans accessSpace
  have form : (memory p initial).layout virtual=
      if virtual.offset.toNat < 4624 then some ⟨6,virtual.offset.toNat⟩ else none := by
    simp [memory,virtualSpace,thread_cta]
  rw [form] at layout
  have offsetEq : virtual.offset.toNat=byte.offset := by
    split at layout
    · exact congrArg PhysicalByte.offset (Option.some.inj layout)
    · cases layout
  have virtualEq : virtual=sharedPhysicalAddress p byte := by
    rcases virtual with ⟨space,offset⟩
    change space=.shared ((geometry p).threadId (coord p 0)).cta at virtualSpace
    change offset.toNat=byte.offset at offsetEq
    subst space
    change (⟨_,offset⟩ : ByteAddress)=⟨_,BitVec.ofNat 64 byte.offset⟩
    congr 1
    apply BitVec.eq_of_toNat_eq
    change offset.toNat=byte.offset%(2^64)
    rw [←offsetEq,Nat.mod_eq_of_lt offset.isLt]
  refine ⟨?_,?_⟩
  · rw [←virtualEq]
    rw [form]
    exact layout
  · rw [←virtualEq]
    exact contains

#print axioms shared_access_canonical_endpoint
end HopperMatmulParam
