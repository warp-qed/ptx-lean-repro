import Kernels.MoEPipeline.Arena

namespace MoEPipeline
open PTX.Model
set_option autoImplicit false

/-- An actual arena mapping records a unique buffer and exact byte offset.
This concerns this concrete arena;it does not assume all PTX layouts are
injective or exclude aliases from the public model. -/
theorem Arena.global_layout_origin (arena : Arena) (address : ByteAddress) (byte : PhysicalByte)
    (resolved : arena.globalLayout address=some byte) :
    ∃ buffer : Buffer,address.space=.global arena.device ∧
      address.offset.toNat=(arena.pointer buffer).toNat+byte.offset ∧
      byte.allocation=allocation buffer := by
  cases space : address.space with
  | global device=>
    simp only [Arena.globalLayout,space] at resolved
    split at resolved
    next deviceSame=>
      obtain ⟨buffer,lower,upper,physical⟩:=arena.locate_sound address.offset.toNat byte resolved
      have offset:=congrArg PhysicalByte.offset physical
      have identity:=congrArg PhysicalByte.allocation physical
      refine ⟨buffer,by rw [deviceSame],?_,identity⟩
      change byte.offset=address.offset.toNat-(arena.pointer buffer).toNat at offset
      omega
    next=>cases resolved
  | _=>simp [Arena.globalLayout,space] at resolved

theorem Arena.global_layout_injective (arena : Arena) (left right : ByteAddress) (byte : PhysicalByte)
    (mappedLeft : arena.globalLayout left=some byte)
    (mappedRight : arena.globalLayout right=some byte) : left=right := by
  obtain ⟨leftBuffer,leftSpace,leftOffset,leftAllocation⟩:=arena.global_layout_origin left byte mappedLeft
  obtain ⟨rightBuffer,rightSpace,rightOffset,rightAllocation⟩:=arena.global_layout_origin right byte mappedRight
  have sameBuffer:=allocation_injective (leftAllocation.symm.trans rightAllocation)
  subst rightBuffer
  have spaces:=leftSpace.trans rightSpace.symm
  have offsets:=leftOffset.trans rightOffset.symm
  rcases left with ⟨ls,lo⟩
  rcases right with ⟨rs,ro⟩
  change ls=rs at spaces
  change lo.toNat=ro.toNat at offsets
  cases spaces
  have sameOffset:=BitVec.eq_of_toNat_eq offsets
  cases sameOffset
  rfl

#print axioms Arena.global_layout_origin
#print axioms Arena.global_layout_injective
end MoEPipeline
