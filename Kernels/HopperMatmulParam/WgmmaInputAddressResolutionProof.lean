import Kernels.HopperMatmulParam.WgmmaRecordOperandsProof
namespace HopperMatmulParam
open PTX.Model
set_option maxHeartbeats 6000000
set_option maxRecDepth 32768

theorem shared_operand_address_resolves
    (p : Params) (initial : InitialMemory) (thread : ThreadCoord (geometry p))
    (address : BitVec 64) (bound : address.toNat < 2^32) :
    (memory p initial).addressing.resolve ((geometry p).threadId thread) .sharedCTA address =
      some ⟨.shared ((geometry p).threadId thread).cta,address⟩ := by
  have unchanged : AddressWidth.b32.truncate address = address := by
    change BitVec.ofNat 64 (address.toNat % 2^32) = address
    rw [Nat.mod_eq_of_lt bound]
    simp
  change some (⟨.shared ((geometry p).threadId thread).cta,AddressWidth.b32.truncate address⟩ : ByteAddress) = _
  rw [unchanged]

theorem a_operand_address_resolves
    (p : Params) (initial : InitialMemory) (thread : ThreadCoord (geometry p))
    (counter : BitVec 32) (element : Fin 8) :
    let address := wgmmaOperandByteAddress (tileDescriptor (aBufferStart (stageIndex counter)))
      .b16 (wgmmaMajorFromTranspose false)
      (wgmma64A (wgmmaThreadLane ((geometry p).threadId thread)) element).row.val
      (wgmma64A (wgmmaThreadLane ((geometry p).threadId thread)) element).column.val
    (memory p initial).addressing.resolve ((geometry p).threadId thread) .sharedCTA address =
      some ⟨.shared ((geometry p).threadId thread).cta,address⟩ := by
  apply shared_operand_address_resolves
  change (wgmmaOperandByteAddress _ .b16 .k _ _).toNat < 2^32
  rw [a_operand_tma_address p counter]
  let lane := wgmmaThreadLane ((geometry p).threadId thread)
  let index : Fin 1024 := ⟨(wgmma64A lane element).row.val*16+(wgmma64A lane element).column.val,by
    have row := (wgmma64A lane element).row.isLt
    have col := (wgmma64A lane element).column.isLt
    omega⟩
  have bounds := (a_tma_shared_bounds p (stageIndex counter) index).2.1
  have stageBound := (stageIndex counter).isLt
  change ((aMap p).sharedByte (descriptorDecodeBytes (aBufferStart (stageIndex counter))) index.val).toNat < 2^32
  omega

theorem b_operand_address_resolves
    (p : Params) (initial : InitialMemory) (thread : ThreadCoord (geometry p))
    (counter : BitVec 32) (piece : Fin (multiplySpec.n.val+1)) :
    let address := wgmmaOperandByteAddress (tileDescriptor (bBufferStart (stageIndex counter)))
      .b16 (wgmmaMajorFromTranspose false)
      (wgmma64B multiplySpec.n (wgmmaThreadLane ((geometry p).threadId thread)) piece).column.val
      (wgmma64B multiplySpec.n (wgmmaThreadLane ((geometry p).threadId thread)) piece).row.val
    (memory p initial).addressing.resolve ((geometry p).threadId thread) .sharedCTA address =
      some ⟨.shared ((geometry p).threadId thread).cta,address⟩ := by
  apply shared_operand_address_resolves
  change (wgmmaOperandByteAddress _ .b16 .k _ _).toNat < 2^32
  rw [b_operand_tma_address p counter (wgmmaThreadLane ((geometry p).threadId thread)) piece]
  let lane := wgmmaThreadLane ((geometry p).threadId thread)
  let index : Fin 128 := ⟨(wgmma64B multiplySpec.n lane piece).column.val*16+
      (wgmma64B multiplySpec.n lane piece).row.val,by
    have row := (wgmma64B multiplySpec.n lane piece).row.isLt
    have col : (wgmma64B multiplySpec.n lane piece).column.val < 8 :=
      (wgmma64B multiplySpec.n lane piece).column.isLt
    omega⟩
  have bounds := (b_tma_shared_bounds p (stageIndex counter) index).2.1
  have stageBound := (stageIndex counter).isLt
  change ((bMap p).sharedByte (descriptorDecodeBytes (bBufferStart (stageIndex counter))) index.val).toNat < 2^32
  omega

#print axioms a_operand_address_resolves
#print axioms b_operand_address_resolves
end HopperMatmulParam
