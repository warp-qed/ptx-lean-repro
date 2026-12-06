import Kernels.HopperMatmul.WitnessBufferAccessProof
import Kernels.HopperMatmul.WgmmaRecordOperandsProof
namespace HopperMatmul
open PTX.Model
set_option maxHeartbeats 6000000
set_option maxRecDepth 32768

/-- Keep the source's actual 32-bit shared address width. Only proven small
operand addresses pass through unchanged; no 64-bit reinterpretation is used. -/
theorem actual_shared_operand_resolves (p : Params) (thread : ThreadCoord (geometry p))
    (address : BitVec 64) (small : address.toNat < 2^32) :
    (memory p).addressing.resolve ((geometry p).threadId thread) .sharedCTA address=
      some ⟨.shared ((geometry p).threadId thread).cta,address⟩:=by
  change some (⟨.shared ((geometry p).threadId thread).cta,AddressWidth.b32.truncate address⟩:ByteAddress)=
    some (⟨.shared ((geometry p).threadId thread).cta,address⟩:ByteAddress)
  rw [Witness.truncate32_fixed address small]

theorem actual_wgmma_a_address_small (p : Params) (stage : Fin 2) (lane : Fin 128) (element : Fin 8) :
    (wgmmaOperandByteAddress (tileDescriptor (aBufferStart stage)) .b16 .k
      (wgmma64A lane element).row.val (wgmma64A lane element).column.val).toNat < 2^32:=by
  let index : Fin 1024:=⟨(wgmma64A lane element).row.val*16+(wgmma64A lane element).column.val,by
    have row:=(wgmma64A lane element).row.isLt
    have column:=(wgmma64A lane element).column.isLt
    omega⟩
  have stageEq : stageIndex (BitVec.ofNat 32 stage.val)=stage:=by fin_cases stage <;> decide
  have addressEq:=a_operand_tma_address p (BitVec.ofNat 32 stage.val) lane element
  rw [stageEq] at addressEq
  rw [addressEq]
  change ((aMap p).sharedByte (descriptorDecodeBytes (aBufferStart stage)) index.val).toNat < 2^32
  have bounds:=a_tma_shared_bounds p stage index
  have stageBound:=stage.isLt
  omega

theorem actual_wgmma_b_address_small (p : Params) (stage : Fin 2) (lane : Fin 128) (piece : Fin 1) :
    (wgmmaOperandByteAddress (tileDescriptor (bBufferStart stage)) .b16 .k
      (wgmma64B multiplySpec.n lane piece).column.val (wgmma64B multiplySpec.n lane piece).row.val).toNat < 2^32:=by
  let index : Fin 128:=⟨(wgmma64B multiplySpec.n lane piece).column.val*16+(wgmma64B multiplySpec.n lane piece).row.val,by
    have column : (wgmma64B multiplySpec.n lane piece).column.val < 8:=(wgmma64B multiplySpec.n lane piece).column.isLt
    have row:=(wgmma64B multiplySpec.n lane piece).row.isLt
    omega⟩
  have stageEq : stageIndex (BitVec.ofNat 32 stage.val)=stage:=by fin_cases stage <;> decide
  have addressEq:=b_operand_tma_address p (BitVec.ofNat 32 stage.val) lane piece
  rw [stageEq] at addressEq
  rw [addressEq]
  change ((bMap p).sharedByte (descriptorDecodeBytes (bBufferStart stage)) index.val).toNat < 2^32
  have bounds:=b_tma_shared_bounds p stage index
  have stageBound:=stage.isLt
  omega

#print axioms actual_shared_operand_resolves
#print axioms actual_wgmma_a_address_small
#print axioms actual_wgmma_b_address_small
end HopperMatmul
