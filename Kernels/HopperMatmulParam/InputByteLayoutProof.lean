import Kernels.HopperMatmulParam.GlobalBufferLayoutProof
import Common.Proof.Execution.Memory.MemoryAccessRules
import Common.Proof.Execution.Memory.ParameterAddressRules
import Kernels.HopperMatmulParam.TensorMapProof
namespace HopperMatmulParam
open PTX.Model
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768

theorem pre_buffer_byte_layout_nat (p : Params) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (buffer : Buffer) (offset : Nat) (inside : offset<p.byteLength buffer) :
    (memory p initial).layout ⟨.global p.launch.device,BitVec.ofNat 64 ((p.pointer buffer).toNat+offset)⟩=
      some ⟨buffer.allocation,offset⟩ := by
  have addressEq : BitVec.ofNat 64 ((p.pointer buffer).toNat+offset)=
      p.pointer buffer+BitVec.ofNat 64 offset:=by
    apply BitVec.eq_of_toNat_eq
    rw [pre_buffer_byte_pointer_nat p initial a b pre buffer offset inside]
    have noWrap:=pre.noWrap buffer
    exact Nat.mod_eq_of_lt (by omega)
  rw [addressEq]
  exact pre_buffer_byte_layout p initial a b pre buffer offset inside

/-- A real global operand access inside an original buffer resolves each
payload byte to that buffer's physical offset. This connects actual TMA
source reads to original initial matrix storage. -/
theorem source_access_byte_layout (p : Params) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (thread : ThreadCoord (geometry p)) (buffer : Buffer) (offset : Nat)
    (payload : EncodedScalar) (access : MemoryAccess SymbolicByte)
    (span : offset+payload.size≤p.byteLength buffer)
    (made : MachineState.makeMemoryAccess (memory p initial) ((geometry p).threadId thread) .global
      (BitVec.ofNat 64 ((p.pointer buffer).toNat+offset)) payload payload.size=.ok access)
    (i : Fin access.footprint.size) :
    (memory p initial).layout (access.footprint.byteAt i)=some ⟨buffer.allocation,offset+i.val⟩ := by
  obtain ⟨address,resolved,spaceEq,baseEq,sizeEq,payloadEq,positive,rawAligned,aligned,matching,allocated⟩:=
    MachineState.makeMemoryAccess_sound (memory p initial) ((geometry p).threadId thread) .global _ _ payload.size access made
  have index : i.val<payload.size:=by simpa only [sizeEq] using i.isLt
  have inside : offset+i.val<p.byteLength buffer:=by omega
  have noWrap:=pre.noWrap buffer
  have rawSmall : (p.pointer buffer).toNat+offset<2^64:=by omega
  have byteSmall : i.val<2^64:=by omega
  have sumBits : BitVec.ofNat 64 ((p.pointer buffer).toNat+offset)+BitVec.ofNat 64 i.val=
      BitVec.ofNat 64 ((p.pointer buffer).toNat+(offset+i.val)):=by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.add_def,BitVec.toNat_ofNat,Nat.mod_eq_of_lt rawSmall,
      Nat.mod_eq_of_lt byteSmall,Nat.add_assoc]
  have byteAddress:=matching i
  simp only [memory,AddressModel.resolve,AddressWidths.forSpace,AddressModel.truncate64_eq,
    AddressModel.directTarget,geometry,LaunchGeometry.threadId] at byteAddress
  have actual : access.footprint.byteAt i=
      ⟨.global p.launch.device,BitVec.ofNat 64 ((p.pointer buffer).toNat+(offset+i.val))⟩:=by
    rw [sumBits] at byteAddress
    exact (Option.some.inj byteAddress).symm
  rw [actual]
  exact pre_buffer_byte_layout_nat p initial a b pre buffer (offset+i.val) inside

#print axioms pre_buffer_byte_layout_nat
#print axioms source_access_byte_layout
end HopperMatmulParam
