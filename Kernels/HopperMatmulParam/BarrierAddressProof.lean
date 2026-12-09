import Common.Proof.Execution.Memory.MemoryAccessRules
import Kernels.HopperMatmulParam.GeometryProof
namespace HopperMatmulParam
open PTX.Model
set_option maxHeartbeats 2000000

def barrierOffset (stage : Fin 2) : Nat := 4608+8*stage.val
def barrierPointer (stage : Fin 2) : BitVec 64 := BitVec.ofNat 64 (barrierOffset stage)
def barrierCheck : EncodedScalar := ⟨8,by decide,fun _=>.bits 0⟩
def barrierAccess (p : Params) (thread : ThreadCoord (geometry p))
    (stage : Fin 2) : MemoryAccess SymbolicByte :=
  ⟨⟨.shared ((geometry p).threadId thread).cta,barrierPointer stage,8,by decide,
    by fin_cases stage <;> decide⟩,barrierCheck.bytes⟩

theorem barrier_offset_range (stage : Fin 2) :
    4608≤barrierOffset stage ∧ barrierOffset stage+8≤4624 := by
  unfold barrierOffset
  have h:=stage.isLt
  omega

theorem barrier_pointer_nat (stage : Fin 2) :
    (barrierPointer stage).toNat=barrierOffset stage := by
  have bounds:=barrier_offset_range stage
  change barrierOffset stage%18446744073709551616=barrierOffset stage
  exact Nat.mod_eq_of_lt (by omega)

theorem barrier_truncate32 (stage : Fin 2) :
    AddressWidth.b32.truncate (barrierPointer stage)=barrierPointer stage := by
  fin_cases stage <;> decide

theorem barrier_byte_resolves (p : Params) (initial : InitialMemory) (thread : ThreadCoord (geometry p))
    (stage : Fin 2) (byte : Fin 8) :
    (memory p initial).layout ((barrierAccess p thread stage).footprint.byteAt byte)=
      some ⟨6,barrierOffset stage+byte.val⟩ := by
  have bounds:=barrier_offset_range stage
  have hbyte:=byte.isLt
  have hm : (barrierOffset stage+byte.val)%18446744073709551616=
      barrierOffset stage+byte.val := Nat.mod_eq_of_lt (by omega)
  have hbyte64 : byte.val%18446744073709551616=byte.val := Nat.mod_eq_of_lt (by omega)
  have hbound : barrierOffset stage+byte.val<4624 := by omega
  simp [memory,barrierAccess,Footprint.byteAt,thread_cta,BitVec.add_def,
    barrier_pointer_nat,BitVec.toNat_ofNat,hbyte64,hm,hbound]

theorem barrier_access_valid (p : Params) (initial : InitialMemory) (thread : ThreadCoord (geometry p))
    (stage : Fin 2) :
    MachineState.makeMemoryAccess (memory p initial) ((geometry p).threadId thread) .sharedCTA
      (barrierPointer stage) barrierCheck 8=.ok (barrierAccess p thread stage) := by
  apply MachineState.makeMemoryAccess_of_valid (hinput := by rfl) (memory p initial) ((geometry p).threadId thread)
    .sharedCTA (barrierPointer stage) barrierCheck 8
    ⟨.shared ((geometry p).threadId thread).cta,barrierPointer stage⟩
  · simp [memory,AddressModel.resolve,AddressModel.directTarget,AddressWidths.forSpace,
      barrier_truncate32]
  · decide
  · rw [barrier_pointer_nat]
    fin_cases stage <;> decide
  · rw [barrier_pointer_nat]
    fin_cases stage <;> decide
  · intro byte
    have bounds:=barrier_offset_range stage
    have hb : byte.val<8 := byte.isLt
    have hm : (barrierOffset stage+byte.val)%18446744073709551616=
        barrierOffset stage+byte.val := Nat.mod_eq_of_lt (by omega)
    have hbyte64 : byte.val%18446744073709551616=byte.val := Nat.mod_eq_of_lt (by omega)
    have trunc : AddressWidth.b32.truncate
        (barrierPointer stage+BitVec.ofNat 64 byte.val)=
        barrierPointer stage+BitVec.ofNat 64 byte.val := by
      apply BitVec.eq_of_toNat_eq
      simp [AddressWidth.truncate,AddressWidth.bits,BitVec.toNat_ofNat,BitVec.add_def,
        barrier_pointer_nat,hbyte64,hm,Nat.mod_eq_of_lt (show barrierOffset stage+byte.val<4294967296 by omega)]
    simp [memory,AddressModel.footprintMatches,AddressModel.resolve,AddressModel.directTarget,
      AddressWidths.forSpace,Footprint.byteAt,barrier_truncate32,trunc]
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.add_def,BitVec.toNat_ofNat,barrier_pointer_nat,hbyte64,hm]
  · intro byte
    rcases byte with ⟨index,hi⟩
    have h := barrier_byte_resolves p initial thread stage ⟨index,hi⟩
    have result := congrArg Option.isSome h
    simpa only [barrierAccess,barrierCheck,Option.isSome_some] using result

#print axioms barrier_offset_range
#print axioms barrier_pointer_nat
#print axioms barrier_truncate32
#print axioms barrier_byte_resolves
#print axioms barrier_access_valid
end HopperMatmulParam
