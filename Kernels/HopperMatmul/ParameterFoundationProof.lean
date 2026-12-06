import Kernels.HopperMatmul.Kernel
namespace HopperMatmul
open PTX.Model
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192
abbrev ParameterSlot := Fin 4
def slotOffset (slot : ParameterSlot) : Nat := 8*slot.val
def slotSize (slot : ParameterSlot) : Nat := if slot.val<3 then 8 else 4
def slotType (slot : ParameterSlot) : ScalarType :=
  if slot.val<3 then .unsigned .w64 else .unsigned .w32
def slotDst (slot : ParameterSlot) : Nat :=
  if slot.val<3 then 20+slot.val else 4
def parameterLoad (slot : ParameterSlot) : ScalarLoad :=
  ⟨slotType slot,.param,⟨.weak,none,.generic⟩,slotDst slot,
    ⟨.immediate (.bits 64 (BitVec.ofNat 64 (slotOffset slot))),0⟩⟩
def parameterAccess (p : Params) (slot : ParameterSlot) (encoded : EncodedScalar)
    (hsize : encoded.size=slotSize slot) : MemoryAccess SymbolicByte :=
  ⟨⟨.kernelParam p.launch.device p.launch.grid,BitVec.ofNat 64 (slotOffset slot),
      encoded.size,encoded.positive,by rw [hsize];fin_cases slot <;> decide⟩,encoded.bytes⟩
def parameterResult (p : Params) (thread : ThreadCoord (geometry p)) (s : MachineState)
    (slot : ParameterSlot) (value : Scalar) (encoded : EncodedScalar)
    (hsize : encoded.size=slotSize slot) : MachineState :=
  ((s.emitMemory (geometry p) thread
    ⟨.gpuThread ((geometry p).threadId thread),.load,⟨.weak,none,.generic⟩,
      some (parameterAccess p slot encoded hsize),none⟩).advance).write
    (slotDst slot) value
structure ParameterArgument (slot : ParameterSlot) where
  value : Scalar
  encoded : EncodedScalar
  size : encoded.size=slotSize slot
  typed : (slotType slot).accepts value
  encoding : encodeMemoryValue (slotType slot) value=some encoded
def parameterPrefix (p : Params) (thread : ThreadCoord (geometry p))
    (answers : ∀ slot,ParameterArgument slot) : Nat → MachineState
  | 0=>MachineState.initial (geometry p) thread
  | n+1=>
    let previous:=parameterPrefix p thread answers n
    if h : n<4 then
      let slot : ParameterSlot:=⟨n,h⟩
      let answer:=answers slot
      parameterResult p thread previous slot answer.value answer.encoded answer.size
    else previous
noncomputable abbrev runState (p : Params) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (steps : Nat) :=
  MachineState.run program (geometry p) thread profile (memory p) O steps

theorem parameter_byte_resolves (p : Params) (slot : ParameterSlot)
    (encoded : EncodedScalar) (hsize : encoded.size=slotSize slot)
    (i : Fin encoded.size) :
    (memory p).layout ((parameterAccess p slot encoded hsize).footprint.byteAt i)=
      some ⟨3,slotOffset slot+i.val⟩ := by
  have hi : i.val<slotSize slot := by simpa only [←hsize] using i.isLt
  have ho : slotOffset slot+i.val<28 := by fin_cases slot <;> simp [slotSize,slotOffset] at * <;> omega
  have hm : (slotOffset slot+i.val)%18446744073709551616=slotOffset slot+i.val :=
    Nat.mod_eq_of_lt (by omega)
  have hoff : (BitVec.ofNat 64 (slotOffset slot)).toNat=slotOffset slot := by fin_cases slot <;> decide
  simp [memory,parameterAccess,Footprint.byteAt,BitVec.add_def,hoff,BitVec.toNat_ofNat,hm,ho]

theorem truncate64 (value : BitVec 64) : AddressWidth.b64.truncate value=value := by
  simp [AddressWidth.truncate,AddressWidth.bits,Nat.mod_eq_of_lt value.isLt,BitVec.ofNat_toNat]

theorem parameter_access_valid (p : Params) (thread : ThreadCoord (geometry p))
    (slot : ParameterSlot) (encoded : EncodedScalar) (hsize : encoded.size=slotSize slot) :
    MachineState.makeMemoryAccess (memory p) ((geometry p).threadId thread) .param
      (BitVec.ofNat 64 (slotOffset slot)) encoded encoded.size=
      .ok (parameterAccess p slot encoded hsize) := by
  apply MachineState.makeMemoryAccess_of_valid (hinput := by rfl) (memory p) ((geometry p).threadId thread) .param
    (BitVec.ofNat 64 (slotOffset slot)) encoded encoded.size
    ⟨.kernelParam p.launch.device p.launch.grid,BitVec.ofNat 64 (slotOffset slot)⟩
  · simp [memory,AddressModel.resolve,AddressModel.directTarget,AddressWidths.forSpace,
      truncate64,geometry,LaunchGeometry.threadId]
  · exact encoded.positive
  · rw [hsize];fin_cases slot <;> decide
  · change (BitVec.ofNat 64 (slotOffset slot)).toNat%encoded.size=0
    rw [hsize];fin_cases slot <;> decide
  · intro i
    have hm : ((slotOffset slot)+i.val)%18446744073709551616=(slotOffset slot)+i.val := by
      apply Nat.mod_eq_of_lt
      have hi : i.val<slotSize slot := by simpa only [←hsize] using i.isLt
      fin_cases slot <;> simp [slotOffset,slotSize] at * <;> omega
    have hi64 : i.val%18446744073709551616=i.val := Nat.mod_eq_of_lt (by omega)
    simp [memory,AddressModel.footprintMatches,AddressModel.resolve,AddressModel.directTarget,
      AddressWidths.forSpace,truncate64,geometry,LaunchGeometry.threadId,Footprint.byteAt,
      BitVec.add_def,hm,hi64]
  · intro i
    change ((memory p).layout ((parameterAccess p slot encoded hsize).footprint.byteAt i)).isSome=true
    rw [parameter_byte_resolves p slot encoded hsize i];rfl

theorem parameter_encoding_size (slot : ParameterSlot) (value : Scalar) (encoded : EncodedScalar)
    (ht : (slotType slot).accepts value) (he : encodeMemoryValue (slotType slot) value=some encoded) :
    encoded.size=slotSize slot := by
  fin_cases slot <;> cases value <;>
    simp_all [slotType,slotSize,ScalarType.accepts,encodeMemoryValue,encodeBitScalar,encodeInteger]
  all_goals rw [←he];simp_all [IntegerWidth.bytes,IntegerWidth.bits,FloatFormat.bytes]
  all_goals cases ht;rfl
def expectedParameterValue (p : Params) (slot : ParameterSlot) : Scalar :=
  match slot.val with
  | 0=>.bits 64 p.mapA | 1=>.bits 64 p.mapB | 2=>.bits 64 p.c | _=>.bits 32 p.slices

def parameterArguments (p : Params) (slot : ParameterSlot) : ParameterArgument slot :=
  match slot with
  | ⟨0,_⟩=>⟨.bits 64 p.mapA,encodeInteger .w64 p.mapA,rfl,rfl,rfl⟩
  | ⟨1,_⟩=>⟨.bits 64 p.mapB,encodeInteger .w64 p.mapB,rfl,rfl,rfl⟩
  | ⟨2,_⟩=>⟨.bits 64 p.c,encodeInteger .w64 p.c,rfl,rfl,rfl⟩
  | ⟨3,_⟩=>⟨.bits 32 p.slices,encodeInteger .w32 p.slices,rfl,rfl,rfl⟩
  | ⟨n+4,h⟩=>False.elim (by omega)

end HopperMatmul
