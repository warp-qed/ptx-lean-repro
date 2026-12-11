import Common.Proof.Values.Integer16FrameRules
import Common.Proof.Execution.Memory.LoadSourceRules
import cutlass.Bug0007CtaReduce.SourceProof

namespace Cutlass.Bug0007CtaReduce
open PTX.Model
set_option maxHeartbeats 4000000

def slotAddress (slot : Fin 4) : ByteAddress := ⟨.kernelParam 0 0, parameterOffset slot⟩

def parameterLoad (slot : Fin 4) (dst : Register) : ScalarLoad :=
  ⟨.unsigned .w64, .param, ⟨.weak, none, .generic⟩, dst,
    ⟨.immediate (.bits 64 (parameterOffset slot)), 0⟩⟩

def parameterResult (s : MachineState) (t : Tid) (slot : Fin 4)
    (dst : Register) (value : BitVec 64) : MachineState :=
  let op : MemoryOperation SymbolicByte :=
    ⟨.gpuThread (thread t), .load, ⟨.weak, none, .generic⟩, some (parameterAccess slot value), none⟩
  let result := (s.emitMemory geometry (coord t) op).advance
  result.write dst (.bits 64 value)

theorem parameter_byte_resolves (p : Params) (slot : Fin 4) (value : BitVec 64) (i : Fin 8) :
    (memory p).layout ((parameterAccess slot value).footprint.byteAt i) =
      some ⟨4, 8 * slot.val + i.val⟩ := by
  have hs := slot.isLt
  have hi := i.isLt
  have hbound : 8 * slot.val + i.val < 32 := by omega
  have hm : (8 * slot.val + i.val) % 18446744073709551616 = 8 * slot.val + i.val :=
    Nat.mod_eq_of_lt (by omega)
  simp [memory, parameterAccess, Footprint.byteAt, parameterOffset_nat, BitVec.toNat_ofNat, hm, hbound]

theorem parameter_access_valid (p : Params) (t : Tid) (slot : Fin 4) (value : BitVec 64) :
    MachineState.makeMemoryAccess (memory p) (thread t) .param (parameterOffset slot)
      ⟨8, by decide, integerBytes 8 value⟩ 8 = .ok (parameterAccess slot value) := by
  apply MachineState.makeMemoryAccess_of_valid (hinput := by rfl) (memory p) (thread t) .param
    (parameterOffset slot) _ 8 ⟨.kernelParam 0 0, parameterOffset slot⟩
  · simp [memory, AddressModel.resolve, AddressModel.directTarget, AddressWidths.forSpace,
      truncate64, thread, geometry, coord, LaunchGeometry.threadId]
  · decide
  · rw [parameterOffset_nat]; have hs := slot.isLt; omega
  · rw [parameterOffset_nat]; omega
  · intro i
    have hi : i.val < 8 := i.isLt
    have him : i.val % 18446744073709551616 = i.val := Nat.mod_eq_of_lt (by omega)
    simp [memory, AddressModel.resolve, AddressModel.directTarget,
      AddressWidths.forSpace, truncate64, thread, geometry, coord, LaunchGeometry.threadId,
      Footprint.byteAt, BitVec.add_def, parameterOffset_nat, him]
  · intro i
    change ((memory p).layout ((parameterAccess slot value).footprint.byteAt i)).isSome = true
    rw [parameter_byte_resolves p slot value i]
    rfl

theorem parameter_image_byte (p : Params) (slot : Fin 4) (i : Fin 8) :
    (memory p).entryParameters
      ⟨(slotAddress slot).space, (slotAddress slot).offset + BitVec.ofNat 64 i.val⟩ =
      some (integerBytes 8 (parameterPointer p slot.val) i) := by
  fin_cases slot <;> fin_cases i <;>
    simp [memory, EntryParameters.imageOfBytes, slotAddress, parameterOffset, parameterByte, geometry,
      parameterPointer, integerBytes, bitBytes]

theorem direct_parameter_bytes (p : Params) (slot : Fin 4) :
    EntryParameters.readBytes (memory p).entryParameters (slotAddress slot) 8 (by decide) =
      some ⟨8, by decide, integerBytes 8 (parameterPointer p slot.val)⟩ :=
  EntryParameters.readBytes_of_image (memory p).entryParameters (slotAddress slot)
    ⟨8, by decide, integerBytes 8 (parameterPointer p slot.val)⟩
    (by change (parameterOffset slot).toNat + 8 ≤ 2^64; rw [parameterOffset_nat]; have h := slot.isLt; omega)
    (parameter_image_byte p slot)

theorem direct_parameter_value (p : Params) (slot : Fin 4) :
    EntryParameters.readValue (memory p).entryParameters (slotAddress slot) (.unsigned .w64) =
      some (.bits 64 (parameterPointer p slot.val),
        ⟨8, by decide, integerBytes 8 (parameterPointer p slot.val)⟩) := by
  have decoded : EntryParameters.decodePayload (.unsigned .w64)
      ⟨8, by decide, integerBytes 8 (parameterPointer p slot.val)⟩ =
      some (.bits 64 (parameterPointer p slot.val)) :=
    EntryParameters.decodePayload_unsigned .w64 (parameterPointer p slot.val)
  unfold EntryParameters.readValue
  change (EntryParameters.readBytes (memory p).entryParameters (slotAddress slot) 8 (by decide) >>= fun payload =>
    EntryParameters.decodePayload (.unsigned .w64) payload >>= fun value => some (value, payload)) = _
  rw [direct_parameter_bytes]
  dsimp only [bind, Option.bind]
  rw [decoded]

theorem direct_parameter_source (p : Params) (t : Tid) (O : Oracle) (query : Nat) (slot : Fin 4) :
    MachineState.readLoadValue (memory p) (thread t) O query .param
      (parameterOffset slot) (.unsigned .w64) = .ok (.bits 64 (parameterPointer p slot.val)) := by
  have resolved : (memory p).addressing.resolve (thread t) .param (parameterOffset slot) =
      some (slotAddress slot) := by
    simp [memory, AddressModel.resolve, AddressModel.directTarget, AddressWidths.forSpace,
      truncate64, thread, geometry, coord, LaunchGeometry.threadId, slotAddress]
  simp only [MachineState.readLoadValue, ↓reduceIte, resolved, bind, Except.bind]
  change (match EntryParameters.readValue (memory p).entryParameters (slotAddress slot) (.unsigned .w64) with
    | some (value, _) => Except.ok value
    | none => Except.error (MachineFault.memory "missing or malformed kernel launch parameter")) = _
  rw [direct_parameter_value]

theorem actual_parameter_load (p : Params) (s : MachineState) (t : Tid)
    (slot : Fin 4) (dst : Register) (value : BitVec 64) (O : Oracle)
    (fixed : value = parameterPointer p slot.val) :
    s.evalLoad geometry (coord t) (memory p) O (parameterLoad slot dst) =
      .ok (parameterResult s t slot dst value) := by
  subst value
  have he : encodeMemoryValue (.unsigned .w64) (.bits 64 (parameterPointer p slot.val)) =
      some ⟨8, by decide, integerBytes 8 (parameterPointer p slot.val)⟩ := rfl
  have ha := parameter_access_valid p t slot (parameterPointer p slot.val)
  dsimp [thread] at ha
  have source := direct_parameter_source p t O s.query slot
  dsimp [thread] at source
  simp [MachineState.evalLoad, parameterLoad, MachineState.memoryPointer, MachineState.pointerBits,
    MachineState.operand, source, he, ordinaryMemorySemanticsIn,
    MemoryOperation.wellFormed, MemoryAttributes.wellFormed, ha, parameterResult,
    MachineState.loadNextQuery, MachineState.emitMemory, MachineState.write,
    pure, bind, Except.bind, Except.pure]
  all_goals simp [thread, MachineState.advance]
  all_goals exact MachineState.writeMemoryValue_of_noninteger16 _ _ _ _ rfl

theorem successful_parameter_load (p : Params) (s next : MachineState) (t : Tid)
    (slot : Fin 4) (dst : Register) (O : Oracle)
    (h : s.evalLoad geometry (coord t) (memory p) O (parameterLoad slot dst) = .ok next) :
    ∃ value : BitVec 64, value = parameterPointer p slot.val ∧
      next = parameterResult s t slot dst value := by
  refine ⟨parameterPointer p slot.val, rfl, ?_⟩
  exact Except.ok.inj (h.symm.trans (actual_parameter_load p s t slot dst _ O rfl))

theorem cvta_global_fromGeneric_identity (p : Params) (s : MachineState) (t : Tid)
    (dst src : Register) (raw : BitVec 64)
    (hreg : s.registers src = some (.bits 64 raw)) :
    s.evalAddressConversion geometry (coord t) (memory p)
      ⟨.fromGeneric, .global, .b64, dst, .register src⟩ =
      .ok (s.advance.write dst (.bits 64 raw)) := by
  have hconv : (memory p).addressing.convertAddress (geometry.threadId (coord t))
      .fromGeneric .global raw = .ok raw := by
    have hcta : (geometry.threadId (coord t)).cta.cluster.device = 0 := by
      simp [geometry, coord, LaunchGeometry.threadId]
    simp only [AddressModel.convertAddress, AddressModel.cvtaFromGeneric,
      AddressModel.cvtaOrdinaryTargetSpace, AddressModel.resolve, AddressModel.matchingWindows,
      memory, AddressModel.directTarget, AddressWidths.forSpace, truncate64, hcta]
    simp [pure, Except.pure]
  dsimp only [MachineState.evalAddressConversion, MachineState.operand, MachineState.bits, AddressWidth.bits]
  rw [hreg]
  have hcast : ∀ (h : 64 = 64), BitVec.cast h raw = raw := fun h => BitVec.eq_of_toNat_eq (by simp)
  simp [hcast, hconv, raw.isLt, bind, Except.bind, pure, Except.pure, Except.mapError]

#print axioms parameter_image_byte
#print axioms direct_parameter_source
#print axioms actual_parameter_load
#print axioms successful_parameter_load
#print axioms cvta_global_fromGeneric_identity
end Cutlass.Bug0007CtaReduce
