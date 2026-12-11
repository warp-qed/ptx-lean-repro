import Common.Proof.Values.Integer16FrameRules
import Common.Proof.Execution.Memory.LoadSourceRules
import Common.Proof.Execution.Trace.RunRules
import cutlass.Bug0065Umul128.SourceProof

namespace Cutlass.Bug0065Umul128
open PTX.Model
set_option maxHeartbeats 400000

@[simp] theorem put_self {α : Type} (regs : Nat → α) (dst : Nat) (v : α) :
    PTX.put regs dst v dst = v := by simp [PTX.put]

@[simp] theorem put_ne {α : Type} (regs : Nat → α) {dst r : Nat} (v : α) (hne : r ≠ dst) :
    PTX.put regs dst v r = regs r := by simp [PTX.put, hne]

@[simp] theorem machine_bits_self {n : Nat} (v : BitVec n) :
    MachineState.bits n (.bits n v) = .ok v := by
  simp [MachineState.bits]

theorem truncate64 (x : Word64) : AddressWidth.truncate .b64 x = x := by
  apply BitVec.eq_of_toNat_eq
  simp [AddressWidth.truncate, AddressWidth.bits, Nat.mod_eq_of_lt x.isLt]

theorem parameterOffset_nat (slot : Fin 4) : (parameterOffset slot).toNat = 8 * slot.val := by
  have hs := slot.isLt
  simp [parameterOffset, BitVec.toNat_ofNat]
  omega

def slotAddress (slot : Fin 4) : ByteAddress := ⟨.kernelParam 0 0, parameterOffset slot⟩

def paramAccess (slot : Fin 4) (v : Word64) : MemoryAccess SymbolicByte :=
  ⟨⟨.kernelParam 0 0, parameterOffset slot, 8, by decide, by rw [parameterOffset_nat]; have := slot.isLt; omega⟩,
    integerBytes 8 v⟩

def globalAccess (p : Params) (buf : Buffer) (hb : p.base buf + 8 ≤ 2^64) (v : Word64) :
    MemoryAccess SymbolicByte :=
  ⟨⟨.global 0, BitVec.ofNat 64 (p.base buf), 8, by decide, by
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : p.base buf < 2^64)]; omega⟩,
    integerBytes 8 v⟩

theorem param_byte_resolves (p : Params) (slot : Fin 4) (v : Word64) (i : Fin 8) :
    (memory p).layout ((paramAccess slot v).footprint.byteAt i) = some ⟨4, 8 * slot.val + i.val⟩ := by
  have hs := slot.isLt; have hi := i.isLt
  have hbound : 8 * slot.val + i.val < 32 := by omega
  have hm : (8 * slot.val + i.val) % 18446744073709551616 = 8 * slot.val + i.val :=
    Nat.mod_eq_of_lt (by omega)
  simp [memory, paramAccess, Footprint.byteAt, parameterOffset_nat, BitVec.toNat_ofNat, hm, hbound]

theorem param_access_valid (p : Params) (slot : Fin 4) (v : Word64) :
    MachineState.makeMemoryAccess (memory p) thread0 .param (parameterOffset slot)
      ⟨8, by decide, integerBytes 8 v⟩ 8 = .ok (paramAccess slot v) := by
  apply MachineState.makeMemoryAccess_of_valid (hinput := rfl) (memory p) thread0 .param
    (parameterOffset slot) _ 8 ⟨.kernelParam 0 0, parameterOffset slot⟩
  · simp [memory, AddressModel.resolve, AddressModel.directTarget, AddressWidths.forSpace,
      truncate64, thread0, geometry, coord0, LaunchGeometry.threadId]
  · decide
  · rw [parameterOffset_nat]; have := slot.isLt; omega
  · rw [parameterOffset_nat]; omega
  · intro i
    have hi : i.val < 8 := i.isLt
    have him : i.val % 18446744073709551616 = i.val := Nat.mod_eq_of_lt (by omega)
    simp [memory, AddressModel.resolve, AddressModel.directTarget, AddressWidths.forSpace,
      truncate64, thread0, geometry, coord0, LaunchGeometry.threadId,
      Footprint.byteAt, BitVec.add_def, parameterOffset_nat, him]
  · intro i
    change ((memory p).layout ((paramAccess slot v).footprint.byteAt i)).isSome = true
    rw [param_byte_resolves p slot v i]; rfl

theorem param_image_byte (p : Params) (slot : Fin 4) (i : Fin 8) :
    (memory p).entryParameters
      ⟨(slotAddress slot).space, (slotAddress slot).offset + BitVec.ofNat 64 i.val⟩ =
      some (integerBytes 8 (parameterPointer p slot.val) i) := by
  fin_cases slot <;> fin_cases i <;>
    simp [memory, EntryParameters.imageOfBytes, slotAddress, parameterOffset, parameterByte,
      geometry, parameterPointer, integerBytes, bitBytes]

theorem direct_param_value (p : Params) (slot : Fin 4) :
    EntryParameters.readValue (memory p).entryParameters (slotAddress slot) (.unsigned .w64) =
      some (.bits 64 (parameterPointer p slot.val),
        ⟨8, by decide, integerBytes 8 (parameterPointer p slot.val)⟩) := by
  have hbytes : EntryParameters.readBytes (memory p).entryParameters (slotAddress slot) 8 (by decide) =
      some ⟨8, by decide, integerBytes 8 (parameterPointer p slot.val)⟩ :=
    EntryParameters.readBytes_of_image (memory p).entryParameters (slotAddress slot)
      ⟨8, by decide, integerBytes 8 (parameterPointer p slot.val)⟩
      (by simp only [slotAddress, parameterOffset_nat]; have := slot.isLt; omega)
      (param_image_byte p slot)
  have hdec : EntryParameters.decodePayload (.unsigned .w64)
      ⟨8, by decide, integerBytes 8 (parameterPointer p slot.val)⟩ =
      some (.bits 64 (parameterPointer p slot.val)) :=
    EntryParameters.decodePayload_unsigned .w64 (parameterPointer p slot.val)
  unfold EntryParameters.readValue
  change (EntryParameters.readBytes (memory p).entryParameters (slotAddress slot) 8 (by decide) >>= fun payload =>
    EntryParameters.decodePayload (.unsigned .w64) payload >>= fun value => some (value, payload)) = _
  rw [hbytes]; dsimp only [bind, Option.bind]; rw [hdec]

theorem direct_param_source (p : Params) (O : Oracle) (query : Nat) (slot : Fin 4) :
    MachineState.readLoadValue (memory p) thread0 O query .param
      (parameterOffset slot) (.unsigned .w64) = .ok (.bits 64 (parameterPointer p slot.val)) := by
  have resolved : (memory p).addressing.resolve thread0 .param (parameterOffset slot) =
      some (slotAddress slot) := by
    simp [memory, AddressModel.resolve, AddressModel.directTarget, AddressWidths.forSpace,
      truncate64, thread0, geometry, coord0, LaunchGeometry.threadId, slotAddress]
  simp only [MachineState.readLoadValue, ↓reduceIte, resolved, bind, Except.bind]
  change (match EntryParameters.readValue (memory p).entryParameters (slotAddress slot) (.unsigned .w64) with
    | some (value, _) => Except.ok value
    | none => Except.error (MachineFault.memory "missing or malformed kernel launch parameter")) = _
  rw [direct_param_value]

theorem step_param_load (P : List Instruction) (p : Params) (profile : MachineProfile)
    (O : Oracle) (s : MachineState) (slot : Fin 4) (dst : Register)
    (hs : s.status = .running)
    (hf : P[s.pc]? = some ⟨none, .load ⟨.unsigned .w64, .param, ⟨.weak, none, .generic⟩, dst,
      ⟨.immediate (.bits 64 (parameterOffset slot)), 0⟩⟩⟩) :
    let op : MemoryOperation SymbolicByte :=
      ⟨.gpuThread thread0, .load, ⟨.weak, none, .generic⟩,
        some (paramAccess slot (parameterPointer p slot.val)), none⟩
    MachineState.tick P geometry coord0 profile (memory p) O s =
      ((s.emitMemory geometry coord0 op).advance).write dst (.bits 64 (parameterPointer p slot.val)) := by
  have he : encodeMemoryValue (.unsigned .w64) (.bits 64 (parameterPointer p slot.val)) =
      some ⟨8, by decide, integerBytes 8 (parameterPointer p slot.val)⟩ := rfl
  have ha := param_access_valid p slot (parameterPointer p slot.val)
  have hsrc := direct_param_source p O s.query slot
  dsimp [thread0] at ha hsrc
  simp only [MachineState.tick, hs, hf, MachineState.step, MachineState.evalOpcode]
  have hev : s.evalLoad geometry coord0 (memory p) O
      ⟨.unsigned .w64, .param, ⟨.weak, none, .generic⟩, dst,
        ⟨.immediate (.bits 64 (parameterOffset slot)), 0⟩⟩ =
      .ok (((s.emitMemory geometry coord0
        ⟨.gpuThread thread0, .load, ⟨.weak, none, .generic⟩,
          some (paramAccess slot (parameterPointer p slot.val)), none⟩).advance).write
        dst (.bits 64 (parameterPointer p slot.val))) := by
    simp [MachineState.evalLoad, MachineState.memoryPointer, MachineState.pointerBits,
      MachineState.operand, hsrc, he, ordinaryMemorySemanticsIn,
      MemoryOperation.wellFormed, MemoryAttributes.wellFormed, ha,
      MachineState.loadNextQuery, MachineState.emitMemory, MachineState.write,
      pure, bind, Except.bind, Except.pure, thread0, MachineState.advance]
    exact MachineState.writeMemoryValue_of_noninteger16 _ _ _ _ rfl
  rw [hev]

theorem step_cvta_global (P : List Instruction) (p : Params) (profile : MachineProfile)
    (O : Oracle) (s : MachineState) (dst src : Register) (raw : Word64)
    (hs : s.status = .running)
    (hf : P[s.pc]? = some ⟨none, .addressConversion ⟨.fromGeneric, .global, .b64, dst, .register src⟩⟩)
    (hr : s.registers src = some (.bits 64 raw)) :
    MachineState.tick P geometry coord0 profile (memory p) O s =
      s.advance.write dst (.bits 64 raw) := by
  have hconv : (memory p).addressing.convertAddress (geometry.threadId coord0)
      .fromGeneric .global raw = .ok raw := by
    have hcta : (geometry.threadId coord0).cta.cluster.device = 0 := by
      simp [geometry, coord0, LaunchGeometry.threadId]
    simp only [AddressModel.convertAddress, AddressModel.cvtaFromGeneric,
      AddressModel.cvtaOrdinaryTargetSpace, AddressModel.resolve, AddressModel.matchingWindows,
      memory, AddressModel.directTarget, AddressWidths.forSpace, truncate64, hcta]
    simp [pure, Except.pure]
  simp only [MachineState.tick, hs, hf, MachineState.step, MachineState.evalOpcode,
    MachineState.evalAddressConversion, MachineState.operand, hr, MachineState.bits, AddressWidth.bits]
  simp [hconv, raw.isLt, bind, Except.bind, pure, Except.pure, Except.mapError]

theorem global_access_valid (p : Params) (buf : Buffer)
    (noWrap : ∀ b, p.base b + 8 ≤ 2^64)
    (aligned : ∀ b, p.base b % 8 = 0)
    (disjoint : ∀ first last, first ≠ last →
      p.base first + 8 ≤ p.base last ∨ p.base last + 8 ≤ p.base first)
    (v : Word64) :
    MachineState.makeMemoryAccess (memory p) thread0 .global (BitVec.ofNat 64 (p.base buf))
      ⟨8, by decide, integerBytes 8 v⟩ 8 = .ok (globalAccess p buf (noWrap buf) v) := by
  have hb := noWrap buf
  have hal := aligned buf
  have hbase : (BitVec.ofNat 64 (p.base buf)).toNat = p.base buf := by
    simp only [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  apply MachineState.makeMemoryAccess_of_valid (hinput := rfl) (memory p) thread0 .global
    (BitVec.ofNat 64 (p.base buf)) _ 8 ⟨.global 0, BitVec.ofNat 64 (p.base buf)⟩
  · simp [memory, AddressModel.resolve, AddressModel.directTarget, AddressWidths.forSpace,
      truncate64, thread0, geometry, coord0, LaunchGeometry.threadId]
  · decide
  · simpa [hbase] using hal
  · simpa [hbase] using hal
  · intro i
    have hi : i.val < 8 := i.isLt
    have him : i.val % 18446744073709551616 = i.val := Nat.mod_eq_of_lt (by omega)
    simp [memory, AddressModel.resolve, AddressModel.directTarget, AddressWidths.forSpace,
      truncate64, thread0, geometry, coord0, LaunchGeometry.threadId,
      Footprint.byteAt, BitVec.add_def, hbase, him]
  · intro i
    have hi : i.val < 8 := i.isLt
    change ((memory p).layout ⟨.global 0, BitVec.ofNat 64 ((BitVec.ofNat 64 (p.base buf)).toNat + i.val)⟩).isSome = true
    rw [hbase, memory_global_buffer p noWrap disjoint buf i.val hi]; rfl

theorem global_param_alias_none (p : Params) (raw : Word64) :
    (memory p).addressing.parameterAliasOfGlobal thread0 raw = .ok none := by
  simp [AddressModel.parameterAliasOfGlobal, AddressModel.parameterAliasWindows, memory,
    pure, Except.pure]

theorem global_not_param (p : Params) (raw : Word64) :
    (memory p).addressing.entryParameterAddress thread0 .global raw = .ok none := by
  simp [AddressModel.entryParameterAddress, global_param_alias_none]

theorem global_check_param_write (p : Params) (buf : Buffer) (hb : p.base buf + 8 ≤ 2^64) (v : Word64) :
    MachineState.checkEntryParameterWrite (memory p) thread0 (globalAccess p buf hb v).footprint = .ok () := by
  simp only [MachineState.checkEntryParameterWrite, globalAccess, global_param_alias_none,
    Except.mapError, bind, Except.bind, pure, Except.pure]
  rfl

theorem step_global_load_u64_forward (P : List Instruction) (p : Params) (profile : MachineProfile)
    (O : Oracle) (s : MachineState) (buf : Buffer) (dst src : Register)
    (noWrap : ∀ b, p.base b + 8 ≤ 2^64) (aligned : ∀ b, p.base b % 8 = 0)
    (disjoint : ∀ first last, first ≠ last →
      p.base first + 8 ≤ p.base last ∨ p.base last + 8 ≤ p.base first)
    (v : Word64)
    (hs : s.status = .running)
    (hf : P[s.pc]? = some ⟨none, .load ⟨.unsigned .w64, .global, ⟨.weak, none, .generic⟩, dst, ⟨.register src, 0⟩⟩⟩)
    (hr : s.registers src = some (.bits 64 (BitVec.ofNat 64 (p.base buf))))
    (hO : O s.query = .scalar (.bits 64 v)) :
    let op : MemoryOperation SymbolicByte :=
      ⟨.gpuThread thread0, .load, ⟨.weak, none, .generic⟩, some (globalAccess p buf (noWrap buf) v), none⟩
    MachineState.tick P geometry coord0 profile (memory p) O s =
      ({ (s.emitMemory geometry coord0 op).advance with query := s.query + 1 }).write dst (.bits 64 v) := by
  have hp : s.memoryPointer geometry coord0 ⟨.register src, 0#32⟩ = .ok (BitVec.ofNat 64 (p.base buf)) := by
    simp [MachineState.memoryPointer, MachineState.pointerBits, MachineState.operand, hr,
      bind, Except.bind, pure, Except.pure]
  have ord := global_not_param p (BitVec.ofNat 64 (p.base buf))
  have ha := global_access_valid p buf noWrap aligned disjoint v
  dsimp [thread0] at ord ha
  simp only [MachineState.tick, hs, hf, MachineState.step, MachineState.evalOpcode]
  have he : encodeMemoryValue (.unsigned .w64) (.bits 64 v) =
      some ⟨8, by decide, integerBytes 8 v⟩ := rfl
  have hev : s.evalLoad geometry coord0 (memory p) O
      ⟨.unsigned .w64, .global, ⟨.weak, none, .generic⟩, dst, ⟨.register src, 0⟩⟩ =
      .ok (({ (s.emitMemory geometry coord0
        ⟨.gpuThread thread0, .load, ⟨.weak, none, .generic⟩,
          some (globalAccess p buf (noWrap buf) v), none⟩).advance
        with query := s.query + 1 }).write dst (.bits 64 v)) := by
    simp only [MachineState.evalLoad]
    simp [MachineState.readLoadValue, MachineState.loadNextQuery, hp, ord,
      MachineState.inputNextQuery, MachineState.readOracle, MachineState.requireLoadType,
      MachineState.requireType, ScalarType.accepts,
      IntegerWidth.bits, he, ha, hO, ordinaryMemorySemanticsIn, MemoryOperation.wellFormed,
      MemoryAttributes.wellFormed, pure, bind, Except.bind, Except.pure, Except.mapError, thread0]
    exact MachineState.writeMemoryValue_of_noninteger16 _ (.unsigned .w64) _ _ rfl
  rw [hev]

theorem step_global_load_u64_backward (P : List Instruction) (p : Params) (profile : MachineProfile)
    (O : Oracle) (s : MachineState) (buf : Buffer) (dst src : Register)
    (noWrap : ∀ b, p.base b + 8 ≤ 2^64) (aligned : ∀ b, p.base b % 8 = 0)
    (disjoint : ∀ first last, first ≠ last →
      p.base first + 8 ≤ p.base last ∨ p.base last + 8 ≤ p.base first)
    (hs : s.status = .running)
    (hf : P[s.pc]? = some ⟨none, .load ⟨.unsigned .w64, .global, ⟨.weak, none, .generic⟩, dst, ⟨.register src, 0⟩⟩⟩)
    (hr : s.registers src = some (.bits 64 (BitVec.ofNat 64 (p.base buf))))
    (hnf : (MachineState.tick P geometry coord0 profile (memory p) O s).status = .running) :
    ∃ v : Word64, O s.query = .scalar (.bits 64 v) ∧
      MachineState.tick P geometry coord0 profile (memory p) O s =
        ({ (s.emitMemory geometry coord0
            ⟨.gpuThread thread0, .load, ⟨.weak, none, .generic⟩, some (globalAccess p buf (noWrap buf) v), none⟩).advance
          with query := s.query + 1 }).write dst (.bits 64 v) := by
  have hok : ∃ next, s.evalLoad geometry coord0 (memory p) O
      ⟨.unsigned .w64, .global, ⟨.weak, none, .generic⟩, dst, ⟨.register src, 0⟩⟩ = .ok next := by
    simp only [MachineState.tick, hs, hf, MachineState.step, MachineState.evalOpcode] at hnf
    cases he : s.evalLoad geometry coord0 (memory p) O
        ⟨.unsigned .w64, .global, ⟨.weak, none, .generic⟩, dst, ⟨.register src, 0⟩⟩ with
    | ok next => exact ⟨next, rfl⟩
    | error err =>
      change (match s.evalLoad geometry coord0 (memory p) O
        ⟨.unsigned .w64, .global, ⟨.weak, none, .generic⟩, dst, ⟨.register src, 0⟩⟩ with
        | .ok state => state
        | .error reason => { s with status := .fault reason }).status = .running at hnf
      rw [he] at hnf
      simp at hnf
  obtain ⟨next, he⟩ := hok
  obtain ⟨raw, value, _, _, hptr, hread, htype, _, _, _, _, _, _, _⟩ :=
    MachineState.evalLoad_data_provenance s next geometry coord0 (memory p) O _ he
  have hp : s.memoryPointer geometry coord0 ⟨.register src, 0⟩ = .ok (BitVec.ofNat 64 (p.base buf)) := by
    simp [MachineState.memoryPointer, MachineState.pointerBits, MachineState.operand, hr,
      bind, Except.bind, pure, Except.pure]
  have hraw : raw = BitVec.ofNat 64 (p.base buf) := by
    have : Except.ok raw = Except.ok (BitVec.ofNat 64 (p.base buf)) := hptr.symm.trans hp
    injection this
  subst hraw
  have ord := global_not_param p (BitVec.ofNat 64 (p.base buf))
  dsimp [thread0] at ord
  have hO := MachineState.readLoadValue_oracle_of_nonparam
    (memory p) (geometry.threadId coord0) O s.query .global (BitVec.ofNat 64 (p.base buf))
    (.unsigned .w64) value (by decide) ord hread
  cases value with
  | bits w v =>
    have hw : w = 64 := by
      simpa [ScalarType.acceptsMemoryRead, ScalarType.accepts, IntegerWidth.bits] using htype
    subst hw
    exact ⟨v, hO, step_global_load_u64_forward P p profile O s buf dst src noWrap aligned disjoint v hs hf hr hO⟩
  | predicate _ | real _ _ | packedReal _ _ _ =>
    simp [ScalarType.acceptsMemoryRead, ScalarType.accepts] at htype

theorem step_global_store_u64 (P : List Instruction) (p : Params) (profile : MachineProfile)
    (O : Oracle) (s : MachineState) (buf : Buffer) (valReg addrReg : Register)
    (noWrap : ∀ b, p.base b + 8 ≤ 2^64) (aligned : ∀ b, p.base b % 8 = 0)
    (disjoint : ∀ first last, first ≠ last →
      p.base first + 8 ≤ p.base last ∨ p.base last + 8 ≤ p.base first)
    (v : Word64)
    (hs : s.status = .running)
    (hf : P[s.pc]? = some ⟨none, .store ⟨.unsigned .w64, .global, ⟨.weak, none, .generic⟩, .register valReg, ⟨.register addrReg, 0⟩⟩⟩)
    (hval : s.registers valReg = some (.bits 64 v))
    (haddrR : s.registers addrReg = some (.bits 64 (BitVec.ofNat 64 (p.base buf)))) :
    let op : MemoryOperation SymbolicByte :=
      ⟨.gpuThread thread0, .store, ⟨.weak, none, .generic⟩, none, some (globalAccess p buf (noWrap buf) v)⟩
    MachineState.tick P geometry coord0 profile (memory p) O s =
      (s.emitMemory geometry coord0 op).advance := by
  have hp : s.memoryPointer geometry coord0 ⟨.register addrReg, 0⟩ = .ok (BitVec.ofNat 64 (p.base buf)) := by
    simp [MachineState.memoryPointer, MachineState.pointerBits, MachineState.operand, haddrR,
      bind, Except.bind, pure, Except.pure]
  have hv : s.operand geometry coord0 (.register valReg) = .ok (.bits 64 v) := by
    simp [MachineState.operand, hval]
  have ha := global_access_valid p buf noWrap aligned disjoint v
  have hparm := global_check_param_write p buf (noWrap buf) v
  have hwr : ordinaryStoreWritable (globalAccess p buf (noWrap buf) v).footprint.space = true := rfl
  dsimp [thread0] at ha hparm
  simp only [MachineState.tick, hs, hf, MachineState.step, MachineState.evalOpcode]
  have hev : s.evalStore geometry coord0 (memory p)
      ⟨.unsigned .w64, .global, ⟨.weak, none, .generic⟩, .register valReg, ⟨.register addrReg, 0⟩⟩ =
      .ok ((s.emitMemory geometry coord0
        ⟨.gpuThread thread0, .store, ⟨.weak, none, .generic⟩, none,
          some (globalAccess p buf (noWrap buf) v)⟩).advance) := by
    have typed : MachineState.requireTransferType (.unsigned .w64) (.bits 64 v) = .ok (.bits 64 v) := rfl
    have enc : encodeMemoryValue (.unsigned .w64) (.bits 64 v) =
        some ⟨8, by decide, integerBytes 8 v⟩ := rfl
    simp only [MachineState.evalStore, hp, bind, Except.bind, hv, typed, enc]
    simp [ha, hwr, hparm, thread0, ordinaryMemorySemanticsIn,
      MemoryOperation.wellFormed, MemoryAttributes.wellFormed, pure, Except.pure]
  rw [hev]

theorem step_and_b64_imm (P : List Instruction) (p : Params) (profile : MachineProfile)
    (O : Oracle) (s : MachineState) (dst src : Register) (v imm : Word64)
    (hs : s.status = .running)
    (hf : P[s.pc]? = some ⟨none, .scalar (.integerBinary .bitAnd false .w64 dst (.register src) (.immediate (.bits 64 imm)))⟩)
    (hr : s.registers src = some (.bits 64 v)) :
    MachineState.tick P geometry coord0 profile (memory p) O s =
      s.advance.write dst (.bits 64 (v &&& imm)) := by
  simp [MachineState.tick, hs, hf, MachineState.step, MachineState.evalOpcode,
    MachineState.evalScalar, MachineState.operand, hr, machine_bits_self,
    IntegerWidth.bits, integerBinary, MachineState.chooseInteger,
    MachineState.writeIntegerResult, MachineProfile.retainInteger16,
    bind, Except.bind, pure, Except.pure]
  rfl

theorem step_or_b64 (P : List Instruction) (p : Params) (profile : MachineProfile)
    (O : Oracle) (s : MachineState) (dst r1 r2 : Register) (v1 v2 : Word64)
    (hs : s.status = .running)
    (hf : P[s.pc]? = some ⟨none, .scalar (.integerBinary .bitOr false .w64 dst (.register r1) (.register r2))⟩)
    (h1 : s.registers r1 = some (.bits 64 v1)) (h2 : s.registers r2 = some (.bits 64 v2)) :
    MachineState.tick P geometry coord0 profile (memory p) O s =
      s.advance.write dst (.bits 64 (v1 ||| v2)) := by
  simp [MachineState.tick, hs, hf, MachineState.step, MachineState.evalOpcode,
    MachineState.evalScalar, MachineState.operand, h1, h2, machine_bits_self,
    IntegerWidth.bits, integerBinary, MachineState.chooseInteger,
    MachineState.writeIntegerResult, MachineProfile.retainInteger16,
    bind, Except.bind, pure, Except.pure]
  rfl

theorem step_add_s64 (P : List Instruction) (p : Params) (profile : MachineProfile)
    (O : Oracle) (s : MachineState) (dst r1 r2 : Register) (v1 v2 : Word64)
    (hs : s.status = .running)
    (hf : P[s.pc]? = some ⟨none, .scalar (.integerBinary .add true .w64 dst (.register r1) (.register r2))⟩)
    (h1 : s.registers r1 = some (.bits 64 v1)) (h2 : s.registers r2 = some (.bits 64 v2)) :
    MachineState.tick P geometry coord0 profile (memory p) O s =
      s.advance.write dst (.bits 64 (v1 + v2)) := by
  simp [MachineState.tick, hs, hf, MachineState.step, MachineState.evalOpcode,
    MachineState.evalScalar, MachineState.operand, h1, h2, machine_bits_self,
    IntegerWidth.bits, integerBinary, MachineState.chooseInteger,
    MachineState.writeIntegerResult, MachineProfile.retainInteger16,
    bind, Except.bind, pure, Except.pure]
  rfl

theorem step_mul_lo_s64 (P : List Instruction) (p : Params) (profile : MachineProfile)
    (O : Oracle) (s : MachineState) (dst r1 r2 : Register) (v1 v2 : Word64)
    (hs : s.status = .running)
    (hf : P[s.pc]? = some ⟨none, .scalar (.product .low true .w64 dst (.register r1) (.register r2))⟩)
    (h1 : s.registers r1 = some (.bits 64 v1)) (h2 : s.registers r2 = some (.bits 64 v2)) :
    MachineState.tick P geometry coord0 profile (memory p) O s =
      s.advance.write dst (.bits 64 (v1 * v2)) := by
  simp [MachineState.tick, hs, hf, MachineState.step, MachineState.evalOpcode,
    MachineState.evalScalar, MachineState.operand, h1, h2, machine_bits_self,
    IntegerWidth.bits, MachineState.productBits, MachineState.productWidth,
    MachineState.writeIntegerResult, MachineProfile.retainInteger16,
    bind, Except.bind, pure, Except.pure]
  rfl

theorem step_shr_u64_32 (P : List Instruction) (p : Params) (profile : MachineProfile)
    (O : Oracle) (s : MachineState) (dst src : Register) (v : Word64)
    (hs : s.status = .running)
    (hf : P[s.pc]? = some ⟨none, .scalar (.shift false false .w64 dst (.register src) (.immediate (.bits 32 32)))⟩)
    (hr : s.registers src = some (.bits 64 v)) :
    MachineState.tick P geometry coord0 profile (memory p) O s =
      s.advance.write dst (.bits 64 (v >>> 32)) := by
  simp [MachineState.tick, hs, hf, MachineState.step, MachineState.evalOpcode,
    MachineState.evalScalar, MachineState.operand, hr, machine_bits_self,
    IntegerWidth.bits, integerShift, MachineState.writeIntegerResult,
    MachineProfile.retainInteger16, bind, Except.bind, pure, Except.pure]
  rfl

theorem step_shl_b64_32 (P : List Instruction) (p : Params) (profile : MachineProfile)
    (O : Oracle) (s : MachineState) (dst src : Register) (v : Word64)
    (hs : s.status = .running)
    (hf : P[s.pc]? = some ⟨none, .scalar (.shift true false .w64 dst (.register src) (.immediate (.bits 32 32)))⟩)
    (hr : s.registers src = some (.bits 64 v)) :
    MachineState.tick P geometry coord0 profile (memory p) O s =
      s.advance.write dst (.bits 64 (v <<< 32)) := by
  simp [MachineState.tick, hs, hf, MachineState.step, MachineState.evalOpcode,
    MachineState.evalScalar, MachineState.operand, hr, machine_bits_self,
    IntegerWidth.bits, integerShift, MachineState.writeIntegerResult,
    MachineProfile.retainInteger16, bind, Except.bind, pure, Except.pure]
  rfl

theorem step_exit (P : List Instruction) (p : Params) (profile : MachineProfile)
    (O : Oracle) (s : MachineState)
    (hs : s.status = .running)
    (hf : P[s.pc]? = some ⟨none, .scalar .exit⟩) :
    MachineState.tick P geometry coord0 profile (memory p) O s =
      { s.advance with
        status := .exited
        events := s.events ++ [⟨.program ⟨thread0, s.instruction, 0, 0⟩, .threadExit⟩] } := by
  simp [MachineState.tick, hs, hf, MachineState.step, MachineState.evalOpcode,
    MachineState.evalScalar, thread0, pure, Except.pure]

end Cutlass.Bug0065Umul128
