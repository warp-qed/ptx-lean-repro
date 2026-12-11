import Common.Proof.Values.Integer16FrameRules
import Common.Proof.Execution.Memory.LoadSourceRules
import Common.Proof.Execution.Trace.RunRules
import cutlass.Bug0063BitAndReduce.SourceProof
import cutlass.Bug0063BitAndReduce.BitVecProof

namespace Cutlass.Bug0063BitAndReduce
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

/-! ### Parameter and Global 1-Byte Access Constructors -/

def paramPtrAccess (p : Params) : MemoryAccess SymbolicByte :=
  ⟨⟨.kernelParam 0 0, 0#64, 8, by decide, by decide⟩,
    integerBytes 8 (BitVec.ofNat 64 p.ptrPtr)⟩

def paramNAccess (p : Params) : MemoryAccess SymbolicByte :=
  ⟨⟨.kernelParam 0 0, 8#64, 4, by decide, by decide⟩,
    integerBytes 4 (BitVec.ofNat 32 p.nBits)⟩

def paramOutAccess (p : Params) : MemoryAccess SymbolicByte :=
  ⟨⟨.kernelParam 0 0, 16#64, 8, by decide, by decide⟩,
    integerBytes 8 (BitVec.ofNat 64 p.outPtr)⟩

def globalInByteAccess (p : Params) (ptrNoWrap : p.ptrPtr + nBytes p.nBits ≤ 2^64)
    (k : Nat) (hk : k < nBytes p.nBits) (b : Byte8) : MemoryAccess SymbolicByte :=
  ⟨⟨.global 0, BitVec.ofNat 64 (p.ptrPtr + k), 1, by decide, by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega⟩,
    integerBytes 1 b⟩

def globalOutByteAccess (p : Params) (outNoWrap : p.outPtr + 1 ≤ 2^64) (b : Byte8) :
    MemoryAccess SymbolicByte :=
  ⟨⟨.global 0, BitVec.ofNat 64 p.outPtr, 1, by decide, by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega⟩,
    integerBytes 1 b⟩

theorem integerBytes1_eq (b : Byte8) (i : Fin 1) :
    integerBytes 1 b i = .bits b := by
  fin_cases i
  simp only [integerBytes, bitBytes]
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.extractLsb', Nat.mod_eq_of_lt b.isLt]

def startEvent : Event SymbolicByte :=
  { origin := .program ⟨thread0, 0, 0, 0⟩, kind := .threadStart }

def paramPtrEvent (p : Params) : Event SymbolicByte :=
  { origin := .program ⟨thread0, 1, 0, 0⟩
    kind := .memory ⟨.gpuThread thread0, .load, ⟨.weak, none, .generic⟩, some (paramPtrAccess p), none⟩ }

def paramNEvent (p : Params) : Event SymbolicByte :=
  { origin := .program ⟨thread0, 2, 0, 0⟩
    kind := .memory ⟨.gpuThread thread0, .load, ⟨.weak, none, .generic⟩, some (paramNAccess p), none⟩ }

def paramOutEvent (p : Params) : Event SymbolicByte :=
  { origin := .program ⟨thread0, 3, 0, 0⟩
    kind := .memory ⟨.gpuThread thread0, .load, ⟨.weak, none, .generic⟩, some (paramOutAccess p), none⟩ }

def loadInByteEvent (p : Params) (ptrNoWrap : p.ptrPtr + nBytes p.nBits ≤ 2^64)
    (k : Nat) (hk : k < nBytes p.nBits) (inst : Nat) (b : Byte8) : Event SymbolicByte :=
  { origin := .program ⟨thread0, inst, 0, 0⟩
    kind := .memory ⟨.gpuThread thread0, .load, ⟨.weak, none, .generic⟩,
      some (globalInByteAccess p ptrNoWrap k hk b), none⟩ }

def storeOutByteEvent (p : Params) (outNoWrap : p.outPtr + 1 ≤ 2^64)
    (inst : Nat) (b : Byte8) : Event SymbolicByte :=
  { origin := .program ⟨thread0, inst, 0, 0⟩
    kind := .memory ⟨.gpuThread thread0, .store, ⟨.weak, none, .generic⟩,
      none, some (globalOutByteAccess p outNoWrap b)⟩ }

def exitEvent (inst : Nat) : Event SymbolicByte :=
  { origin := .program ⟨thread0, inst, 0, 0⟩, kind := .threadExit }

/-! ### Parameter Access Validity & Direct Parameter Decoding -/

theorem paramPtr_access_valid (p : Params) :
    MachineState.makeMemoryAccess (memory p) thread0 .param 0#64
      ⟨8, by decide, integerBytes 8 (BitVec.ofNat 64 p.ptrPtr)⟩ 8 = .ok (paramPtrAccess p) := by
  apply MachineState.makeMemoryAccess_of_valid (hinput := rfl) (memory p) thread0 .param
    0#64 _ 8 ⟨.kernelParam 0 0, 0#64⟩
  · simp [memory, AddressModel.resolve, AddressModel.directTarget, AddressWidths.forSpace,
      truncate64, thread0, geometry, coord0, LaunchGeometry.threadId]
  · decide
  · decide
  · decide
  · intro i
    have hi : i.val < 8 := i.isLt
    have him : i.val % 18446744073709551616 = i.val := Nat.mod_eq_of_lt (by omega)
    simp [memory, AddressModel.resolve, AddressModel.directTarget, AddressWidths.forSpace,
      truncate64, thread0, geometry, coord0, LaunchGeometry.threadId,
      Footprint.byteAt, BitVec.add_def, him]
  · intro i
    have hi : i.val < 8 := i.isLt
    have him : i.val % 18446744073709551616 = i.val := Nat.mod_eq_of_lt (by omega)
    simp [memory, paramPtrAccess, Footprint.byteAt, BitVec.toNat_ofNat, him, show i.val < 24 by omega]

theorem paramN_access_valid (p : Params) :
    MachineState.makeMemoryAccess (memory p) thread0 .param 8#64
      ⟨4, by decide, integerBytes 4 (BitVec.ofNat 32 p.nBits)⟩ 4 = .ok (paramNAccess p) := by
  apply MachineState.makeMemoryAccess_of_valid (hinput := rfl) (memory p) thread0 .param
    8#64 _ 4 ⟨.kernelParam 0 0, 8#64⟩
  · simp [memory, AddressModel.resolve, AddressModel.directTarget, AddressWidths.forSpace,
      truncate64, thread0, geometry, coord0, LaunchGeometry.threadId]
  · decide
  · decide
  · decide
  · intro i; fin_cases i <;>
      simp [memory, AddressModel.resolve, AddressModel.directTarget, AddressWidths.forSpace,
        truncate64, thread0, geometry, coord0, LaunchGeometry.threadId, Footprint.byteAt]
  · intro i; fin_cases i <;>
      simp [memory, paramNAccess, Footprint.byteAt]

theorem paramOut_access_valid (p : Params) :
    MachineState.makeMemoryAccess (memory p) thread0 .param 16#64
      ⟨8, by decide, integerBytes 8 (BitVec.ofNat 64 p.outPtr)⟩ 8 = .ok (paramOutAccess p) := by
  apply MachineState.makeMemoryAccess_of_valid (hinput := rfl) (memory p) thread0 .param
    16#64 _ 8 ⟨.kernelParam 0 0, 16#64⟩
  · simp [memory, AddressModel.resolve, AddressModel.directTarget, AddressWidths.forSpace,
      truncate64, thread0, geometry, coord0, LaunchGeometry.threadId]
  · decide
  · decide
  · decide
  · intro i; fin_cases i <;>
      simp [memory, AddressModel.resolve, AddressModel.directTarget, AddressWidths.forSpace,
        truncate64, thread0, geometry, coord0, LaunchGeometry.threadId, Footprint.byteAt]
  · intro i; fin_cases i <;>
      simp [memory, paramOutAccess, Footprint.byteAt]

theorem direct_paramPtr_value (p : Params) :
    EntryParameters.readValue (memory p).entryParameters ⟨.kernelParam 0 0, 0#64⟩ (.unsigned .w64) =
      some (.bits 64 (BitVec.ofNat 64 p.ptrPtr),
        ⟨8, by decide, integerBytes 8 (BitVec.ofNat 64 p.ptrPtr)⟩) := by
  have hbytes : EntryParameters.readBytes (memory p).entryParameters ⟨.kernelParam 0 0, 0#64⟩ 8 (by decide) =
      some ⟨8, by decide, integerBytes 8 (BitVec.ofNat 64 p.ptrPtr)⟩ :=
    EntryParameters.readBytes_of_image (memory p).entryParameters ⟨.kernelParam 0 0, 0#64⟩
      ⟨8, by decide, integerBytes 8 (BitVec.ofNat 64 p.ptrPtr)⟩ (by simp)
      (fun i => by
        fin_cases i <;>
          simp [memory, EntryParameters.imageOfBytes, parameterByte, geometry, integerBytes, bitBytes])
  have hdec : EntryParameters.decodePayload (.unsigned .w64)
      ⟨8, by decide, integerBytes 8 (BitVec.ofNat 64 p.ptrPtr)⟩ =
      some (.bits 64 (BitVec.ofNat 64 p.ptrPtr)) :=
    EntryParameters.decodePayload_unsigned .w64 (BitVec.ofNat 64 p.ptrPtr)
  unfold EntryParameters.readValue
  change (EntryParameters.readBytes (memory p).entryParameters ⟨.kernelParam 0 0, 0#64⟩ 8 (by decide) >>= fun payload =>
    EntryParameters.decodePayload (.unsigned .w64) payload >>= fun value => some (value, payload)) = _
  rw [hbytes]; dsimp only [bind, Option.bind]; rw [hdec]

theorem direct_paramN_value (p : Params) :
    EntryParameters.readValue (memory p).entryParameters ⟨.kernelParam 0 0, 8#64⟩ (.unsigned .w32) =
      some (.bits 32 (BitVec.ofNat 32 p.nBits),
        ⟨4, by decide, integerBytes 4 (BitVec.ofNat 32 p.nBits)⟩) := by
  have hbytes : EntryParameters.readBytes (memory p).entryParameters ⟨.kernelParam 0 0, 8#64⟩ 4 (by decide) =
      some ⟨4, by decide, integerBytes 4 (BitVec.ofNat 32 p.nBits)⟩ :=
    EntryParameters.readBytes_of_image (memory p).entryParameters ⟨.kernelParam 0 0, 8#64⟩
      ⟨4, by decide, integerBytes 4 (BitVec.ofNat 32 p.nBits)⟩ (by simp)
      (fun i => by
        fin_cases i <;>
          simp [memory, EntryParameters.imageOfBytes, parameterByte, geometry, integerBytes, bitBytes])
  have hdec : EntryParameters.decodePayload (.unsigned .w32)
      ⟨4, by decide, integerBytes 4 (BitVec.ofNat 32 p.nBits)⟩ =
      some (.bits 32 (BitVec.ofNat 32 p.nBits)) :=
    EntryParameters.decodePayload_unsigned .w32 (BitVec.ofNat 32 p.nBits)
  unfold EntryParameters.readValue
  change (EntryParameters.readBytes (memory p).entryParameters ⟨.kernelParam 0 0, 8#64⟩ 4 (by decide) >>= fun payload =>
    EntryParameters.decodePayload (.unsigned .w32) payload >>= fun value => some (value, payload)) = _
  rw [hbytes]; dsimp only [bind, Option.bind]; rw [hdec]

theorem direct_paramOut_value (p : Params) :
    EntryParameters.readValue (memory p).entryParameters ⟨.kernelParam 0 0, 16#64⟩ (.unsigned .w64) =
      some (.bits 64 (BitVec.ofNat 64 p.outPtr),
        ⟨8, by decide, integerBytes 8 (BitVec.ofNat 64 p.outPtr)⟩) := by
  have hbytes : EntryParameters.readBytes (memory p).entryParameters ⟨.kernelParam 0 0, 16#64⟩ 8 (by decide) =
      some ⟨8, by decide, integerBytes 8 (BitVec.ofNat 64 p.outPtr)⟩ :=
    EntryParameters.readBytes_of_image (memory p).entryParameters ⟨.kernelParam 0 0, 16#64⟩
      ⟨8, by decide, integerBytes 8 (BitVec.ofNat 64 p.outPtr)⟩ (by simp)
      (fun i => by
        fin_cases i <;>
          simp [memory, EntryParameters.imageOfBytes, parameterByte, geometry, integerBytes, bitBytes])
  have hdec : EntryParameters.decodePayload (.unsigned .w64)
      ⟨8, by decide, integerBytes 8 (BitVec.ofNat 64 p.outPtr)⟩ =
      some (.bits 64 (BitVec.ofNat 64 p.outPtr)) :=
    EntryParameters.decodePayload_unsigned .w64 (BitVec.ofNat 64 p.outPtr)
  unfold EntryParameters.readValue
  change (EntryParameters.readBytes (memory p).entryParameters ⟨.kernelParam 0 0, 16#64⟩ 8 (by decide) >>= fun payload =>
    EntryParameters.decodePayload (.unsigned .w64) payload >>= fun value => some (value, payload)) = _
  rw [hbytes]; dsimp only [bind, Option.bind]; rw [hdec]

theorem direct_paramPtr_source (p : Params) (O : Oracle) (q : Nat) :
    MachineState.readLoadValue (memory p) thread0 O q .param 0#64 (.unsigned .w64) =
      .ok (.bits 64 (BitVec.ofNat 64 p.ptrPtr)) := by
  have hres : (memory p).addressing.resolve thread0 .param 0#64 = some ⟨.kernelParam 0 0, 0#64⟩ := by
    simp [memory, AddressModel.resolve, AddressModel.directTarget, AddressWidths.forSpace,
      truncate64, thread0, geometry, coord0, LaunchGeometry.threadId]
  simp only [MachineState.readLoadValue, ↓reduceIte, hres, bind, Except.bind]
  change (match EntryParameters.readValue (memory p).entryParameters ⟨.kernelParam 0 0, 0#64⟩ (.unsigned .w64) with
    | some (v, _) => Except.ok v
    | none => Except.error (MachineFault.memory "missing or malformed kernel launch parameter")) = _
  rw [direct_paramPtr_value]

theorem direct_paramN_source (p : Params) (O : Oracle) (q : Nat) :
    MachineState.readLoadValue (memory p) thread0 O q .param 8#64 (.unsigned .w32) =
      .ok (.bits 32 (BitVec.ofNat 32 p.nBits)) := by
  have hres : (memory p).addressing.resolve thread0 .param 8#64 = some ⟨.kernelParam 0 0, 8#64⟩ := by
    simp [memory, AddressModel.resolve, AddressModel.directTarget, AddressWidths.forSpace,
      truncate64, thread0, geometry, coord0, LaunchGeometry.threadId]
  simp only [MachineState.readLoadValue, ↓reduceIte, hres, bind, Except.bind]
  change (match EntryParameters.readValue (memory p).entryParameters ⟨.kernelParam 0 0, 8#64⟩ (.unsigned .w32) with
    | some (v, _) => Except.ok v
    | none => Except.error (MachineFault.memory "missing or malformed kernel launch parameter")) = _
  rw [direct_paramN_value]

theorem direct_paramOut_source (p : Params) (O : Oracle) (q : Nat) :
    MachineState.readLoadValue (memory p) thread0 O q .param 16#64 (.unsigned .w64) =
      .ok (.bits 64 (BitVec.ofNat 64 p.outPtr)) := by
  have hres : (memory p).addressing.resolve thread0 .param 16#64 = some ⟨.kernelParam 0 0, 16#64⟩ := by
    simp [memory, AddressModel.resolve, AddressModel.directTarget, AddressWidths.forSpace,
      truncate64, thread0, geometry, coord0, LaunchGeometry.threadId]
  simp only [MachineState.readLoadValue, ↓reduceIte, hres, bind, Except.bind]
  change (match EntryParameters.readValue (memory p).entryParameters ⟨.kernelParam 0 0, 16#64⟩ (.unsigned .w64) with
    | some (v, _) => Except.ok v
    | none => Except.error (MachineFault.memory "missing or malformed kernel launch parameter")) = _
  rw [direct_paramOut_value]

/-! ### Global 1-Byte Access Validity -/

theorem global_param_alias_none (p : Params) (raw : Word64) :
    (memory p).addressing.parameterAliasOfGlobal thread0 raw = .ok none := by
  simp [AddressModel.parameterAliasOfGlobal, AddressModel.parameterAliasWindows, memory,
    pure, Except.pure]

theorem global_not_param (p : Params) (raw : Word64) :
    (memory p).addressing.entryParameterAddress thread0 .global raw = .ok none := by
  simp [AddressModel.entryParameterAddress, global_param_alias_none]

theorem globalOut_check_param_write (p : Params) (outNoWrap : p.outPtr + 1 ≤ 2^64) (b : Byte8) :
    MachineState.checkEntryParameterWrite (memory p) thread0 (globalOutByteAccess p outNoWrap b).footprint = .ok () := by
  simp only [MachineState.checkEntryParameterWrite, globalOutByteAccess, global_param_alias_none,
    Except.mapError, bind, Except.bind, pure, Except.pure]
  rfl

theorem globalInByte_access_valid (p : Params) (ptrNoWrap : p.ptrPtr + nBytes p.nBits ≤ 2^64)
    (k : Nat) (hk : k < nBytes p.nBits) (b : Byte8) :
    MachineState.makeMemoryAccess (memory p) thread0 .global (BitVec.ofNat 64 (p.ptrPtr + k))
      ⟨1, by decide, integerBytes 1 b⟩ 1 = .ok (globalInByteAccess p ptrNoWrap k hk b) := by
  have haddr : (BitVec.ofNat 64 (p.ptrPtr + k)).toNat = p.ptrPtr + k := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  apply MachineState.makeMemoryAccess_of_valid (hinput := rfl) (memory p) thread0 .global
    (BitVec.ofNat 64 (p.ptrPtr + k)) _ 1 ⟨.global 0, BitVec.ofNat 64 (p.ptrPtr + k)⟩
  · simp [memory, AddressModel.resolve, AddressModel.directTarget, AddressWidths.forSpace,
      truncate64, thread0, geometry, coord0, LaunchGeometry.threadId]
  · decide
  · omega
  · omega
  · intro i; fin_cases i
    simp [memory, AddressModel.resolve, AddressModel.directTarget, AddressWidths.forSpace,
      truncate64, thread0, geometry, coord0, LaunchGeometry.threadId, Footprint.byteAt,
      Nat.mod_eq_of_lt (by omega : p.ptrPtr + k < 18446744073709551616)]
  · intro i; fin_cases i
    change ((memory p).layout ⟨.global 0, BitVec.ofNat 64 (p.ptrPtr + k) + 0#64⟩).isSome = true
    rw [BitVec.add_zero, memory_global_inArr p ptrNoWrap k hk]; rfl

theorem globalOutByte_access_valid (p : Params) (outNoWrap : p.outPtr + 1 ≤ 2^64)
    (disjoint : p.ptrPtr + nBytes p.nBits ≤ p.outPtr ∨ p.outPtr + 1 ≤ p.ptrPtr) (b : Byte8) :
    MachineState.makeMemoryAccess (memory p) thread0 .global (BitVec.ofNat 64 p.outPtr)
      ⟨1, by decide, integerBytes 1 b⟩ 1 = .ok (globalOutByteAccess p outNoWrap b) := by
  have haddr : (BitVec.ofNat 64 p.outPtr).toNat = p.outPtr := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  apply MachineState.makeMemoryAccess_of_valid (hinput := rfl) (memory p) thread0 .global
    (BitVec.ofNat 64 p.outPtr) _ 1 ⟨.global 0, BitVec.ofNat 64 p.outPtr⟩
  · simp [memory, AddressModel.resolve, AddressModel.directTarget, AddressWidths.forSpace,
      truncate64, thread0, geometry, coord0, LaunchGeometry.threadId]
  · decide
  · omega
  · omega
  · intro i; fin_cases i
    simp [memory, AddressModel.resolve, AddressModel.directTarget, AddressWidths.forSpace,
      truncate64, thread0, geometry, coord0, LaunchGeometry.threadId, Footprint.byteAt,
      Nat.mod_eq_of_lt (by omega : p.outPtr < 18446744073709551616)]
  · intro i; fin_cases i
    change ((memory p).layout ⟨.global 0, BitVec.ofNat 64 p.outPtr + 0#64⟩).isSome = true
    rw [BitVec.add_zero, memory_global_outRes p outNoWrap disjoint]; rfl

/-! ### Step Rules for Param Loads, Register-Memory Byte Loads/Stores, and Scalar Ops -/

theorem step_loadParamPtr (P : List Instruction) (p : Params) (profile : MachineProfile)
    (O : Oracle) (s : MachineState) (dst : Register)
    (hs : s.status = .running)
    (hf : P[s.pc]? = some ⟨none, .load ⟨.unsigned .w64, .param, ⟨.weak, none, .generic⟩,
      dst, ⟨.immediate (.bits 64 0), 0⟩⟩⟩) :
    MachineState.tick P geometry coord0 profile (memory p) O s =
      ((s.emitMemory geometry coord0
        ⟨.gpuThread thread0, .load, ⟨.weak, none, .generic⟩, some (paramPtrAccess p), none⟩).advance).write
        dst (.bits 64 (BitVec.ofNat 64 p.ptrPtr)) := by
  have he : encodeMemoryValue (.unsigned .w64) (.bits 64 (BitVec.ofNat 64 p.ptrPtr)) =
      some ⟨8, by decide, integerBytes 8 (BitVec.ofNat 64 p.ptrPtr)⟩ := rfl
  have ha := paramPtr_access_valid p
  have hsrc := direct_paramPtr_source p O s.query
  dsimp [thread0] at ha hsrc
  simp only [MachineState.tick, hs, hf, MachineState.step, MachineState.evalOpcode]
  have hev : s.evalLoad geometry coord0 (memory p) O
      ⟨.unsigned .w64, .param, ⟨.weak, none, .generic⟩, dst, ⟨.immediate (.bits 64 0), 0⟩⟩ =
      .ok (((s.emitMemory geometry coord0
        ⟨.gpuThread thread0, .load, ⟨.weak, none, .generic⟩, some (paramPtrAccess p), none⟩).advance).write
        dst (.bits 64 (BitVec.ofNat 64 p.ptrPtr))) := by
    simp [MachineState.evalLoad, MachineState.memoryPointer, MachineState.pointerBits,
      MachineState.operand, hsrc, he, ordinaryMemorySemanticsIn,
      MemoryOperation.wellFormed, MemoryAttributes.wellFormed, ha,
      MachineState.loadNextQuery, MachineState.emitMemory, MachineState.write,
      pure, bind, Except.bind, Except.pure, thread0, MachineState.advance]
    exact MachineState.writeMemoryValue_of_noninteger16 _ _ _ _ rfl
  rw [hev]

theorem step_loadParamN (P : List Instruction) (p : Params) (profile : MachineProfile)
    (O : Oracle) (s : MachineState) (dst : Register)
    (hs : s.status = .running)
    (hf : P[s.pc]? = some ⟨none, .load ⟨.unsigned .w32, .param, ⟨.weak, none, .generic⟩,
      dst, ⟨.immediate (.bits 64 8), 0⟩⟩⟩) :
    MachineState.tick P geometry coord0 profile (memory p) O s =
      ((s.emitMemory geometry coord0
        ⟨.gpuThread thread0, .load, ⟨.weak, none, .generic⟩, some (paramNAccess p), none⟩).advance).write
        dst (.bits 32 (BitVec.ofNat 32 p.nBits)) := by
  have he : encodeMemoryValue (.unsigned .w32) (.bits 32 (BitVec.ofNat 32 p.nBits)) =
      some ⟨4, by decide, integerBytes 4 (BitVec.ofNat 32 p.nBits)⟩ := rfl
  have ha := paramN_access_valid p
  have hsrc := direct_paramN_source p O s.query
  dsimp [thread0] at ha hsrc
  simp only [MachineState.tick, hs, hf, MachineState.step, MachineState.evalOpcode]
  have hev : s.evalLoad geometry coord0 (memory p) O
      ⟨.unsigned .w32, .param, ⟨.weak, none, .generic⟩, dst, ⟨.immediate (.bits 64 8), 0⟩⟩ =
      .ok (((s.emitMemory geometry coord0
        ⟨.gpuThread thread0, .load, ⟨.weak, none, .generic⟩, some (paramNAccess p), none⟩).advance).write
        dst (.bits 32 (BitVec.ofNat 32 p.nBits))) := by
    simp [MachineState.evalLoad, MachineState.memoryPointer, MachineState.pointerBits,
      MachineState.operand, hsrc, he, ordinaryMemorySemanticsIn,
      MemoryOperation.wellFormed, MemoryAttributes.wellFormed, ha,
      MachineState.loadNextQuery, MachineState.emitMemory, MachineState.write,
      pure, bind, Except.bind, Except.pure, thread0, MachineState.advance]
    exact MachineState.writeMemoryValue_of_noninteger16 _ _ _ _ rfl
  rw [hev]

theorem step_loadParamOut (P : List Instruction) (p : Params) (profile : MachineProfile)
    (O : Oracle) (s : MachineState) (dst : Register)
    (hs : s.status = .running)
    (hf : P[s.pc]? = some ⟨none, .load ⟨.unsigned .w64, .param, ⟨.weak, none, .generic⟩,
      dst, ⟨.immediate (.bits 64 16), 0⟩⟩⟩) :
    MachineState.tick P geometry coord0 profile (memory p) O s =
      ((s.emitMemory geometry coord0
        ⟨.gpuThread thread0, .load, ⟨.weak, none, .generic⟩, some (paramOutAccess p), none⟩).advance).write
        dst (.bits 64 (BitVec.ofNat 64 p.outPtr)) := by
  have he : encodeMemoryValue (.unsigned .w64) (.bits 64 (BitVec.ofNat 64 p.outPtr)) =
      some ⟨8, by decide, integerBytes 8 (BitVec.ofNat 64 p.outPtr)⟩ := rfl
  have ha := paramOut_access_valid p
  have hsrc := direct_paramOut_source p O s.query
  dsimp [thread0] at ha hsrc
  simp only [MachineState.tick, hs, hf, MachineState.step, MachineState.evalOpcode]
  have hev : s.evalLoad geometry coord0 (memory p) O
      ⟨.unsigned .w64, .param, ⟨.weak, none, .generic⟩, dst, ⟨.immediate (.bits 64 16), 0⟩⟩ =
      .ok (((s.emitMemory geometry coord0
        ⟨.gpuThread thread0, .load, ⟨.weak, none, .generic⟩, some (paramOutAccess p), none⟩).advance).write
        dst (.bits 64 (BitVec.ofNat 64 p.outPtr))) := by
    simp [MachineState.evalLoad, MachineState.memoryPointer, MachineState.pointerBits,
      MachineState.operand, hsrc, he, ordinaryMemorySemanticsIn,
      MemoryOperation.wellFormed, MemoryAttributes.wellFormed, ha,
      MachineState.loadNextQuery, MachineState.emitMemory, MachineState.write,
      pure, bind, Except.bind, Except.pure, thread0, MachineState.advance]
    exact MachineState.writeMemoryValue_of_noninteger16 _ _ _ _ rfl
  rw [hev]

theorem write_write_same (s : MachineState) (dst : Register) (b : Byte8) (w : Nat)
    (hw : w = 16 ∨ w = 32) (v : BitVec w) :
    (s.write dst (.bits 8 b)).write dst (.bits w v) = s.write dst (.bits w v) := by
  rcases hw with rfl | rfl <;>
  · simp only [MachineState.write]
    congr 1
    · funext r; by_cases h : r = dst <;> simp [PTX.put, h]
    · funext r
      cases hbk : s.integer16Backing dst <;> by_cases h : r = dst <;> simp [PTX.put, h, hbk]

theorem step_loadByte_forward (P : List Instruction) (p : Params)
    (ptrNoWrap : p.ptrPtr + nBytes p.nBits ≤ 2^64)
    (profile : MachineProfile) (O : Oracle) (s : MachineState)
    (dst addrReg : Register) (rwWidth : Nat) (hrw : rwWidth = 16 ∨ rwWidth = 32)
    (k : Nat) (hk : k < nBytes p.nBits) (b : Byte8)
    (hs : s.status = .running)
    (hf : P[s.pc]? = some ⟨none, .registerMemory (.load
      ⟨⟨.unsigned .w8, .global, ⟨.weak, none, .generic⟩, dst, ⟨.register addrReg, 0⟩⟩, rwWidth⟩)⟩)
    (haddr : s.registers addrReg = some (.bits 64 (BitVec.ofNat 64 (p.ptrPtr + k))))
    (hO : O s.query = .scalar (.bits 8 b)) :
    let op : MemoryOperation SymbolicByte :=
      ⟨.gpuThread thread0, .load, ⟨.weak, none, .generic⟩,
        some (globalInByteAccess p ptrNoWrap k hk b), none⟩
    MachineState.tick P geometry coord0 profile (memory p) O s =
      ({ (s.emitMemory geometry coord0 op).advance with query := s.query + 1 }).write
        dst (.bits rwWidth (b.setWidth rwWidth)) := by
  have hp : s.memoryPointer geometry coord0 ⟨.register addrReg, 0#32⟩ =
      .ok (BitVec.ofNat 64 (p.ptrPtr + k)) := by
    simp [MachineState.memoryPointer, MachineState.pointerBits, MachineState.operand, haddr,
      bind, Except.bind, pure, Except.pure]
  have ord := global_not_param p (BitVec.ofNat 64 (p.ptrPtr + k))
  have ha := globalInByte_access_valid p ptrNoWrap k hk b
  dsimp [thread0] at ord ha
  have he : encodeMemoryValue (.unsigned .w8) (.bits 8 b) =
      some ⟨1, by decide, integerBytes 1 b⟩ := rfl
  let base : MachineState :=
    { (s.emitMemory geometry coord0
        ⟨.gpuThread thread0, .load, ⟨.weak, none, .generic⟩,
          some (globalInByteAccess p ptrNoWrap k hk b), none⟩).advance
      with query := s.query + 1 }
  have hevLoad : s.evalLoad geometry coord0 (memory p) O
      ⟨.unsigned .w8, .global, ⟨.weak, none, .generic⟩, dst, ⟨.register addrReg, 0⟩⟩ =
      .ok (base.write dst (.bits 8 b)) := by
    simp only [MachineState.evalLoad]
    simp [MachineState.readLoadValue, MachineState.loadNextQuery, hp, ord,
      MachineState.inputNextQuery, MachineState.readOracle, MachineState.requireLoadType,
      MachineState.requireType, ScalarType.accepts,
      IntegerWidth.bits, he, ha, hO, ordinaryMemorySemanticsIn, MemoryOperation.wellFormed,
      MemoryAttributes.wellFormed, pure, bind, Except.bind, Except.pure, Except.mapError,
      thread0, base]
    exact MachineState.writeMemoryValue_of_noninteger16 _ (.unsigned .w8) _ _ rfl
  have hreg : (base.write dst (.bits 8 b)).registers dst = some (.bits 8 b) := by
    simp [MachineState.write]
  have hevReg : s.evalRegisterLoad geometry coord0 (memory p) O
      ⟨⟨.unsigned .w8, .global, ⟨.weak, none, .generic⟩, dst, ⟨.register addrReg, 0⟩⟩, rwWidth⟩ =
      .ok (base.write dst (.bits rwWidth (b.setWidth rwWidth))) := by
    rcases hrw with rfl | rfl
    · have hlr : MachineState.loadRegisterValue (.unsigned .w8) 16 (.bits 8 b) =
          .ok (.bits 16 (b.setWidth 16)) := by
        simp [MachineState.loadRegisterValue, integerMemoryWidth, memoryInstructionSigned,
          IntegerWidth.bits, MachineState.requireType, ScalarType.accepts, MachineState.bits,
          bind, Except.bind, pure, Except.pure]
        rfl
      simp only [MachineState.evalRegisterLoad, hevLoad, hreg, hlr, bind, Except.bind, pure, Except.pure,
        MachineState.writeDeclaredMemoryValue, ite_true, MachineState.writeMemoryValue,
        MachineState.canonicalInteger16Word, write_write_same _ _ _ 16 (Or.inl rfl)]
    · have hlr := MachineState.unsigned_byte_load_zero_extends b
      simp only [MachineState.evalRegisterLoad, hevLoad, hreg, hlr, bind, Except.bind, pure, Except.pure,
        MachineState.writeDeclaredMemoryValue, show (32 = 16) = False by decide, ite_false,
        write_write_same _ _ _ 32 (Or.inr rfl)]
  simp only [MachineState.tick, hs, hf, MachineState.step, MachineState.evalOpcode,
    MachineState.evalRegisterMemory, hevReg]
  rfl

theorem step_loadByte_backward (P : List Instruction) (p : Params)
    (ptrNoWrap : p.ptrPtr + nBytes p.nBits ≤ 2^64)
    (profile : MachineProfile) (O : Oracle) (s : MachineState)
    (dst addrReg : Register) (rwWidth : Nat) (hrw : rwWidth = 16 ∨ rwWidth = 32)
    (k : Nat) (hk : k < nBytes p.nBits)
    (hs : s.status = .running)
    (hf : P[s.pc]? = some ⟨none, .registerMemory (.load
      ⟨⟨.unsigned .w8, .global, ⟨.weak, none, .generic⟩, dst, ⟨.register addrReg, 0⟩⟩, rwWidth⟩)⟩)
    (haddr : s.registers addrReg = some (.bits 64 (BitVec.ofNat 64 (p.ptrPtr + k))))
    (hnf : (MachineState.tick P geometry coord0 profile (memory p) O s).status = .running) :
    ∃ b : Byte8, O s.query = .scalar (.bits 8 b) ∧
      MachineState.tick P geometry coord0 profile (memory p) O s =
        ({ (s.emitMemory geometry coord0
            ⟨.gpuThread thread0, .load, ⟨.weak, none, .generic⟩,
              some (globalInByteAccess p ptrNoWrap k hk b), none⟩).advance
          with query := s.query + 1 }).write dst (.bits rwWidth (b.setWidth rwWidth)) := by
  have hok : ∃ next, s.evalLoad geometry coord0 (memory p) O
      ⟨.unsigned .w8, .global, ⟨.weak, none, .generic⟩, dst, ⟨.register addrReg, 0⟩⟩ = .ok next := by
    simp only [MachineState.tick, hs, hf, MachineState.step, MachineState.evalOpcode,
      MachineState.evalRegisterMemory, MachineState.evalRegisterLoad] at hnf
    cases he : s.evalLoad geometry coord0 (memory p) O
        ⟨.unsigned .w8, .global, ⟨.weak, none, .generic⟩, dst, ⟨.register addrReg, 0⟩⟩ with
    | ok next => exact ⟨next, rfl⟩
    | error err =>
      rw [he] at hnf
      simp [bind, Except.bind] at hnf
  obtain ⟨next, he⟩ := hok
  obtain ⟨raw, value, _, _, hptr, hread, htype, _, _, _, _, _, _, _⟩ :=
    MachineState.evalLoad_data_provenance s next geometry coord0 (memory p) O _ he
  have hp : s.memoryPointer geometry coord0 ⟨.register addrReg, 0⟩ =
      .ok (BitVec.ofNat 64 (p.ptrPtr + k)) := by
    simp [MachineState.memoryPointer, MachineState.pointerBits, MachineState.operand, haddr,
      bind, Except.bind, pure, Except.pure]
  have hraw : raw = BitVec.ofNat 64 (p.ptrPtr + k) := by
    have : Except.ok raw = Except.ok (BitVec.ofNat 64 (p.ptrPtr + k)) := hptr.symm.trans hp
    injection this
  subst hraw
  have ord := global_not_param p (BitVec.ofNat 64 (p.ptrPtr + k))
  dsimp [thread0] at ord
  have hO := MachineState.readLoadValue_oracle_of_nonparam
    (memory p) (geometry.threadId coord0) O s.query .global (BitVec.ofNat 64 (p.ptrPtr + k))
    (.unsigned .w8) value (by decide) ord hread
  cases value with
  | bits w b =>
    have hw : w = 8 := by
      simpa [ScalarType.acceptsMemoryRead, ScalarType.accepts, IntegerWidth.bits] using htype
    subst hw
    exact ⟨b, hO, step_loadByte_forward P p ptrNoWrap profile O s dst addrReg rwWidth hrw k hk b hs hf haddr hO⟩
  | predicate _ | real _ _ | packedReal _ _ _ =>
    simp [ScalarType.acceptsMemoryRead, ScalarType.accepts] at htype

theorem step_storeByte (P : List Instruction) (p : Params)
    (outNoWrap : p.outPtr + 1 ≤ 2^64)
    (disjoint : p.ptrPtr + nBytes p.nBits ≤ p.outPtr ∨ p.outPtr + 1 ≤ p.ptrPtr)
    (profile : MachineProfile) (O : Oracle) (s : MachineState)
    (valReg addrReg : Register) (rwWidth : Nat) (hrw : rwWidth = 16 ∨ rwWidth = 32)
    (v : BitVec rwWidth)
    (hs : s.status = .running)
    (hf : P[s.pc]? = some ⟨none, .registerMemory (.store
      ⟨⟨.unsigned .w8, .global, ⟨.weak, none, .generic⟩, .register valReg, ⟨.register addrReg, 0⟩⟩, rwWidth⟩)⟩)
    (hval : s.registers valReg = some (.bits rwWidth v))
    (haddr : s.registers addrReg = some (.bits 64 (BitVec.ofNat 64 p.outPtr))) :
    MachineState.tick P geometry coord0 profile (memory p) O s =
      (s.emitMemory geometry coord0
        ⟨.gpuThread thread0, .store, ⟨.weak, none, .generic⟩,
          none, some (globalOutByteAccess p outNoWrap (v.setWidth 8))⟩).advance := by
  have hp : s.memoryPointer geometry coord0 ⟨.register addrReg, 0#32⟩ =
      .ok (BitVec.ofNat 64 p.outPtr) := by
    simp [MachineState.memoryPointer, MachineState.pointerBits, MachineState.operand, haddr,
      bind, Except.bind, pure, Except.pure]
  have ha := globalOutByte_access_valid p outNoWrap disjoint (v.setWidth 8)
  have hcw := globalOut_check_param_write p outNoWrap (v.setWidth 8)
  have hwr : ordinaryStoreWritable (globalOutByteAccess p outNoWrap (v.setWidth 8)).footprint.space = true := rfl
  dsimp [thread0] at ha hcw
  have hsm : MachineState.storeMemoryValue (.unsigned .w8) rwWidth (.bits rwWidth v) =
      .ok (.bits 8 (v.setWidth 8)) := by
    rcases hrw with rfl | rfl <;>
      simp [MachineState.storeMemoryValue, integerMemoryWidth, IntegerWidth.bits,
        MachineState.bits, bind, Except.bind, pure, Except.pure]
  have typed : MachineState.requireTransferType (.unsigned .w8) (.bits 8 (v.setWidth 8)) =
      .ok (.bits 8 (v.setWidth 8)) := rfl
  have he : encodeMemoryValue (.unsigned .w8) (.bits 8 (v.setWidth 8)) =
      some ⟨1, by decide, integerBytes 1 (v.setWidth 8)⟩ := rfl
  simp only [MachineState.tick, hs, hf, MachineState.step, MachineState.evalOpcode,
    MachineState.evalRegisterMemory, MachineState.evalRegisterStore,
    MachineState.operand, hval, hsm, bind, Except.bind, pure, Except.pure]
  simp [MachineState.evalStore, MachineState.operand, typed, hp, he, ha, hwr, hcw,
    ordinaryMemorySemanticsIn, MemoryOperation.wellFormed, MemoryAttributes.wellFormed,
    bind, Except.bind, pure, Except.pure, thread0]

/-! ### Profile-Invariant 16-bit Comparison on Zero-Extended Loaded Byte -/

theorem step_cmpEq_s16_u8 (P : List Instruction) (p : Params) (profile : MachineProfile)
    (O : Oracle) (s : MachineState) (dst src : Register) (b c : Byte8)
    (hs : s.status = .running)
    (hf : P[s.pc]? = some ⟨none, .scalar (.compare .eq (.signed .w16) dst none
      (.register src) (.immediate (.bits 16 (c.setWidth 16))) none)⟩)
    (hsrc : s.registers src = some (.bits 16 (b.setWidth 16)))
    (hbk : s.integer16Backing src = some (b.setWidth 32)) :
    MachineState.tick P geometry coord0 profile (memory p) O s =
      s.advance.write dst (.predicate (b == c)) := by
  have heq16 : (b.setWidth 16 == c.setWidth 16) = (b == c) := by
    have hb := b.isLt; have hc := c.isLt
    by_cases h : b = c
    · subst h; simp
    · have hne : b.setWidth 16 ≠ c.setWidth 16 := by
        intro heq; apply h; apply BitVec.eq_of_toNat_eq
        have h1 := congrArg BitVec.toNat heq
        simp only [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega : b.toNat < 2^16),
          Nat.mod_eq_of_lt (by omega : c.toNat < 2^16)] at h1
        exact h1
      simp [h, hne]
  have heq32 : (b.setWidth 32 == c.setWidth 32) = (b == c) := by
    have hb := b.isLt; have hc := c.isLt
    by_cases h : b = c
    · subst h; simp
    · have hne : b.setWidth 32 ≠ c.setWidth 32 := by
        intro heq; apply h; apply BitVec.eq_of_toNat_eq
        have h1 := congrArg BitVec.toNat heq
        simp only [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega : b.toNat < 2^32),
          Nat.mod_eq_of_lt (by omega : c.toNat < 2^32)] at h1
        exact h1
      simp [h, hne]
  simp only [MachineState.tick, hs, hf, MachineState.step, MachineState.evalOpcode,
    MachineState.evalScalar, MachineState.operand, hsrc,
    MachineState.integer16Type, MachineState.integer16Signed,
    MachineState.integer16ArithmeticWord, MachineState.integer16Word, hbk,
    machine_bits_self, IntegerWidth.bits, integerCompare, combinePredicates,
    u8_setWidth16_signExtend32, Option.getD_some,
    bind, Except.bind, pure, Except.pure, Bool.true_and]
  cases profile.retainInteger16 s.pc
  · congr 2
  · cases profile.maskInteger16Input s.pc 0 <;>
      cases profile.maskInteger16Input s.pc 1 <;>
      simp [heq32]

/-! ### Generic Scalar & Control-Flow Step Rules -/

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

theorem step_mov_u32_imm (P : List Instruction) (p : Params) (profile : MachineProfile)
    (O : Oracle) (s : MachineState) (dst : Register) (v : Word32)
    (hs : s.status = .running)
    (hf : P[s.pc]? = some ⟨none, .scalar (.move (.unsigned .w32) dst (.immediate (.bits 32 v)))⟩) :
    MachineState.tick P geometry coord0 profile (memory p) O s =
      s.advance.write dst (.bits 32 v) := by
  simp [MachineState.tick, hs, hf, MachineState.step, MachineState.evalOpcode,
    MachineState.evalScalar, MachineState.readMoveOperand, MachineState.operand,
    MachineState.requireMoveType, MachineState.moveTypeAccepts, ScalarType.acceptsRegister,
    ScalarType.accepts, IntegerWidth.bits, MachineState.writeInputValue, MachineState.integer16Type,
    MachineState.writeMemoryValue, MachineState.canonicalInteger16Word,
    bind, Except.bind, pure, Except.pure]

theorem step_mov_u32_reg (P : List Instruction) (p : Params) (profile : MachineProfile)
    (O : Oracle) (s : MachineState) (dst src : Register) (v : Word32)
    (hs : s.status = .running)
    (hf : P[s.pc]? = some ⟨none, .scalar (.move (.unsigned .w32) dst (.register src))⟩)
    (hr : s.registers src = some (.bits 32 v)) :
    MachineState.tick P geometry coord0 profile (memory p) O s =
      s.advance.write dst (.bits 32 v) := by
  simp [MachineState.tick, hs, hf, MachineState.step, MachineState.evalOpcode,
    MachineState.evalScalar, MachineState.readMoveOperand, MachineState.operand, hr,
    MachineState.requireMoveType, MachineState.moveTypeAccepts, ScalarType.acceptsRegister,
    ScalarType.accepts, IntegerWidth.bits, MachineState.writeInputValue, MachineState.integer16Type,
    MachineState.writeMemoryValue, MachineState.canonicalInteger16Word,
    bind, Except.bind, pure, Except.pure]

theorem step_mov_u64_reg (P : List Instruction) (p : Params) (profile : MachineProfile)
    (O : Oracle) (s : MachineState) (dst src : Register) (v : Word64)
    (hs : s.status = .running)
    (hf : P[s.pc]? = some ⟨none, .scalar (.move (.unsigned .w64) dst (.register src))⟩)
    (hr : s.registers src = some (.bits 64 v)) :
    MachineState.tick P geometry coord0 profile (memory p) O s =
      s.advance.write dst (.bits 64 v) := by
  simp [MachineState.tick, hs, hf, MachineState.step, MachineState.evalOpcode,
    MachineState.evalScalar, MachineState.readMoveOperand, MachineState.operand, hr,
    MachineState.requireMoveType, MachineState.moveTypeAccepts, ScalarType.acceptsRegister,
    ScalarType.accepts, IntegerWidth.bits, MachineState.writeInputValue, MachineState.integer16Type,
    MachineState.writeMemoryValue, MachineState.canonicalInteger16Word,
    bind, Except.bind, pure, Except.pure]

theorem writeInteger16_canonical (s : MachineState) (dst : Register) (v : BitVec 16) :
    s.writeInteger16 dst (v.setWidth 32) = s.write dst (.bits 16 v) := by
  have hsw : (v.setWidth 32).setWidth 16 = v := by
    apply BitVec.eq_of_toNat_eq
    simp [Nat.mod_eq_of_lt (by omega : v.toNat < 2^32), Nat.mod_eq_of_lt v.isLt]
  simp only [MachineState.writeInteger16, hsw, MachineState.write, PTX.put]
  congr 1
  funext r
  by_cases h : r = dst
  · subst h; simp
  · cases hbk : s.integer16Backing dst <;> simp [h, hbk]

theorem writeMemoryValue_u16 (s : MachineState) (dst : Register) (v : BitVec 16) :
    s.writeMemoryValue (.unsigned .w16) dst (.bits 16 v) = s.write dst (.bits 16 v) := by
  simp only [MachineState.writeMemoryValue, MachineState.canonicalInteger16Word,
    MachineState.write, PTX.put]
  congr 1
  funext r
  by_cases h : r = dst
  · subst h; simp
  · cases hbk : s.integer16Backing dst <;> simp [h, hbk]

theorem step_mov_u16_imm (P : List Instruction) (p : Params) (profile : MachineProfile)
    (O : Oracle) (s : MachineState) (dst : Register) (v : BitVec 16)
    (hs : s.status = .running)
    (hf : P[s.pc]? = some ⟨none, .scalar (.move (.unsigned .w16) dst (.immediate (.bits 16 v)))⟩) :
    MachineState.tick P geometry coord0 profile (memory p) O s =
      s.advance.write dst (.bits 16 v) := by
  cases hret : profile.retainInteger16 s.pc <;>
    simp [MachineState.tick, hs, hf, MachineState.step, MachineState.evalOpcode,
      MachineState.evalScalar, MachineState.readMoveOperand, MachineState.operand,
      MachineState.requireMoveType, MachineState.moveTypeAccepts, ScalarType.acceptsRegister,
      ScalarType.accepts, IntegerWidth.bits, MachineState.writeInputValue,
      MachineState.integer16Type, MachineState.integer16Signed, MachineState.integer16Word,
      machine_bits_self, hret, writeInteger16_canonical, writeMemoryValue_u16,
      bind, Except.bind, pure, Except.pure]

theorem step_selp_b32 (P : List Instruction) (p : Params) (profile : MachineProfile)
    (O : Oracle) (s : MachineState) (dst : Register) (a b : Operand) (pred : Register)
    (av bv : Word32) (pv : Bool)
    (hs : s.status = .running)
    (hf : P[s.pc]? = some ⟨none, .scalar (.select (.raw .w32) dst a b ⟨pred, false⟩)⟩)
    (ha : s.operand geometry coord0 a = .ok (.bits 32 av))
    (hb : s.operand geometry coord0 b = .ok (.bits 32 bv))
    (hp : s.registers pred = some (.predicate pv)) :
    MachineState.tick P geometry coord0 profile (memory p) O s =
      s.advance.write dst (.bits 32 (if pv then av else bv)) := by
  cases pv <;>
    simp [MachineState.tick, hs, hf, MachineState.step, MachineState.evalOpcode,
      MachineState.evalScalar, MachineState.readMoveOperand, ha, hb,
      MachineState.predicate, hp, MachineState.requireMoveType, MachineState.moveTypeAccepts,
      ScalarType.acceptsRegister, ScalarType.accepts, IntegerWidth.bits, MachineState.writeInputValue,
      MachineState.integer16Type, MachineState.writeMemoryValue, MachineState.canonicalInteger16Word,
      bind, Except.bind, pure, Except.pure]

theorem step_selp_u16_imm (P : List Instruction) (p : Params) (profile : MachineProfile)
    (O : Oracle) (s : MachineState) (dst pred : Register) (av bv : BitVec 16) (pv : Bool)
    (hs : s.status = .running)
    (hf : P[s.pc]? = some ⟨none, .scalar (.select (.unsigned .w16) dst
      (.immediate (.bits 16 av)) (.immediate (.bits 16 bv)) ⟨pred, false⟩)⟩)
    (hp : s.registers pred = some (.predicate pv)) :
    MachineState.tick P geometry coord0 profile (memory p) O s =
      s.advance.write dst (.bits 16 (if pv then av else bv)) := by
  cases pv <;> cases hret : profile.retainInteger16 s.pc <;>
    simp [MachineState.tick, hs, hf, MachineState.step, MachineState.evalOpcode,
      MachineState.evalScalar, MachineState.operand,
      MachineState.predicate, hp, MachineState.requireMoveType, MachineState.moveTypeAccepts,
      ScalarType.acceptsRegister, ScalarType.accepts, IntegerWidth.bits, MachineState.writeInputValue,
      MachineState.integer16Type, MachineState.integer16Signed, MachineState.integer16Word,
      machine_bits_self, hret, writeInteger16_canonical, writeMemoryValue_u16,
      bind, Except.bind, pure, Except.pure]

theorem step_branch_guard (P : List Instruction) (p : Params) (profile : MachineProfile)
    (O : Oracle) (s : MachineState) (pred : Register) (target : Nat) (pv : Bool)
    (hs : s.status = .running)
    (hf : P[s.pc]? = some ⟨some ⟨pred, false⟩, .scalar (.branch target)⟩)
    (hp : s.registers pred = some (.predicate pv)) :
    MachineState.tick P geometry coord0 profile (memory p) O s =
      if pv then { s.advance with pc := target } else s.advance := by
  cases pv <;>
    simp [MachineState.tick, hs, hf, MachineState.step, MachineState.evalOpcode,
      MachineState.predicate, hp, MachineState.evalScalar, bind, Except.bind, pure, Except.pure]

theorem step_exit (P : List Instruction) (p : Params) (profile : MachineProfile)
    (O : Oracle) (s : MachineState)
    (hs : s.status = .running)
    (hf : P[s.pc]? = some ⟨none, .scalar .exit⟩) :
    MachineState.tick P geometry coord0 profile (memory p) O s =
      { s.advance with
        status := .exited
        events := s.events ++ [exitEvent s.instruction] } := by
  simp [MachineState.tick, hs, hf, MachineState.step, MachineState.evalOpcode,
    MachineState.evalScalar, exitEvent, thread0, pure, Except.pure]

theorem step_cmp_w32 (P : List Instruction) (p : Params) (profile : MachineProfile)
    (O : Oracle) (s : MachineState) (op : IntegerComparison) (signed : Bool)
    (dst : Register) (a b : Operand) (av bv : Word32)
    (hs : s.status = .running)
    (hf : P[s.pc]? = some ⟨none, .scalar (.compare op
      (if signed then .signed .w32 else .unsigned .w32) dst none a b none)⟩)
    (ha : s.operand geometry coord0 a = .ok (.bits 32 av))
    (hb : s.operand geometry coord0 b = .ok (.bits 32 bv)) :
    MachineState.tick P geometry coord0 profile (memory p) O s =
      s.advance.write dst (.predicate (integerCompare op signed av bv)) := by
  cases signed <;>
    simp [MachineState.tick, hs, hf, MachineState.step, MachineState.evalOpcode,
      MachineState.evalScalar, ha, hb, machine_bits_self,
      MachineState.integer16Type, IntegerWidth.bits, combinePredicates,
      bind, Except.bind, pure, Except.pure]

theorem step_add_w32 (P : List Instruction) (p : Params) (profile : MachineProfile)
    (O : Oracle) (s : MachineState) (dst : Register) (a b : Operand) (av bv : Word32)
    (hs : s.status = .running)
    (hf : P[s.pc]? = some ⟨none, .scalar (.integerBinary .add true .w32 dst a b)⟩)
    (ha : s.operand geometry coord0 a = .ok (.bits 32 av))
    (hb : s.operand geometry coord0 b = .ok (.bits 32 bv)) :
    MachineState.tick P geometry coord0 profile (memory p) O s =
      s.advance.write dst (.bits 32 (av + bv)) := by
  simp [MachineState.tick, hs, hf, MachineState.step, MachineState.evalOpcode,
    MachineState.evalScalar, ha, hb, machine_bits_self,
    IntegerWidth.bits, integerBinary, MachineState.chooseInteger,
    MachineState.writeIntegerResult, bind, Except.bind, pure, Except.pure]
  rfl

theorem step_add_w64 (P : List Instruction) (p : Params) (profile : MachineProfile)
    (O : Oracle) (s : MachineState) (dst : Register) (a b : Operand) (av bv : Word64)
    (hs : s.status = .running)
    (hf : P[s.pc]? = some ⟨none, .scalar (.integerBinary .add true .w64 dst a b)⟩)
    (ha : s.operand geometry coord0 a = .ok (.bits 64 av))
    (hb : s.operand geometry coord0 b = .ok (.bits 64 bv)) :
    MachineState.tick P geometry coord0 profile (memory p) O s =
      s.advance.write dst (.bits 64 (av + bv)) := by
  simp [MachineState.tick, hs, hf, MachineState.step, MachineState.evalOpcode,
    MachineState.evalScalar, ha, hb, machine_bits_self,
    IntegerWidth.bits, integerBinary, MachineState.chooseInteger,
    MachineState.writeIntegerResult, bind, Except.bind, pure, Except.pure]
  rfl

theorem step_bitAnd_w32 (P : List Instruction) (p : Params) (profile : MachineProfile)
    (O : Oracle) (s : MachineState) (dst : Register) (a b : Operand) (av bv : Word32)
    (hs : s.status = .running)
    (hf : P[s.pc]? = some ⟨none, .scalar (.integerBinary .bitAnd false .w32 dst a b)⟩)
    (ha : s.operand geometry coord0 a = .ok (.bits 32 av))
    (hb : s.operand geometry coord0 b = .ok (.bits 32 bv)) :
    MachineState.tick P geometry coord0 profile (memory p) O s =
      s.advance.write dst (.bits 32 (av &&& bv)) := by
  simp [MachineState.tick, hs, hf, MachineState.step, MachineState.evalOpcode,
    MachineState.evalScalar, ha, hb, machine_bits_self,
    IntegerWidth.bits, integerBinary, MachineState.chooseInteger,
    MachineState.writeIntegerResult, bind, Except.bind, pure, Except.pure]
  rfl

theorem step_shift_w32 (P : List Instruction) (p : Params) (profile : MachineProfile)
    (O : Oracle) (s : MachineState) (left signed : Bool)
    (dst : Register) (a cnt : Operand) (av cv : Word32)
    (hs : s.status = .running)
    (hf : P[s.pc]? = some ⟨none, .scalar (.shift left signed .w32 dst a cnt)⟩)
    (ha : s.operand geometry coord0 a = .ok (.bits 32 av))
    (hc : s.operand geometry coord0 cnt = .ok (.bits 32 cv)) :
    MachineState.tick P geometry coord0 profile (memory p) O s =
      s.advance.write dst (.bits 32 (integerShift left signed av cv)) := by
  simp [MachineState.tick, hs, hf, MachineState.step, MachineState.evalOpcode,
    MachineState.evalScalar, ha, hc, machine_bits_self,
    IntegerWidth.bits, MachineState.writeIntegerResult, bind, Except.bind, pure, Except.pure]

theorem step_bitNot_w32 (P : List Instruction) (p : Params) (profile : MachineProfile)
    (O : Oracle) (s : MachineState) (dst src : Register) (av : Word32)
    (hs : s.status = .running)
    (hf : P[s.pc]? = some ⟨none, .scalar (.integerUnary .bitNot .w32 dst (.register src))⟩)
    (ha : s.registers src = some (.bits 32 av)) :
    MachineState.tick P geometry coord0 profile (memory p) O s =
      s.advance.write dst (.bits 32 (~~~av)) := by
  simp [MachineState.tick, hs, hf, MachineState.step, MachineState.evalOpcode,
    MachineState.evalScalar, MachineState.operand, ha, machine_bits_self,
    IntegerWidth.bits, integerUnary, MachineState.writeIntegerResult,
    bind, Except.bind, pure, Except.pure]
  rfl

theorem step_cvt_u64_u32 (P : List Instruction) (p : Params) (profile : MachineProfile)
    (O : Oracle) (s : MachineState) (dst src : Register) (av : Word32)
    (hs : s.status = .running)
    (hf : P[s.pc]? = some ⟨none, .scalar (.integerConvert ⟨false, .w32, false, .w64⟩ dst (.register src))⟩)
    (ha : s.registers src = some (.bits 32 av)) :
    MachineState.tick P geometry coord0 profile (memory p) O s =
      s.advance.write dst (.bits 64 (av.setWidth 64)) := by
  simp [MachineState.tick, hs, hf, MachineState.step, MachineState.evalOpcode,
    MachineState.evalScalar, MachineState.readMoveOperand, MachineState.operand, ha,
    machine_bits_self, IntegerWidth.bits, IntegerConversion.apply,
    MachineState.writeMemoryValue, MachineState.canonicalInteger16Word,
    bind, Except.bind, pure, Except.pure]

end Cutlass.Bug0063BitAndReduce
