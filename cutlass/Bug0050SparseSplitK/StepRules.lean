import Common.Proof.Values.Integer16FrameRules
import Common.Proof.Execution.Memory.LoadSourceRules
import Common.Proof.Execution.Trace.RunRules
import cutlass.Bug0050SparseSplitK.SourceProof

namespace Cutlass.Bug0050SparseSplitK
open PTX.Model
set_option maxHeartbeats 400000

@[simp] theorem put_self {α : Type} (regs : Nat → α) (dst : Nat) (v : α) :
    PTX.put regs dst v dst = v := by simp [PTX.put]

@[simp] theorem put_ne {α : Type} (regs : Nat → α) {dst r : Nat} (v : α) (hne : r ≠ dst) :
    PTX.put regs dst v r = regs r := by simp [PTX.put, hne]

@[simp] theorem machine_bits_self {n : Nat} (v : BitVec n) :
    MachineState.bits n (.bits n v) = .ok v := by simp [MachineState.bits]

theorem truncate64 (x : Word64) : AddressWidth.truncate .b64 x = x := by
  apply BitVec.eq_of_toNat_eq
  simp [AddressWidth.truncate, AddressWidth.bits, Nat.mod_eq_of_lt x.isLt]

theorem thread_device (k : Tid) : (thread k).cta.cluster.device = 0 := by
  fin_cases k <;> rfl

theorem thread_launch (k : Tid) : (thread k).launch = geometry.launch :=
  LaunchGeometry.threadId_launch geometry (coord k)

/-! ### Memory Access & Event Constructors -/

def param64Value (p : Params) (slot : Fin 4) : Word64 :=
  match slot.val with
  | 0 => BitVec.ofNat 64 (p.base .inA)
  | 1 => BitVec.ofNat 64 (p.base .inB)
  | 2 => BitVec.ofNat 64 (p.base .inE)
  | _ => BitVec.ofNat 64 (p.base .outC)

def param64Offset (slot : Fin 4) : Word64 := BitVec.ofNat 64 (8 * slot.val)

theorem param64Offset_nat (slot : Fin 4) : (param64Offset slot).toNat = 8 * slot.val := by
  have := slot.isLt; simp [param64Offset, BitVec.toNat_ofNat]; omega

def param64Access (p : Params) (slot : Fin 4) : MemoryAccess SymbolicByte :=
  ⟨⟨.kernelParam 0 0, param64Offset slot, 8, by decide, by rw [param64Offset_nat]; have := slot.isLt; omega⟩,
    integerBytes 8 (param64Value p slot)⟩

def param32Access (p : Params) : MemoryAccess SymbolicByte :=
  ⟨⟨.kernelParam 0 0, BitVec.ofNat 64 32, 4, by decide, by decide⟩,
    integerBytes 4 (BitVec.ofNat 32 p.gemmKSize)⟩

def globalU32Access (p : Params) (buf : Buffer) (elemIdx : Nat)
    (hbound : p.base buf + 4 * elemIdx + 4 ≤ 2^64) (v : Word32) :
    MemoryAccess SymbolicByte :=
  ⟨⟨.global 0, BitVec.ofNat 64 (p.base buf + 4 * elemIdx), 4, by decide, by
    have hmod : (p.base buf + 4 * elemIdx) % 2^64 = p.base buf + 4 * elemIdx :=
      Nat.mod_eq_of_lt (by omega)
    rw [BitVec.toNat_ofNat, hmod]; omega⟩, integerBytes 4 v⟩

def startEvent (k : Tid) : Event SymbolicByte :=
  ⟨.program ⟨thread k, 0, 0, 0⟩, .threadStart⟩

def param64Event (p : Params) (k : Tid) (slot : Fin 4) : Event SymbolicByte :=
  ⟨.program ⟨thread k, slot.val + 1, 0, 0⟩,
    .memory ⟨.gpuThread (thread k), .load, ⟨.weak, none, .generic⟩, some (param64Access p slot), none⟩⟩

def param32Event (p : Params) (k : Tid) : Event SymbolicByte :=
  ⟨.program ⟨thread k, 5, 0, 0⟩,
    .memory ⟨.gpuThread (thread k), .load, ⟨.weak, none, .generic⟩, some (param32Access p), none⟩⟩

def loadGlobalU32Event (p : Params) (k : Tid) (buf : Buffer) (elemIdx : Nat)
    (hbound : p.base buf + 4 * elemIdx + 4 ≤ 2^64) (inst : Nat) (v : Word32) :
    Event SymbolicByte :=
  ⟨.program ⟨thread k, inst, 0, 0⟩,
    .memory ⟨.gpuThread (thread k), .load, ⟨.weak, none, .generic⟩,
      some (globalU32Access p buf elemIdx hbound v), none⟩⟩

def atomicCEvent (p : Params) (k : Tid) (hbound : p.base .outC + 4 ≤ 2^64)
    (oldVal addVal : Word32) : Event SymbolicByte :=
  ⟨.program ⟨thread k, 35, 0, 0⟩,
    .memory ⟨.gpuThread (thread k), .atomic, ⟨.relaxed, some .gpu, .generic⟩,
      some (globalU32Access p .outC 0 (by omega) oldVal),
      some (globalU32Access p .outC 0 (by omega) (oldVal + addVal))⟩⟩

def exitEvent (k : Tid) : Event SymbolicByte :=
  ⟨.program ⟨thread k, 36, 0, 0⟩, .threadExit⟩

/-! ### Access Validity & Parameter Read Helpers -/

theorem param64_byte_resolves (p : Params) (slot : Fin 4) (i : Fin 8) :
    (memory p).layout ((param64Access p slot).footprint.byteAt i) = some ⟨4, 8 * slot.val + i.val⟩ := by
  have hs := slot.isLt; have hi := i.isLt
  have hbound : 8 * slot.val + i.val < 36 := by omega
  have hm : (8 * slot.val + i.val) % 18446744073709551616 = 8 * slot.val + i.val :=
    Nat.mod_eq_of_lt (by omega)
  simp [memory, param64Access, Footprint.byteAt, param64Offset_nat, BitVec.toNat_ofNat, hm, hbound]

theorem param32_byte_resolves (p : Params) (i : Fin 4) :
    (memory p).layout ((param32Access p).footprint.byteAt i) = some ⟨4, 32 + i.val⟩ := by
  fin_cases i <;> simp [memory, param32Access, Footprint.byteAt]

theorem param64_access_valid (p : Params) (k : Tid) (slot : Fin 4) :
    MachineState.makeMemoryAccess (memory p) (thread k) .param (param64Offset slot)
      ⟨8, by decide, integerBytes 8 (param64Value p slot)⟩ 8 = .ok (param64Access p slot) := by
  apply MachineState.makeMemoryAccess_of_valid (hinput := rfl) (memory p) (thread k) .param
    (param64Offset slot) _ 8 ⟨.kernelParam 0 0, param64Offset slot⟩
  · fin_cases k <;> simp [memory, AddressModel.resolve, AddressModel.directTarget, AddressWidths.forSpace,
      truncate64, thread, geometry, coord, LaunchGeometry.threadId]
  · decide
  · rw [param64Offset_nat]; have := slot.isLt; omega
  · rw [param64Offset_nat]; omega
  · intro i
    have hi : i.val < 8 := i.isLt
    have him : i.val % 18446744073709551616 = i.val := Nat.mod_eq_of_lt (by omega)
    fin_cases k <;> simp [memory, AddressModel.resolve, AddressModel.directTarget, AddressWidths.forSpace,
      truncate64, thread, geometry, coord, LaunchGeometry.threadId,
      Footprint.byteAt, BitVec.add_def, param64Offset_nat, him]
  · intro i
    change ((memory p).layout ((param64Access p slot).footprint.byteAt i)).isSome = true
    rw [param64_byte_resolves p slot i]; rfl

theorem param32_access_valid (p : Params) (k : Tid) :
    MachineState.makeMemoryAccess (memory p) (thread k) .param (BitVec.ofNat 64 32)
      ⟨4, by decide, integerBytes 4 (BitVec.ofNat 32 p.gemmKSize)⟩ 4 = .ok (param32Access p) := by
  apply MachineState.makeMemoryAccess_of_valid (hinput := rfl) (memory p) (thread k) .param
    (BitVec.ofNat 64 32) _ 4 ⟨.kernelParam 0 0, BitVec.ofNat 64 32⟩
  · fin_cases k <;> simp [memory, AddressModel.resolve, AddressModel.directTarget, AddressWidths.forSpace,
      truncate64, thread, geometry, coord, LaunchGeometry.threadId]
  · decide
  · decide
  · decide
  · intro i
    fin_cases k <;> fin_cases i <;>
      simp [memory, AddressModel.resolve, AddressModel.directTarget, AddressWidths.forSpace,
        truncate64, thread, geometry, coord, LaunchGeometry.threadId, Footprint.byteAt]
  · intro i
    change ((memory p).layout ((param32Access p).footprint.byteAt i)).isSome = true
    rw [param32_byte_resolves p i]; rfl

theorem param64_readLoadValue (p : Params) (k : Tid) (O : Oracle) (q : Nat) (slot : Fin 4) :
    MachineState.readLoadValue (memory p) (thread k) O q .param (param64Offset slot) (.unsigned .w64) =
      .ok (.bits 64 (param64Value p slot)) := by
  have resolved : (memory p).addressing.resolve (thread k) .param (param64Offset slot) =
      some ⟨.kernelParam 0 0, param64Offset slot⟩ := by
    fin_cases k <;> simp [memory, AddressModel.resolve, AddressModel.directTarget, AddressWidths.forSpace,
      truncate64, thread, geometry, coord, LaunchGeometry.threadId]
  have himg : ∀ i : Fin 8, (memory p).entryParameters
      ⟨.kernelParam 0 0, param64Offset slot + BitVec.ofNat 64 i.val⟩ =
      some (integerBytes 8 (param64Value p slot) i) := by
    intro i
    fin_cases slot <;> fin_cases i <;>
      simp [memory, EntryParameters.imageOfBytes, param64Offset, parameterByte,
        geometry, param64Value, integerBytes, bitBytes]
  have hbytes : EntryParameters.readBytes (memory p).entryParameters
      ⟨.kernelParam 0 0, param64Offset slot⟩ 8 (by decide) =
      some ⟨8, by decide, integerBytes 8 (param64Value p slot)⟩ :=
    EntryParameters.readBytes_of_image (memory p).entryParameters
      ⟨.kernelParam 0 0, param64Offset slot⟩
      ⟨8, by decide, integerBytes 8 (param64Value p slot)⟩
      (by simp only [param64Offset_nat]; have := slot.isLt; omega) himg
  have hdec : EntryParameters.decodePayload (.unsigned .w64)
      ⟨8, by decide, integerBytes 8 (param64Value p slot)⟩ =
      some (.bits 64 (param64Value p slot)) :=
    EntryParameters.decodePayload_unsigned .w64 (param64Value p slot)
  have hrv : EntryParameters.readValue (memory p).entryParameters
      ⟨.kernelParam 0 0, param64Offset slot⟩ (.unsigned .w64) =
      some (.bits 64 (param64Value p slot), ⟨8, by decide, integerBytes 8 (param64Value p slot)⟩) := by
    unfold EntryParameters.readValue
    change (EntryParameters.readBytes _ _ 8 (by decide) >>= fun payload =>
      EntryParameters.decodePayload (.unsigned .w64) payload >>= fun value => some (value, payload)) = _
    rw [hbytes]; dsimp only [bind, Option.bind]; rw [hdec]
  simp only [MachineState.readLoadValue, ↓reduceIte, resolved, bind, Except.bind]
  change (match EntryParameters.readValue (memory p).entryParameters
      ⟨.kernelParam 0 0, param64Offset slot⟩ (.unsigned .w64) with
    | some (value, _) => Except.ok value
    | none => Except.error (MachineFault.memory "missing or malformed kernel launch parameter")) = _
  rw [hrv]

theorem param32_readLoadValue (p : Params) (k : Tid) (O : Oracle) (q : Nat) :
    MachineState.readLoadValue (memory p) (thread k) O q .param (BitVec.ofNat 64 32) (.unsigned .w32) =
      .ok (.bits 32 (BitVec.ofNat 32 p.gemmKSize)) := by
  have resolved : (memory p).addressing.resolve (thread k) .param (BitVec.ofNat 64 32) =
      some ⟨.kernelParam 0 0, BitVec.ofNat 64 32⟩ := by
    fin_cases k <;> simp [memory, AddressModel.resolve, AddressModel.directTarget, AddressWidths.forSpace,
      truncate64, thread, geometry, coord, LaunchGeometry.threadId]
  have himg : ∀ i : Fin 4, (memory p).entryParameters
      ⟨.kernelParam 0 0, BitVec.ofNat 64 32 + BitVec.ofNat 64 i.val⟩ =
      some (integerBytes 4 (BitVec.ofNat 32 p.gemmKSize) i) := by
    intro i
    fin_cases i <;>
      simp [memory, EntryParameters.imageOfBytes, parameterByte, geometry, integerBytes, bitBytes]
  have hbytes : EntryParameters.readBytes (memory p).entryParameters
      ⟨.kernelParam 0 0, BitVec.ofNat 64 32⟩ 4 (by decide) =
      some ⟨4, by decide, integerBytes 4 (BitVec.ofNat 32 p.gemmKSize)⟩ :=
    EntryParameters.readBytes_of_image (memory p).entryParameters
      ⟨.kernelParam 0 0, BitVec.ofNat 64 32⟩
      ⟨4, by decide, integerBytes 4 (BitVec.ofNat 32 p.gemmKSize)⟩
      (by change (BitVec.ofNat 64 32).toNat + 4 ≤ 2^64; decide) himg
  have hdec : EntryParameters.decodePayload (.unsigned .w32)
      ⟨4, by decide, integerBytes 4 (BitVec.ofNat 32 p.gemmKSize)⟩ =
      some (.bits 32 (BitVec.ofNat 32 p.gemmKSize)) :=
    EntryParameters.decodePayload_unsigned .w32 (BitVec.ofNat 32 p.gemmKSize)
  have hrv : EntryParameters.readValue (memory p).entryParameters
      ⟨.kernelParam 0 0, BitVec.ofNat 64 32⟩ (.unsigned .w32) =
      some (.bits 32 (BitVec.ofNat 32 p.gemmKSize), ⟨4, by decide, integerBytes 4 (BitVec.ofNat 32 p.gemmKSize)⟩) := by
    unfold EntryParameters.readValue
    change (EntryParameters.readBytes (memory p).entryParameters ⟨.kernelParam 0 0, BitVec.ofNat 64 32⟩ 4 (by decide) >>= fun payload =>
      EntryParameters.decodePayload (.unsigned .w32) payload >>= fun value => some (value, payload)) = _
    rw [hbytes]; dsimp only [bind, Option.bind]; rw [hdec]
  simp only [MachineState.readLoadValue, ↓reduceIte, resolved, bind, Except.bind]
  change (match EntryParameters.readValue (memory p).entryParameters
      ⟨.kernelParam 0 0, BitVec.ofNat 64 32⟩ (.unsigned .w32) with
    | some (value, _) => Except.ok value
    | none => Except.error (MachineFault.memory "missing or malformed kernel launch parameter")) = _
  rw [hrv]

theorem globalU32_access_valid (p : Params) (k : Tid) (buf : Buffer) (elemIdx : Nat)
    (hElem : 4 * elemIdx + 4 ≤ buf.bytes)
    (noWrap : ∀ b : Buffer, p.base b + b.bytes ≤ 2^64)
    (aligned : ∀ b : Buffer, p.base b % 4 = 0)
    (disjoint : ∀ b1 b2 : Buffer, b1 ≠ b2 →
      p.base b1 + b1.bytes ≤ p.base b2 ∨ p.base b2 + b2.bytes ≤ p.base b1)
    (v : Word32) :
    MachineState.makeMemoryAccess (memory p) (thread k) .global
      (BitVec.ofNat 64 (p.base buf + 4 * elemIdx))
      ⟨4, by decide, integerBytes 4 v⟩ 4 =
      .ok (globalU32Access p buf elemIdx (by have := noWrap buf; omega) v) := by
  have hb := noWrap buf
  have hal := aligned buf
  have hbase : (BitVec.ofNat 64 (p.base buf + 4 * elemIdx)).toNat = p.base buf + 4 * elemIdx := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  apply MachineState.makeMemoryAccess_of_valid (hinput := rfl) (memory p) (thread k) .global
    (BitVec.ofNat 64 (p.base buf + 4 * elemIdx)) _ 4
    ⟨.global 0, BitVec.ofNat 64 (p.base buf + 4 * elemIdx)⟩
  · fin_cases k <;> simp [memory, AddressModel.resolve, AddressModel.directTarget, AddressWidths.forSpace,
      truncate64, thread, geometry, coord, LaunchGeometry.threadId]
  · decide
  · rw [hbase]; omega
  · rw [hbase]; omega
  · intro i
    have hi : i.val < 4 := i.isLt
    have him : i.val % 18446744073709551616 = i.val := Nat.mod_eq_of_lt (by omega)
    fin_cases k <;> simp [memory, AddressModel.resolve, AddressModel.directTarget, AddressWidths.forSpace,
      truncate64, thread, geometry, coord, LaunchGeometry.threadId,
      Footprint.byteAt, BitVec.add_def, hbase, him]
  · intro i
    have hi : i.val < 4 := i.isLt
    change ((memory p).layout ⟨.global 0, BitVec.ofNat 64 ((BitVec.ofNat 64 (p.base buf + 4 * elemIdx)).toNat + i.val)⟩).isSome = true
    rw [hbase, Nat.add_assoc, memory_global_buffer p noWrap disjoint buf (4 * elemIdx + i.val) (by omega)]
    rfl

theorem global_param_alias_none (p : Params) (k : Tid) (raw : Word64) :
    (memory p).addressing.parameterAliasOfGlobal (thread k) raw = .ok none := by
  simp [AddressModel.parameterAliasOfGlobal, AddressModel.parameterAliasWindows, memory,
    pure, Except.pure]

theorem global_not_param (p : Params) (k : Tid) (raw : Word64) :
    (memory p).addressing.entryParameterAddress (thread k) .global raw = .ok none := by
  simp [AddressModel.entryParameterAddress, global_param_alias_none]

theorem addr_add_ofInt (base disp : Nat) (h : base + disp < 2^64) (hd : disp < 2^31) :
    BitVec.ofNat 64 base + BitVec.ofInt 64 (BitVec.ofNat 32 disp).toInt = BitVec.ofNat 64 (base + disp) := by
  have hti : (BitVec.ofNat 32 disp).toInt = (disp : Int) := by
    rw [BitVec.toInt_eq_toNat_cond]
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : disp < 2^32)]
    rw [ite_eq_left (by omega)]
  rw [hti, BitVec.ofInt_natCast]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega : base < 2^64), Nat.mod_eq_of_lt (by omega : disp < 2^64),
    Nat.mod_eq_of_lt (by omega : base + disp < 2^64)]

/-! ### Instruction Step Rules -/

theorem step_param64 (P : List Instruction) (p : Params) (profile : MachineProfile)
    (k : Tid) (O : Oracle) (s : MachineState) (slot : Fin 4) (dst : Register)
    (hs : s.status = .running)
    (hf : P[s.pc]? = some ⟨none, .load ⟨.unsigned .w64, .param, ⟨.weak, none, .generic⟩, dst,
      ⟨.immediate (.bits 64 (param64Offset slot)), 0⟩⟩⟩) :
    MachineState.tick P geometry (coord k) profile (memory p) O s =
      ((s.emitMemory geometry (coord k)
        ⟨.gpuThread (thread k), .load, ⟨.weak, none, .generic⟩, some (param64Access p slot), none⟩).advance).write
        dst (.bits 64 (param64Value p slot)) := by
  have he : encodeMemoryValue (.unsigned .w64) (.bits 64 (param64Value p slot)) =
      some ⟨8, by decide, integerBytes 8 (param64Value p slot)⟩ := rfl
  have ha := param64_access_valid p k slot
  have hsrc := param64_readLoadValue p k O s.query slot
  dsimp [thread] at ha hsrc
  simp only [MachineState.tick, hs, hf, MachineState.step, MachineState.evalOpcode]
  have hev : s.evalLoad geometry (coord k) (memory p) O
      ⟨.unsigned .w64, .param, ⟨.weak, none, .generic⟩, dst,
        ⟨.immediate (.bits 64 (param64Offset slot)), 0⟩⟩ =
      .ok (((s.emitMemory geometry (coord k)
        ⟨.gpuThread (thread k), .load, ⟨.weak, none, .generic⟩, some (param64Access p slot), none⟩).advance).write
        dst (.bits 64 (param64Value p slot))) := by
    simp [MachineState.evalLoad, MachineState.memoryPointer, MachineState.pointerBits,
      MachineState.operand, hsrc, he, ordinaryMemorySemanticsIn,
      MemoryOperation.wellFormed, MemoryAttributes.wellFormed, ha,
      MachineState.loadNextQuery, MachineState.emitMemory, MachineState.write,
      pure, bind, Except.bind, Except.pure, thread, MachineState.advance]
    exact MachineState.writeMemoryValue_of_noninteger16 _ _ _ _ rfl
  rw [hev]

theorem step_param32 (P : List Instruction) (p : Params) (profile : MachineProfile)
    (k : Tid) (O : Oracle) (s : MachineState) (dst : Register)
    (hs : s.status = .running)
    (hf : P[s.pc]? = some ⟨none, .load ⟨.unsigned .w32, .param, ⟨.weak, none, .generic⟩, dst,
      ⟨.immediate (.bits 64 (BitVec.ofNat 64 32)), 0⟩⟩⟩) :
    MachineState.tick P geometry (coord k) profile (memory p) O s =
      ((s.emitMemory geometry (coord k)
        ⟨.gpuThread (thread k), .load, ⟨.weak, none, .generic⟩, some (param32Access p), none⟩).advance).write
        dst (.bits 32 (BitVec.ofNat 32 p.gemmKSize)) := by
  have he : encodeMemoryValue (.unsigned .w32) (.bits 32 (BitVec.ofNat 32 p.gemmKSize)) =
      some ⟨4, by decide, integerBytes 4 (BitVec.ofNat 32 p.gemmKSize)⟩ := rfl
  have ha := param32_access_valid p k
  have hsrc := param32_readLoadValue p k O s.query
  dsimp [thread] at ha hsrc
  simp only [MachineState.tick, hs, hf, MachineState.step, MachineState.evalOpcode]
  have hev : s.evalLoad geometry (coord k) (memory p) O
      ⟨.unsigned .w32, .param, ⟨.weak, none, .generic⟩, dst,
        ⟨.immediate (.bits 64 (BitVec.ofNat 64 32)), 0⟩⟩ =
      .ok (((s.emitMemory geometry (coord k)
        ⟨.gpuThread (thread k), .load, ⟨.weak, none, .generic⟩, some (param32Access p), none⟩).advance).write
        dst (.bits 32 (BitVec.ofNat 32 p.gemmKSize))) := by
    simp [MachineState.evalLoad, MachineState.memoryPointer, MachineState.pointerBits,
      MachineState.operand, hsrc, he, ordinaryMemorySemanticsIn,
      MemoryOperation.wellFormed, MemoryAttributes.wellFormed, ha,
      MachineState.loadNextQuery, MachineState.emitMemory, MachineState.write,
      pure, bind, Except.bind, Except.pure, thread, MachineState.advance]
    exact MachineState.writeMemoryValue_of_noninteger16 _ _ _ _ rfl
  rw [hev]

theorem step_cvta_global (P : List Instruction) (p : Params) (profile : MachineProfile)
    (k : Tid) (O : Oracle) (s : MachineState) (dst src : Register) (raw : Word64)
    (hs : s.status = .running)
    (hf : P[s.pc]? = some ⟨none, .addressConversion ⟨.fromGeneric, .global, .b64, dst, .register src⟩⟩)
    (hr : s.registers src = some (.bits 64 raw)) :
    MachineState.tick P geometry (coord k) profile (memory p) O s =
      s.advance.write dst (.bits 64 raw) := by
  have hconv : (memory p).addressing.convertAddress (geometry.threadId (coord k))
      .fromGeneric .global raw = .ok raw := by
    have hcta : (geometry.threadId (coord k)).cta.cluster.device = 0 := thread_device k
    simp only [AddressModel.convertAddress, AddressModel.cvtaFromGeneric,
      AddressModel.cvtaOrdinaryTargetSpace, AddressModel.resolve, AddressModel.matchingWindows,
      memory, AddressModel.directTarget, AddressWidths.forSpace, truncate64, hcta]
    simp [pure, Except.pure]
  simp only [MachineState.tick, hs, hf, MachineState.step, MachineState.evalOpcode,
    MachineState.evalAddressConversion, MachineState.operand, hr, MachineState.bits, AddressWidth.bits]
  simp [hconv, raw.isLt, bind, Except.bind, pure, Except.pure, Except.mapError]

theorem step_mov_ctaidZ (P : List Instruction) (p : Params) (profile : MachineProfile)
    (k : Tid) (O : Oracle) (s : MachineState) (dst : Register)
    (hs : s.status = .running)
    (hf : P[s.pc]? = some ⟨none, .scalar (.move (.unsigned .w32) dst (.special .ctaidZ))⟩) :
    MachineState.tick P geometry (coord k) profile (memory p) O s =
      s.advance.write dst (.bits 32 (BitVec.ofNat 32 k.val)) := by
  simp [MachineState.tick, hs, hf, MachineState.step, MachineState.evalOpcode,
    MachineState.evalScalar, MachineState.readMoveOperand, MachineState.operand,
    MachineState.requireMoveType, MachineState.moveTypeAccepts, ScalarType.acceptsRegister,
    ScalarType.accepts, IntegerWidth.bits,
    MachineState.writeInputValue, MachineState.writeMemoryValue, MachineState.write,
    coord, specialRegisterValue, bind, Except.bind, pure, Except.pure]
  rfl

theorem step_mul_lo_s32 (P : List Instruction) (p : Params) (profile : MachineProfile)
    (k : Tid) (O : Oracle) (s : MachineState) (dst a b : Register) (va vb : Word32)
    (hs : s.status = .running)
    (hf : P[s.pc]? = some ⟨none, .scalar (.product .low true .w32 dst (.register a) (.register b))⟩)
    (ha : s.registers a = some (.bits 32 va)) (hb : s.registers b = some (.bits 32 vb)) :
    MachineState.tick P geometry (coord k) profile (memory p) O s =
      s.advance.write dst (.bits 32 (va * vb)) := by
  simp [MachineState.tick, hs, hf, MachineState.step, MachineState.evalOpcode,
    MachineState.evalScalar, MachineState.operand, ha, hb, machine_bits_self,
    IntegerWidth.bits, MachineState.productBits, MachineState.productWidth,
    MachineState.writeIntegerResult, MachineProfile.retainInteger16,
    bind, Except.bind, pure, Except.pure]
  rfl

theorem step_mul_wide_u32_imm (P : List Instruction) (p : Params) (profile : MachineProfile)
    (k : Tid) (O : Oracle) (s : MachineState) (dst a : Register) (va imm : Word32)
    (hs : s.status = .running)
    (hf : P[s.pc]? = some ⟨none, .scalar (.product .wide false .w32 dst (.register a) (.immediate (.bits 32 imm)))⟩)
    (ha : s.registers a = some (.bits 32 va)) :
    MachineState.tick P geometry (coord k) profile (memory p) O s =
      s.advance.write dst (.bits 64 (va.zeroExtend 64 * imm.zeroExtend 64)) := by
  simp [MachineState.tick, hs, hf, MachineState.step, MachineState.evalOpcode,
    MachineState.evalScalar, MachineState.operand, ha, machine_bits_self,
    IntegerWidth.bits, MachineState.productBits, MachineState.productWidth,
    integerWideProduct, MachineState.writeIntegerResult, MachineProfile.retainInteger16,
    bind, Except.bind, pure, Except.pure]
  rfl

theorem step_shr_u32_imm (P : List Instruction) (p : Params) (profile : MachineProfile)
    (k : Tid) (O : Oracle) (s : MachineState) (dst a : Register) (va amt : Word32)
    (hamt : amt.toNat ≤ 32)
    (hs : s.status = .running)
    (hf : P[s.pc]? = some ⟨none, .scalar (.shift false false .w32 dst (.register a) (.immediate (.bits 32 amt)))⟩)
    (ha : s.registers a = some (.bits 32 va)) :
    MachineState.tick P geometry (coord k) profile (memory p) O s =
      s.advance.write dst (.bits 32 (va >>> amt.toNat)) := by
  simp [MachineState.tick, hs, hf, MachineState.step, MachineState.evalOpcode,
    MachineState.evalScalar, MachineState.operand, ha, machine_bits_self,
    IntegerWidth.bits, integerShift, MachineState.writeIntegerResult,
    MachineProfile.retainInteger16, Nat.min_eq_left hamt,
    bind, Except.bind, pure, Except.pure]
  rfl

theorem step_shl_b32_imm (P : List Instruction) (p : Params) (profile : MachineProfile)
    (k : Tid) (O : Oracle) (s : MachineState) (dst a : Register) (va amt : Word32)
    (hamt : amt.toNat ≤ 32)
    (hs : s.status = .running)
    (hf : P[s.pc]? = some ⟨none, .scalar (.shift true false .w32 dst (.register a) (.immediate (.bits 32 amt)))⟩)
    (ha : s.registers a = some (.bits 32 va)) :
    MachineState.tick P geometry (coord k) profile (memory p) O s =
      s.advance.write dst (.bits 32 (va <<< amt.toNat)) := by
  simp [MachineState.tick, hs, hf, MachineState.step, MachineState.evalOpcode,
    MachineState.evalScalar, MachineState.operand, ha, machine_bits_self,
    IntegerWidth.bits, integerShift, MachineState.writeIntegerResult,
    MachineProfile.retainInteger16, Nat.min_eq_left hamt,
    bind, Except.bind, pure, Except.pure]
  rfl

theorem step_and_b32_imm (P : List Instruction) (p : Params) (profile : MachineProfile)
    (k : Tid) (O : Oracle) (s : MachineState) (dst a : Register) (va imm : Word32)
    (hs : s.status = .running)
    (hf : P[s.pc]? = some ⟨none, .scalar (.integerBinary .bitAnd false .w32 dst (.register a) (.immediate (.bits 32 imm)))⟩)
    (ha : s.registers a = some (.bits 32 va)) :
    MachineState.tick P geometry (coord k) profile (memory p) O s =
      s.advance.write dst (.bits 32 (va &&& imm)) := by
  simp [MachineState.tick, hs, hf, MachineState.step, MachineState.evalOpcode,
    MachineState.evalScalar, MachineState.operand, ha, machine_bits_self,
    IntegerWidth.bits, integerBinary, MachineState.chooseInteger,
    MachineState.writeIntegerResult, MachineProfile.retainInteger16,
    bind, Except.bind, pure, Except.pure]
  rfl

theorem step_add_s32 (P : List Instruction) (p : Params) (profile : MachineProfile)
    (k : Tid) (O : Oracle) (s : MachineState) (dst a b : Register) (va vb : Word32)
    (hs : s.status = .running)
    (hf : P[s.pc]? = some ⟨none, .scalar (.integerBinary .add true .w32 dst (.register a) (.register b))⟩)
    (ha : s.registers a = some (.bits 32 va)) (hb : s.registers b = some (.bits 32 vb)) :
    MachineState.tick P geometry (coord k) profile (memory p) O s =
      s.advance.write dst (.bits 32 (va + vb)) := by
  simp [MachineState.tick, hs, hf, MachineState.step, MachineState.evalOpcode,
    MachineState.evalScalar, MachineState.operand, ha, hb, machine_bits_self,
    IntegerWidth.bits, integerBinary, MachineState.chooseInteger,
    MachineState.writeIntegerResult, MachineProfile.retainInteger16,
    bind, Except.bind, pure, Except.pure]
  rfl

theorem step_add_s64 (P : List Instruction) (p : Params) (profile : MachineProfile)
    (k : Tid) (O : Oracle) (s : MachineState) (dst a b : Register) (va vb : Word64)
    (hs : s.status = .running)
    (hf : P[s.pc]? = some ⟨none, .scalar (.integerBinary .add true .w64 dst (.register a) (.register b))⟩)
    (ha : s.registers a = some (.bits 64 va)) (hb : s.registers b = some (.bits 64 vb)) :
    MachineState.tick P geometry (coord k) profile (memory p) O s =
      s.advance.write dst (.bits 64 (va + vb)) := by
  simp [MachineState.tick, hs, hf, MachineState.step, MachineState.evalOpcode,
    MachineState.evalScalar, MachineState.operand, ha, hb, machine_bits_self,
    IntegerWidth.bits, integerBinary, MachineState.chooseInteger,
    MachineState.writeIntegerResult, MachineProfile.retainInteger16,
    bind, Except.bind, pure, Except.pure]
  rfl

theorem step_mad_lo_s32 (P : List Instruction) (p : Params) (profile : MachineProfile)
    (k : Tid) (O : Oracle) (s : MachineState) (dst a b c : Register) (va vb vc : Word32)
    (hs : s.status = .running)
    (hf : P[s.pc]? = some ⟨none, .scalar (.integerMad .low true .w32 dst (.register a) (.register b) (.register c))⟩)
    (ha : s.registers a = some (.bits 32 va)) (hb : s.registers b = some (.bits 32 vb))
    (hc : s.registers c = some (.bits 32 vc)) :
    MachineState.tick P geometry (coord k) profile (memory p) O s =
      s.advance.write dst (.bits 32 (va * vb + vc)) := by
  simp [MachineState.tick, hs, hf, MachineState.step, MachineState.evalOpcode,
    MachineState.evalScalar, MachineState.operand, ha, hb, hc, machine_bits_self,
    IntegerWidth.bits, MachineState.productBits, MachineState.productWidth,
    MachineState.writeIntegerResult, MachineProfile.retainInteger16,
    bind, Except.bind, pure, Except.pure]
  rfl

theorem step_global_load_u32_forward (P : List Instruction) (p : Params) (profile : MachineProfile)
    (k : Tid) (O : Oracle) (s : MachineState)
    (buf : Buffer) (baseElem dispWords : Nat) (dst ptr : Register) (v : Word32)
    (hElem : 4 * (baseElem + dispWords) + 4 ≤ buf.bytes)
    (hDisp : 4 * dispWords < 2^31)
    (noWrap : ∀ b : Buffer, p.base b + b.bytes ≤ 2^64)
    (aligned : ∀ b : Buffer, p.base b % 4 = 0)
    (disjoint : ∀ b1 b2 : Buffer, b1 ≠ b2 →
      p.base b1 + b1.bytes ≤ p.base b2 ∨ p.base b2 + b2.bytes ≤ p.base b1)
    (hs : s.status = .running)
    (hf : P[s.pc]? = some ⟨none, .load ⟨.unsigned .w32, .global, ⟨.weak, none, .generic⟩, dst,
      ⟨.register ptr, BitVec.ofNat 32 (4 * dispWords)⟩⟩⟩)
    (hptr : s.registers ptr = some (.bits 64 (BitVec.ofNat 64 (p.base buf + 4 * baseElem))))
    (hO : O s.query = .scalar (.bits 32 v)) :
    MachineState.tick P geometry (coord k) profile (memory p) O s =
      (({ (s.emitMemory geometry (coord k)
        ⟨.gpuThread (thread k), .load, ⟨.weak, none, .generic⟩,
          some (globalU32Access p buf (baseElem + dispWords) (by have := noWrap buf; omega) v), none⟩).advance
        with query := s.query + 1 }).write dst (.bits 32 v)) := by
  have hnw := noWrap buf
  have hraw : BitVec.ofNat 64 (p.base buf + 4 * baseElem) + BitVec.ofInt 64 (BitVec.ofNat 32 (4 * dispWords)).toInt =
      BitVec.ofNat 64 (p.base buf + 4 * (baseElem + dispWords)) := by
    rw [addr_add_ofInt (p.base buf + 4 * baseElem) (4 * dispWords) (by omega) hDisp]
    congr 1; omega
  have hp : s.memoryPointer geometry (coord k) ⟨.register ptr, BitVec.ofNat 32 (4 * dispWords)⟩ =
      .ok (BitVec.ofNat 64 (p.base buf + 4 * (baseElem + dispWords))) := by
    simp [MachineState.memoryPointer, MachineState.pointerBits, MachineState.operand, hptr,
      bind, Except.bind, pure, Except.pure, hraw]
  have he : encodeMemoryValue (.unsigned .w32) (.bits 32 v) = some ⟨4, by decide, integerBytes 4 v⟩ := rfl
  have ha := globalU32_access_valid p k buf (baseElem + dispWords) hElem noWrap aligned disjoint v
  have hnp := global_not_param p k (BitVec.ofNat 64 (p.base buf + 4 * (baseElem + dispWords)))
  dsimp [thread] at ha hnp
  simp only [MachineState.tick, hs, hf, MachineState.step, MachineState.evalOpcode]
  have hev : s.evalLoad geometry (coord k) (memory p) O
      ⟨.unsigned .w32, .global, ⟨.weak, none, .generic⟩, dst,
        ⟨.register ptr, BitVec.ofNat 32 (4 * dispWords)⟩⟩ =
      .ok (({ (s.emitMemory geometry (coord k)
        ⟨.gpuThread (thread k), .load, ⟨.weak, none, .generic⟩,
          some (globalU32Access p buf (baseElem + dispWords) (by omega) v), none⟩).advance
        with query := s.query + 1 }).write dst (.bits 32 v)) := by
    simp only [MachineState.evalLoad]
    simp [MachineState.readLoadValue, MachineState.loadNextQuery, hp, hnp,
      MachineState.inputNextQuery, MachineState.readOracle, MachineState.requireLoadType,
      MachineState.requireType, ScalarType.accepts, IntegerWidth.bits, he, ha, hO,
      ordinaryMemorySemanticsIn, MemoryOperation.wellFormed, MemoryAttributes.wellFormed,
      pure, bind, Except.bind, Except.pure, Except.mapError, thread]
    exact MachineState.writeMemoryValue_of_noninteger16 _ (.unsigned .w32) _ _ rfl
  rw [hev]

theorem step_global_load_u32_backward (P : List Instruction) (p : Params) (profile : MachineProfile)
    (k : Tid) (O : Oracle) (s : MachineState)
    (buf : Buffer) (baseElem dispWords : Nat) (dst ptr : Register)
    (hElem : 4 * (baseElem + dispWords) + 4 ≤ buf.bytes)
    (hDisp : 4 * dispWords < 2^31)
    (noWrap : ∀ b : Buffer, p.base b + b.bytes ≤ 2^64)
    (aligned : ∀ b : Buffer, p.base b % 4 = 0)
    (disjoint : ∀ b1 b2 : Buffer, b1 ≠ b2 →
      p.base b1 + b1.bytes ≤ p.base b2 ∨ p.base b2 + b2.bytes ≤ p.base b1)
    (hs : s.status = .running)
    (hf : P[s.pc]? = some ⟨none, .load ⟨.unsigned .w32, .global, ⟨.weak, none, .generic⟩, dst,
      ⟨.register ptr, BitVec.ofNat 32 (4 * dispWords)⟩⟩⟩)
    (hptr : s.registers ptr = some (.bits 64 (BitVec.ofNat 64 (p.base buf + 4 * baseElem))))
    (hnf : (MachineState.tick P geometry (coord k) profile (memory p) O s).status = .running) :
    ∃ v : Word32,
      O s.query = .scalar (.bits 32 v) ∧
      MachineState.tick P geometry (coord k) profile (memory p) O s =
        (({ (s.emitMemory geometry (coord k)
          ⟨.gpuThread (thread k), .load, ⟨.weak, none, .generic⟩,
            some (globalU32Access p buf (baseElem + dispWords) (by have := noWrap buf; omega) v), none⟩).advance
          with query := s.query + 1 }).write dst (.bits 32 v)) := by
  have hnw := noWrap buf
  have hraw : BitVec.ofNat 64 (p.base buf + 4 * baseElem) + BitVec.ofInt 64 (BitVec.ofNat 32 (4 * dispWords)).toInt =
      BitVec.ofNat 64 (p.base buf + 4 * (baseElem + dispWords)) := by
    rw [addr_add_ofInt (p.base buf + 4 * baseElem) (4 * dispWords) (by omega) hDisp]
    congr 1; omega
  have hok : ∃ next, s.evalLoad geometry (coord k) (memory p) O
      ⟨.unsigned .w32, .global, ⟨.weak, none, .generic⟩, dst,
        ⟨.register ptr, BitVec.ofNat 32 (4 * dispWords)⟩⟩ = .ok next := by
    simp only [MachineState.tick, hs, hf, MachineState.step, MachineState.evalOpcode] at hnf
    cases he : s.evalLoad geometry (coord k) (memory p) O
        ⟨.unsigned .w32, .global, ⟨.weak, none, .generic⟩, dst,
          ⟨.register ptr, BitVec.ofNat 32 (4 * dispWords)⟩⟩ with
    | ok next => exact ⟨next, rfl⟩
    | error err =>
      change (match s.evalLoad geometry (coord k) (memory p) O
        ⟨.unsigned .w32, .global, ⟨.weak, none, .generic⟩, dst,
          ⟨.register ptr, BitVec.ofNat 32 (4 * dispWords)⟩⟩ with
        | .ok state => state
        | .error reason => { s with status := .fault reason }).status = .running at hnf
      rw [he] at hnf; simp at hnf
  obtain ⟨next, he⟩ := hok
  obtain ⟨raw, value, _, _, hpt, hread, htype, _, _, _, _, _, _, _⟩ :=
    MachineState.evalLoad_data_provenance s next geometry (coord k) (memory p) O _ he
  have hp : s.memoryPointer geometry (coord k) ⟨.register ptr, BitVec.ofNat 32 (4 * dispWords)⟩ =
      .ok (BitVec.ofNat 64 (p.base buf + 4 * (baseElem + dispWords))) := by
    simp [MachineState.memoryPointer, MachineState.pointerBits, MachineState.operand, hptr,
      bind, Except.bind, pure, Except.pure, hraw]
  have hrawEq : raw = BitVec.ofNat 64 (p.base buf + 4 * (baseElem + dispWords)) := by
    injection (hpt.symm.trans hp)
  subst hrawEq
  have ord := global_not_param p k (BitVec.ofNat 64 (p.base buf + 4 * (baseElem + dispWords)))
  dsimp [thread] at ord
  have hO := MachineState.readLoadValue_oracle_of_nonparam
    (memory p) (geometry.threadId (coord k)) O s.query .global
    (BitVec.ofNat 64 (p.base buf + 4 * (baseElem + dispWords)))
    (.unsigned .w32) value (by decide) ord hread
  cases value with
  | bits w v =>
    have hw : w = 32 := by
      simpa [ScalarType.acceptsMemoryRead, ScalarType.accepts, IntegerWidth.bits] using htype
    subst hw
    exact ⟨v, hO, step_global_load_u32_forward P p profile k O s buf baseElem dispWords dst ptr v
      hElem hDisp noWrap aligned disjoint hs hf hptr hO⟩
  | predicate _ | real _ _ | packedReal _ _ _ =>
    simp [ScalarType.acceptsMemoryRead, ScalarType.accepts] at htype

theorem step_atomic_add_u32_forward (P : List Instruction) (p : Params) (profile : MachineProfile)
    (k : Tid) (O : Oracle) (s : MachineState)
    (dst ptr arg : Register) (oldVal addVal : Word32)
    (noWrap : ∀ b : Buffer, p.base b + b.bytes ≤ 2^64)
    (aligned : ∀ b : Buffer, p.base b % 4 = 0)
    (disjoint : ∀ b1 b2 : Buffer, b1 ≠ b2 →
      p.base b1 + b1.bytes ≤ p.base b2 ∨ p.base b2 + b2.bytes ≤ p.base b1)
    (hs : s.status = .running)
    (hf : P[s.pc]? = some ⟨none, .atomic ⟨.unsigned .w32, .global, ⟨.relaxed, some .gpu, .generic⟩,
      false, some dst, ⟨.register ptr, 0⟩, .register arg, none, .add⟩⟩)
    (hptr : s.registers ptr = some (.bits 64 (BitVec.ofNat 64 (p.base .outC))))
    (harg : s.registers arg = some (.bits 32 addVal))
    (hO : O s.query = .scalar (.bits 32 oldVal)) :
    MachineState.tick P geometry (coord k) profile (memory p) O s =
      (({ (s.emitMemory geometry (coord k)
        ⟨.gpuThread (thread k), .atomic, ⟨.relaxed, some .gpu, .generic⟩,
          some (globalU32Access p .outC 0 (by have := noWrap .outC; simp [Buffer.bytes] at *; omega) oldVal),
          some (globalU32Access p .outC 0 (by have := noWrap .outC; simp [Buffer.bytes] at *; omega) (oldVal + addVal))⟩).advance
        with query := s.query + 1 }).write dst (.bits 32 oldVal)) := by
  have hnw : p.base .outC + 4 ≤ 2^64 := by have := noWrap .outC; simp [Buffer.bytes] at *; omega
  let inst : ScalarAtomic := ⟨.unsigned .w32, .global, ⟨.relaxed, some .gpu, .generic⟩,
      false, some dst, ⟨.register ptr, 0⟩, .register arg, none, .add⟩
  let rdAcc := globalU32Access p .outC 0 (by omega) oldVal
  let wrAcc := globalU32Access p .outC 0 (by omega) (oldVal + addVal)
  have hread := globalU32_access_valid p k .outC 0 (by decide) noWrap aligned disjoint oldVal
  have hwrite := globalU32_access_valid p k .outC 0 (by decide) noWrap aligned disjoint (oldVal + addVal)
  simp only [Nat.mul_zero, Nat.add_zero] at hread hwrite
  have hoverlap : rdAcc.footprint = wrAcc.footprint := rfl
  have hwf : (MemoryOperation.mk (.gpuThread (thread k)) .atomic inst.attributes (some rdAcc) (some wrAcc)).wellFormed := by
    simp [MemoryOperation.wellFormed, MemoryAttributes.wellFormed, MemoryOperation.isRMW, inst, hoverlap]
    exact ⟨rfl, rfl, rfl⟩
  have hspace : rdAcc.footprint.space = .global 0 := rfl
  have hparamsWritable : MachineState.checkEntryParameterWrite (memory p) (geometry.threadId (coord k)) wrAcc.footprint = .ok () := by
    rw [MachineState.checkEntryParameterWrite_no_windows _ _ _ rfl]
    simp [wrAcc, globalU32Access]
  let d : MachineState.AtomicData :=
    ⟨BitVec.ofNat 64 (p.base .outC), .bits 32 oldVal, .bits 32 addVal, none, .bits 32 (oldVal + addVal),
      ⟨4, by decide, integerBytes 4 oldVal⟩, ⟨4, by decide, integerBytes 4 (oldVal + addVal)⟩,
      rdAcc, wrAcc⟩
  have heval : s.evalAtomic geometry (coord k) (memory p) O inst =
      .ok (({ (s.emitMemory geometry (coord k)
        ⟨.gpuThread (thread k), .atomic, inst.attributes, some rdAcc, some wrAcc⟩).advance
        with query := s.query + 1 }).write dst (.bits 32 oldVal)) := by
    apply MachineState.evalAtomic_of_data _ _ geometry (coord k) (memory p) O inst d
    refine ⟨?_, hO, rfl, ?_, rfl, rfl, rfl, rfl, rfl, hread, hwrite, Or.inl ⟨0, hspace⟩, hparamsWritable, rfl, hwf, ?_⟩
    · simp [MachineState.memoryPointer, MachineState.pointerBits, MachineState.operand, inst, hptr,
        bind, Except.bind, pure, Except.pure, d]
    · simp [MachineState.operand, inst, harg, d]
    · simp [MachineState.AtomicData.next, MachineState.AtomicData.operation,
        MachineState.emitMemory, MachineState.advance, MachineState.write, inst, thread, d]
  simp only [MachineState.tick, hs, hf, MachineState.step, MachineState.evalOpcode]
  change (match s.evalAtomic geometry (coord k) (memory p) O inst with
    | .ok state => state
    | .error reason => { s with status := .fault reason }) = _
  rw [heval]

theorem step_atomic_add_u32_backward (P : List Instruction) (p : Params) (profile : MachineProfile)
    (k : Tid) (O : Oracle) (s : MachineState)
    (dst ptr arg : Register) (addVal : Word32)
    (noWrap : ∀ b : Buffer, p.base b + b.bytes ≤ 2^64)
    (aligned : ∀ b : Buffer, p.base b % 4 = 0)
    (disjoint : ∀ b1 b2 : Buffer, b1 ≠ b2 →
      p.base b1 + b1.bytes ≤ p.base b2 ∨ p.base b2 + b2.bytes ≤ p.base b1)
    (hs : s.status = .running)
    (hf : P[s.pc]? = some ⟨none, .atomic ⟨.unsigned .w32, .global, ⟨.relaxed, some .gpu, .generic⟩,
      false, some dst, ⟨.register ptr, 0⟩, .register arg, none, .add⟩⟩)
    (hptr : s.registers ptr = some (.bits 64 (BitVec.ofNat 64 (p.base .outC))))
    (harg : s.registers arg = some (.bits 32 addVal))
    (hnf : (MachineState.tick P geometry (coord k) profile (memory p) O s).status = .running) :
    ∃ oldVal : Word32,
      O s.query = .scalar (.bits 32 oldVal) ∧
      MachineState.tick P geometry (coord k) profile (memory p) O s =
        (({ (s.emitMemory geometry (coord k)
          ⟨.gpuThread (thread k), .atomic, ⟨.relaxed, some .gpu, .generic⟩,
            some (globalU32Access p .outC 0 (by have := noWrap .outC; simp [Buffer.bytes] at *; omega) oldVal),
            some (globalU32Access p .outC 0 (by have := noWrap .outC; simp [Buffer.bytes] at *; omega) (oldVal + addVal))⟩).advance
          with query := s.query + 1 }).write dst (.bits 32 oldVal)) := by
  let inst : ScalarAtomic := ⟨.unsigned .w32, .global, ⟨.relaxed, some .gpu, .generic⟩,
      false, some dst, ⟨.register ptr, 0⟩, .register arg, none, .add⟩
  have hstep_ok : ∃ next, s.evalAtomic geometry (coord k) (memory p) O inst = .ok next := by
    simp only [MachineState.tick, hs, hf, MachineState.step, MachineState.evalOpcode] at hnf
    cases h : s.evalAtomic geometry (coord k) (memory p) O inst with
    | ok next => exact ⟨next, rfl⟩
    | error err =>
      change (match s.evalAtomic geometry (coord k) (memory p) O inst with
        | .ok state => state
        | .error reason => { s with status := .fault reason }).status = .running at hnf
      rw [h] at hnf; simp at hnf
  obtain ⟨next, hok⟩ := hstep_ok
  obtain ⟨⟨_, old, _, _, _, _, _, _, _⟩, _, hO, htold, _⟩ :=
    MachineState.evalAtomic_data_provenance s next geometry (coord k) (memory p) O inst hok
  dsimp only at hO htold
  cases old with
  | bits w v =>
    have hw : w = 32 := by simpa [ScalarType.accepts, IntegerWidth.bits, inst] using htold
    subst hw
    exact ⟨v, hO, step_atomic_add_u32_forward P p profile k O s dst ptr arg v addVal
      noWrap aligned disjoint hs hf hptr harg hO⟩
  | predicate _ | real _ _ | packedReal _ _ _ =>
    simp [ScalarType.accepts, inst] at htold

theorem step_exit (P : List Instruction) (p : Params) (profile : MachineProfile)
    (k : Tid) (O : Oracle) (s : MachineState)
    (hs : s.status = .running)
    (hf : P[s.pc]? = some ⟨none, .scalar .exit⟩) :
    MachineState.tick P geometry (coord k) profile (memory p) O s =
      { s.advance with
        status := .exited
        events := s.events ++ [⟨.program ⟨thread k, s.instruction, 0, 0⟩, .threadExit⟩] } := by
  simp [MachineState.tick, hs, hf, MachineState.step, MachineState.evalOpcode,
    MachineState.evalScalar, thread, pure, Except.pure]

end Cutlass.Bug0050SparseSplitK
