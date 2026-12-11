import Common.Proof.Values.Integer16FrameRules
import Common.Proof.Execution.Memory.LoadSourceRules
import Common.Proof.Execution.Trace.RunRules
import cutlass.Bug0018PipelineTail.SourceProof

namespace Cutlass.Bug0018PipelineTail
open PTX.Model
set_option maxHeartbeats 400000

@[simp] theorem put_self {α : Type} (regs : Nat → α) (dst : Nat) (v : α) :
    PTX.put regs dst v dst = v := by simp [PTX.put]

@[simp] theorem put_ne {α : Type} (regs : Nat → α) {dst r : Nat} (v : α) (hne : r ≠ dst) :
    PTX.put regs dst v r = regs r := by simp [PTX.put, hne]

@[simp] theorem machine_bits_self {n : Nat} (v : BitVec n) :
    MachineState.bits n (.bits n v) = .ok v := by simp [MachineState.bits]

theorem thread_launch (t : Tid) : (thread t).launch = geometry.launch :=
  LaunchGeometry.threadId_launch geometry (coord t)

/-! ### Memory Access & Event Constructors -/

def weakAttrs : MemoryAttributes := ⟨.weak, none, .generic⟩
def acqAttrs : MemoryAttributes := ⟨.acquire, some .cta, .generic⟩
def relAttrs : MemoryAttributes := ⟨.release, some .cta, .generic⟩

def param64Value (p : Params) (slot : Fin 2) : Word64 :=
  if slot.val = 0 then BitVec.ofNat 64 p.aBase else BitVec.ofNat 64 p.outBase

def param64Offset (slot : Fin 2) : Word64 := BitVec.ofNat 64 (8 * slot.val)

theorem param64Offset_nat (slot : Fin 2) : (param64Offset slot).toNat = 8 * slot.val := by
  have := slot.isLt; simp [param64Offset, BitVec.toNat_ofNat]; omega

def param64Access (p : Params) (slot : Fin 2) : MemoryAccess SymbolicByte :=
  ⟨⟨.kernelParam 0 0, param64Offset slot, 8, by decide, by rw [param64Offset_nat]; have := slot.isLt; omega⟩,
   integerBytes 8 (param64Value p slot)⟩

def param32Access (p : Params) : MemoryAccess SymbolicByte :=
  ⟨⟨.kernelParam 0 0, BitVec.ofNat 64 16, 4, by decide, by decide⟩,
   integerBytes 4 (BitVec.ofNat 32 p.kTiles)⟩

def globalU32Access (addr : Nat) (h : addr + 4 ≤ 2^64) (v : Word32) : MemoryAccess SymbolicByte :=
  ⟨⟨.global 0, BitVec.ofNat 64 addr, 4, by decide, by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : addr < 2^64)]; omega⟩,
   integerBytes 4 v⟩

def sharedU32Access (off : Nat) (h : off + 4 ≤ 68) (v : Word32) : MemoryAccess SymbolicByte :=
  ⟨⟨.shared cta0, BitVec.ofNat 64 off, 4, by decide, by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : off < 2^64)]; omega⟩,
   integerBytes 4 v⟩

def startEvent (t : Tid) : Event SymbolicByte :=
  ⟨.program ⟨thread t, 0, 0, 0⟩, .threadStart⟩

def param64Event (p : Params) (t : Tid) (slot : Fin 2) (inst : Nat) : Event SymbolicByte :=
  ⟨.program ⟨thread t, inst, 0, 0⟩,
    .memory ⟨.gpuThread (thread t), .load, weakAttrs, some (param64Access p slot), none⟩⟩

def param32Event (p : Params) (t : Tid) (inst : Nat) : Event SymbolicByte :=
  ⟨.program ⟨thread t, inst, 0, 0⟩,
    .memory ⟨.gpuThread (thread t), .load, weakAttrs, some (param32Access p), none⟩⟩

def loadGlobalU32Event (t : Tid) (addr : Nat) (h : addr + 4 ≤ 2^64) (inst : Nat) (v : Word32) :
    Event SymbolicByte :=
  ⟨.program ⟨thread t, inst, 0, 0⟩,
    .memory ⟨.gpuThread (thread t), .load, weakAttrs, some (globalU32Access addr h v), none⟩⟩

def storeGlobalU32Event (t : Tid) (addr : Nat) (h : addr + 4 ≤ 2^64) (inst : Nat) (v : Word32) :
    Event SymbolicByte :=
  ⟨.program ⟨thread t, inst, 0, 0⟩,
    .memory ⟨.gpuThread (thread t), .store, weakAttrs, none, some (globalU32Access addr h v)⟩⟩

def loadSharedU32Event (t : Tid) (attrs : MemoryAttributes) (off : Nat) (h : off + 4 ≤ 68)
    (inst : Nat) (v : Word32) : Event SymbolicByte :=
  ⟨.program ⟨thread t, inst, 0, 0⟩,
    .memory ⟨.gpuThread (thread t), .load, attrs, some (sharedU32Access off h v), none⟩⟩

def storeSharedU32Event (t : Tid) (attrs : MemoryAttributes) (off : Nat) (h : off + 4 ≤ 68)
    (inst : Nat) (v : Word32) : Event SymbolicByte :=
  ⟨.program ⟨thread t, inst, 0, 0⟩,
    .memory ⟨.gpuThread (thread t), .store, attrs, none, some (sharedU32Access off h v)⟩⟩

def exitEvent (t : Tid) (inst : Nat) : Event SymbolicByte :=
  ⟨.program ⟨thread t, inst, 0, 0⟩, .threadExit⟩

/-! ### Physical Byte Mapping Lemmas -/

theorem param64_byte_resolves (p : Params) (slot : Fin 2) (i : Fin 8) :
    (memory p).layout ((param64Access p slot).footprint.byteAt i) = some ⟨0, 8 * slot.val + i.val⟩ := by
  have hs := slot.isLt; have hi := i.isLt
  have hbound : 8 * slot.val + i.val < 20 := by omega
  have hm : (8 * slot.val + i.val) % 18446744073709551616 = 8 * slot.val + i.val :=
    Nat.mod_eq_of_lt (by omega)
  simp [memory, param64Access, Footprint.byteAt, param64Offset_nat, BitVec.toNat_ofNat, hm, hbound]

theorem param32_byte_resolves (p : Params) (i : Fin 4) :
    (memory p).layout ((param32Access p).footprint.byteAt i) = some ⟨0, 16 + i.val⟩ := by
  fin_cases i <;> simp [memory, param32Access, Footprint.byteAt]

theorem globalA_byte_resolves (p : Params) (aNoWrap : p.aBase + 64 ≤ 2^64)
    (idx : Nat) (hidx : idx < 16) (v : Word32) (i : Fin 4) :
    (memory p).layout ((globalU32Access (p.aBase + 4 * idx) (by omega) v).footprint.byteAt i) =
      some ⟨1, 4 * idx + i.val⟩ := by
  have hi := i.isLt
  have hmod : (p.aBase + 4 * idx) % 2^64 = p.aBase + 4 * idx := Nat.mod_eq_of_lt (by omega)
  have hadd : BitVec.ofNat 64 ((BitVec.ofNat 64 (p.aBase + 4 * idx)).toNat + i.val) =
      BitVec.ofNat 64 (p.aBase + (4 * idx + i.val)) := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_ofNat, hmod, Nat.add_assoc]
  simp only [globalU32Access, Footprint.byteAt]; rw [hadd]
  exact memory_global_a p aNoWrap (4 * idx + i.val) (by omega)

theorem globalOut_byte_resolves (p : Params) (outNoWrap : p.outBase + 4 ≤ 2^64)
    (disjoint : p.aBase + 64 ≤ p.outBase ∨ p.outBase + 4 ≤ p.aBase) (v : Word32) (i : Fin 4) :
    (memory p).layout ((globalU32Access p.outBase outNoWrap v).footprint.byteAt i) = some ⟨2, i.val⟩ := by
  have hi := i.isLt
  have hmod : p.outBase % 2^64 = p.outBase := Nat.mod_eq_of_lt (by omega)
  have hadd : BitVec.ofNat 64 ((BitVec.ofNat 64 p.outBase).toNat + i.val) =
      BitVec.ofNat 64 (p.outBase + i.val) := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_ofNat, hmod]
  simp only [globalU32Access, Footprint.byteAt]; rw [hadd]
  exact memory_global_out p outNoWrap disjoint i.val hi

theorem shared_byte_resolves (p : Params) (off : Nat) (hoff : off + 4 ≤ 68) (v : Word32) (i : Fin 4) :
    (memory p).layout ((sharedU32Access off hoff v).footprint.byteAt i) = some ⟨3, off + i.val⟩ := by
  have hi := i.isLt
  have hmod : off % 2^64 = off := Nat.mod_eq_of_lt (by omega)
  have hadd : BitVec.ofNat 64 ((BitVec.ofNat 64 off).toNat + i.val) =
      BitVec.ofNat 64 (off + i.val) := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_ofNat, hmod]
  simp only [sharedU32Access, Footprint.byteAt]; rw [hadd]
  exact memory_shared p (off + i.val) (by omega)

theorem access_atPhysical_iff {layout : Layout} {acc : MemoryAccess SymbolicByte}
    {byte : PhysicalByte} {v : SymbolicByte} :
    acc.atPhysical layout byte v ↔
      ∃ i : Fin acc.footprint.size, layout (acc.footprint.byteAt i) = some byte ∧ acc.payload i = v := by
  constructor
  · rintro ⟨addr, hat, hlay⟩
    dsimp only [MemoryAccess.atAddress] at hat
    split_ifs at hat with hcon
    · obtain ⟨hsp, hlo, hhi⟩ := hcon
      let i : Fin acc.footprint.size := ⟨addr.offset.toNat - acc.footprint.base.toNat, by omega⟩
      have hba : acc.footprint.byteAt i = addr := by
        rcases addr with ⟨sp, off⟩
        dsimp only at hsp hlo hhi
        simp only [Footprint.byteAt, i]
        have heq : BitVec.ofNat 64 (acc.footprint.base.toNat + (off.toNat - acc.footprint.base.toNat)) = off := by
          apply BitVec.eq_of_toNat_eq
          have hnob := acc.footprint.noWrap
          simp only [BitVec.toNat_ofNat]
          rw [Nat.mod_eq_of_lt (by omega)]; omega
        exact congrArg₂ ByteAddress.mk hsp.symm heq
      exact ⟨i, hba ▸ hlay, Option.some.inj hat⟩
  · rintro ⟨i, hlay, rfl⟩
    exact ⟨acc.footprint.byteAt i, MemoryAccess.atAddress_byteAt acc i, hlay⟩

theorem param64_atPhysical_iff (p : Params) (slot : Fin 2) (byte : PhysicalByte) (v : SymbolicByte) :
    (param64Access p slot).atPhysical (memory p).layout byte v ↔
      ∃ i : Fin 8, byte = ⟨0, 8 * slot.val + i.val⟩ ∧ v = integerBytes 8 (param64Value p slot) i := by
  rw [access_atPhysical_iff]
  constructor
  · rintro ⟨i, hl, hv⟩
    have hl' := param64_byte_resolves p slot i
    rw [hl'] at hl; exact ⟨i, (Option.some.inj hl).symm, hv.symm⟩
  · rintro ⟨i, rfl, rfl⟩; exact ⟨i, param64_byte_resolves p slot i, rfl⟩

theorem param32_atPhysical_iff (p : Params) (byte : PhysicalByte) (v : SymbolicByte) :
    (param32Access p).atPhysical (memory p).layout byte v ↔
      ∃ i : Fin 4, byte = ⟨0, 16 + i.val⟩ ∧ v = integerBytes 4 (BitVec.ofNat 32 p.kTiles) i := by
  rw [access_atPhysical_iff]
  constructor
  · rintro ⟨i, hl, hv⟩
    have hl' := param32_byte_resolves p i
    rw [hl'] at hl; exact ⟨i, (Option.some.inj hl).symm, hv.symm⟩
  · rintro ⟨i, rfl, rfl⟩; exact ⟨i, param32_byte_resolves p i, rfl⟩

theorem globalA_atPhysical_iff (p : Params) (aNoWrap : p.aBase + 64 ≤ 2^64)
    (idx : Nat) (hidx : idx < 16) (val : Word32) (byte : PhysicalByte) (v : SymbolicByte) :
    (globalU32Access (p.aBase + 4 * idx) (by omega) val).atPhysical (memory p).layout byte v ↔
      ∃ i : Fin 4, byte = ⟨1, 4 * idx + i.val⟩ ∧ v = integerBytes 4 val i := by
  rw [access_atPhysical_iff]
  constructor
  · rintro ⟨i, hl, hv⟩; rw [globalA_byte_resolves p aNoWrap idx hidx val i] at hl
    exact ⟨i, (Option.some.inj hl).symm, hv.symm⟩
  · rintro ⟨i, rfl, rfl⟩; exact ⟨i, globalA_byte_resolves p aNoWrap idx hidx val i, rfl⟩

theorem globalOut_atPhysical_iff (p : Params) (outNoWrap : p.outBase + 4 ≤ 2^64)
    (disjoint : p.aBase + 64 ≤ p.outBase ∨ p.outBase + 4 ≤ p.aBase)
    (val : Word32) (byte : PhysicalByte) (v : SymbolicByte) :
    (globalU32Access p.outBase outNoWrap val).atPhysical (memory p).layout byte v ↔
      ∃ i : Fin 4, byte = ⟨2, i.val⟩ ∧ v = integerBytes 4 val i := by
  rw [access_atPhysical_iff]
  constructor
  · rintro ⟨i, hl, hv⟩; rw [globalOut_byte_resolves p outNoWrap disjoint val i] at hl
    exact ⟨i, (Option.some.inj hl).symm, hv.symm⟩
  · rintro ⟨i, rfl, rfl⟩; exact ⟨i, globalOut_byte_resolves p outNoWrap disjoint val i, rfl⟩

theorem shared_atPhysical_iff (p : Params) (off : Nat) (hoff : off + 4 ≤ 68)
    (val : Word32) (byte : PhysicalByte) (v : SymbolicByte) :
    (sharedU32Access off hoff val).atPhysical (memory p).layout byte v ↔
      ∃ i : Fin 4, byte = ⟨3, off + i.val⟩ ∧ v = integerBytes 4 val i := by
  rw [access_atPhysical_iff]
  constructor
  · rintro ⟨i, hl, hv⟩; rw [shared_byte_resolves p off hoff val i] at hl
    exact ⟨i, (Option.some.inj hl).symm, hv.symm⟩
  · rintro ⟨i, rfl, rfl⟩; exact ⟨i, shared_byte_resolves p off hoff val i, rfl⟩

/-! ### Access Validity & Parameter Read Helpers -/

theorem param64_access_valid (p : Params) (t : Tid) (slot : Fin 2) :
    MachineState.makeMemoryAccess (memory p) (thread t) .param (param64Offset slot)
      ⟨8, by decide, integerBytes 8 (param64Value p slot)⟩ 8 = .ok (param64Access p slot) := by
  apply MachineState.makeMemoryAccess_of_valid (hinput := rfl) (memory p) (thread t) .param
    (param64Offset slot) _ 8 ⟨.kernelParam 0 0, param64Offset slot⟩
  · fin_cases t <;> simp [memory, AddressModel.resolve, AddressModel.directTarget, AddressWidths.forSpace,
      truncate64, thread, geometry, coord, LaunchGeometry.threadId]
  · decide
  · rw [param64Offset_nat]; have := slot.isLt; omega
  · rw [param64Offset_nat]; omega
  · intro i
    have hi : i.val < 8 := i.isLt
    have him : i.val % 18446744073709551616 = i.val := Nat.mod_eq_of_lt (by omega)
    fin_cases t <;> simp [memory, AddressModel.resolve, AddressModel.directTarget, AddressWidths.forSpace,
      truncate64, thread, geometry, coord, LaunchGeometry.threadId,
      Footprint.byteAt, BitVec.add_def, param64Offset_nat, him]
  · intro i
    change ((memory p).layout ((param64Access p slot).footprint.byteAt i)).isSome = true
    rw [param64_byte_resolves p slot i]; rfl

theorem param32_access_valid (p : Params) (t : Tid) :
    MachineState.makeMemoryAccess (memory p) (thread t) .param (BitVec.ofNat 64 16)
      ⟨4, by decide, integerBytes 4 (BitVec.ofNat 32 p.kTiles)⟩ 4 = .ok (param32Access p) := by
  apply MachineState.makeMemoryAccess_of_valid (hinput := rfl) (memory p) (thread t) .param
    (BitVec.ofNat 64 16) _ 4 ⟨.kernelParam 0 0, BitVec.ofNat 64 16⟩
  · fin_cases t <;> simp [memory, AddressModel.resolve, AddressModel.directTarget, AddressWidths.forSpace,
      truncate64, thread, geometry, coord, LaunchGeometry.threadId]
  · decide
  · decide
  · decide
  · intro i
    fin_cases t <;> fin_cases i <;>
      simp [memory, AddressModel.resolve, AddressModel.directTarget, AddressWidths.forSpace,
        truncate64, thread, geometry, coord, LaunchGeometry.threadId, Footprint.byteAt]
  · intro i
    change ((memory p).layout ((param32Access p).footprint.byteAt i)).isSome = true
    rw [param32_byte_resolves p i]; rfl

theorem param64_readLoadValue (p : Params) (t : Tid) (O : Oracle) (q : Nat) (slot : Fin 2) :
    MachineState.readLoadValue (memory p) (thread t) O q .param (param64Offset slot) (.unsigned .w64) =
      .ok (.bits 64 (param64Value p slot)) := by
  have resolved : (memory p).addressing.resolve (thread t) .param (param64Offset slot) =
      some ⟨.kernelParam 0 0, param64Offset slot⟩ := by
    fin_cases t <;> simp [memory, AddressModel.resolve, AddressModel.directTarget, AddressWidths.forSpace,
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

theorem param32_readLoadValue (p : Params) (t : Tid) (O : Oracle) (q : Nat) :
    MachineState.readLoadValue (memory p) (thread t) O q .param (BitVec.ofNat 64 16) (.unsigned .w32) =
      .ok (.bits 32 (BitVec.ofNat 32 p.kTiles)) := by
  have resolved : (memory p).addressing.resolve (thread t) .param (BitVec.ofNat 64 16) =
      some ⟨.kernelParam 0 0, BitVec.ofNat 64 16⟩ := by
    fin_cases t <;> simp [memory, AddressModel.resolve, AddressModel.directTarget, AddressWidths.forSpace,
      truncate64, thread, geometry, coord, LaunchGeometry.threadId]
  have himg : ∀ i : Fin 4, (memory p).entryParameters
      ⟨.kernelParam 0 0, BitVec.ofNat 64 16 + BitVec.ofNat 64 i.val⟩ =
      some (integerBytes 4 (BitVec.ofNat 32 p.kTiles) i) := by
    intro i
    fin_cases i <;>
      simp [memory, EntryParameters.imageOfBytes, parameterByte, geometry, integerBytes, bitBytes]
  have hbytes : EntryParameters.readBytes (memory p).entryParameters
      ⟨.kernelParam 0 0, BitVec.ofNat 64 16⟩ 4 (by decide) =
      some ⟨4, by decide, integerBytes 4 (BitVec.ofNat 32 p.kTiles)⟩ :=
    EntryParameters.readBytes_of_image (memory p).entryParameters
      ⟨.kernelParam 0 0, BitVec.ofNat 64 16⟩
      ⟨4, by decide, integerBytes 4 (BitVec.ofNat 32 p.kTiles)⟩
      (by change (BitVec.ofNat 64 16).toNat + 4 ≤ 2^64; decide) himg
  have hdec : EntryParameters.decodePayload (.unsigned .w32)
      ⟨4, by decide, integerBytes 4 (BitVec.ofNat 32 p.kTiles)⟩ =
      some (.bits 32 (BitVec.ofNat 32 p.kTiles)) :=
    EntryParameters.decodePayload_unsigned .w32 (BitVec.ofNat 32 p.kTiles)
  have hrv : EntryParameters.readValue (memory p).entryParameters
      ⟨.kernelParam 0 0, BitVec.ofNat 64 16⟩ (.unsigned .w32) =
      some (.bits 32 (BitVec.ofNat 32 p.kTiles), ⟨4, by decide, integerBytes 4 (BitVec.ofNat 32 p.kTiles)⟩) := by
    unfold EntryParameters.readValue
    change (EntryParameters.readBytes (memory p).entryParameters ⟨.kernelParam 0 0, BitVec.ofNat 64 16⟩ 4 (by decide) >>= fun payload =>
      EntryParameters.decodePayload (.unsigned .w32) payload >>= fun value => some (value, payload)) = _
    rw [hbytes]; dsimp only [bind, Option.bind]; rw [hdec]
  simp only [MachineState.readLoadValue, ↓reduceIte, resolved, bind, Except.bind]
  change (match EntryParameters.readValue (memory p).entryParameters
      ⟨.kernelParam 0 0, BitVec.ofNat 64 16⟩ (.unsigned .w32) with
    | some (value, _) => Except.ok value
    | none => Except.error (MachineFault.memory "missing or malformed kernel launch parameter")) = _
  rw [hrv]

theorem global_param_alias_none (p : Params) (t : Tid) (raw : Word64) :
    (memory p).addressing.parameterAliasOfGlobal (thread t) raw = .ok none := by
  simp [AddressModel.parameterAliasOfGlobal, AddressModel.parameterAliasWindows, memory,
    pure, Except.pure]

theorem global_not_param (p : Params) (t : Tid) (raw : Word64) :
    (memory p).addressing.entryParameterAddress (thread t) .global raw = .ok none := by
  simp [AddressModel.entryParameterAddress, global_param_alias_none]

theorem shared_not_param (p : Params) (t : Tid) (raw : Word64) :
    (memory p).addressing.entryParameterAddress (thread t) .sharedCTA raw = .ok none := by
  simp [AddressModel.entryParameterAddress, pure, Except.pure]

theorem globalA_access_valid (p : Params) (t : Tid) (aNoWrap : p.aBase + 64 ≤ 2^64)
    (aAligned : p.aBase % 4 = 0) (idx : Nat) (hidx : idx < 16) (v : Word32) :
    MachineState.makeMemoryAccess (memory p) (thread t) .global (BitVec.ofNat 64 (p.aBase + 4 * idx))
      ⟨4, by decide, integerBytes 4 v⟩ 4 = .ok (globalU32Access (p.aBase + 4 * idx) (by omega) v) := by
  have htoNat : (BitVec.ofNat 64 (p.aBase + 4 * idx)).toNat = p.aBase + 4 * idx := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  apply MachineState.makeMemoryAccess_of_valid (hinput := rfl) (memory p) (thread t) .global
    (BitVec.ofNat 64 (p.aBase + 4 * idx)) _ 4 ⟨.global 0, BitVec.ofNat 64 (p.aBase + 4 * idx)⟩
  · simp [memory, AddressModel.resolve, AddressModel.directTarget, AddressWidths.forSpace,
      truncate64, thread_device]
  · decide
  · rw [htoNat]; omega
  · rw [htoNat]; omega
  · intro i
    have hi := i.isLt
    have hadd : BitVec.ofNat 64 (p.aBase + 4 * idx) + BitVec.ofNat 64 i.val =
        BitVec.ofNat 64 ((BitVec.ofNat 64 (p.aBase + 4 * idx)).toNat + i.val) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, htoNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
      omega
    simp [memory, AddressModel.resolve, AddressModel.directTarget, AddressWidths.forSpace,
      truncate64, thread_device, Footprint.byteAt, hadd]
  · intro i
    change ((memory p).layout ((globalU32Access (p.aBase + 4 * idx) (by omega) v).footprint.byteAt i)).isSome = true
    rw [globalA_byte_resolves p aNoWrap idx hidx v i]; rfl

theorem globalOut_access_valid (p : Params) (t : Tid) (outNoWrap : p.outBase + 4 ≤ 2^64)
    (outAligned : p.outBase % 4 = 0) (disjoint : p.aBase + 64 ≤ p.outBase ∨ p.outBase + 4 ≤ p.aBase)
    (v : Word32) :
    MachineState.makeMemoryAccess (memory p) (thread t) .global (BitVec.ofNat 64 p.outBase)
      ⟨4, by decide, integerBytes 4 v⟩ 4 = .ok (globalU32Access p.outBase outNoWrap v) := by
  have htoNat : (BitVec.ofNat 64 p.outBase).toNat = p.outBase := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  apply MachineState.makeMemoryAccess_of_valid (hinput := rfl) (memory p) (thread t) .global
    (BitVec.ofNat 64 p.outBase) _ 4 ⟨.global 0, BitVec.ofNat 64 p.outBase⟩
  · simp [memory, AddressModel.resolve, AddressModel.directTarget, AddressWidths.forSpace,
      truncate64, thread_device]
  · decide
  · rw [htoNat]; omega
  · rw [htoNat]; omega
  · intro i
    have hi := i.isLt
    have hadd : BitVec.ofNat 64 p.outBase + BitVec.ofNat 64 i.val =
        BitVec.ofNat 64 ((BitVec.ofNat 64 p.outBase).toNat + i.val) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, htoNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
      omega
    simp [memory, AddressModel.resolve, AddressModel.directTarget, AddressWidths.forSpace,
      truncate64, thread_device, Footprint.byteAt, hadd]
  · intro i
    change ((memory p).layout ((globalU32Access p.outBase outNoWrap v).footprint.byteAt i)).isSome = true
    rw [globalOut_byte_resolves p outNoWrap disjoint v i]; rfl

theorem shared_access_valid (p : Params) (t : Tid) (off : Nat) (hoff : off + 4 ≤ 68)
    (halign : off % 4 = 0) (v : Word32) :
    MachineState.makeMemoryAccess (memory p) (thread t) .sharedCTA (BitVec.ofNat 64 off)
      ⟨4, by decide, integerBytes 4 v⟩ 4 = .ok (sharedU32Access off hoff v) := by
  have htoNat : (BitVec.ofNat 64 off).toNat = off := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  apply MachineState.makeMemoryAccess_of_valid (hinput := rfl) (memory p) (thread t) .sharedCTA
    (BitVec.ofNat 64 off) _ 4 ⟨.shared cta0, BitVec.ofNat 64 off⟩
  · simp [memory, AddressModel.resolve, AddressModel.directTarget, AddressWidths.forSpace,
      truncate32_ofNat off (by omega), thread_cta]
  · decide
  · rw [htoNat]; omega
  · rw [htoNat]; omega
  · intro i
    have hi : i.val < 4 := i.isLt
    have hadd : BitVec.ofNat 64 off + BitVec.ofNat 64 i.val = BitVec.ofNat 64 (off + i.val) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, htoNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
      omega
    have hadd2 : BitVec.ofNat 64 ((BitVec.ofNat 64 off).toNat + i.val) = BitVec.ofNat 64 (off + i.val) := by
      rw [htoNat]
    simp [memory, AddressModel.resolve, AddressModel.directTarget, AddressWidths.forSpace,
      Footprint.byteAt, hadd, truncate32_ofNat (off + i.val) (by omega), thread_cta,
      Nat.mod_eq_of_lt (show off < 18446744073709551616 by omega)]
  · intro i
    change ((memory p).layout ((sharedU32Access off hoff v).footprint.byteAt i)).isSome = true
    rw [shared_byte_resolves p off hoff v i]; rfl

theorem check_param_write_globalOut (p : Params) (t : Tid) (outNoWrap : p.outBase + 4 ≤ 2^64) (v : Word32) :
    MachineState.checkEntryParameterWrite (memory p) (thread t)
      (globalU32Access p.outBase outNoWrap v).footprint = .ok () := by
  simp only [MachineState.checkEntryParameterWrite, globalU32Access, global_param_alias_none,
    Except.mapError, bind, Except.bind, pure, Except.pure]
  rfl

theorem check_param_write_shared (p : Params) (t : Tid) (off : Nat) (hoff : off + 4 ≤ 68) (v : Word32) :
    MachineState.checkEntryParameterWrite (memory p) (thread t)
      (sharedU32Access off hoff v).footprint = .ok () := by
  simp only [MachineState.checkEntryParameterWrite, sharedU32Access,
    Except.mapError, bind, Except.bind, pure, Except.pure]

/-! ### Instruction Step Rules -/

theorem step_param64 (P : List Instruction) (p : Params) (profile : MachineProfile)
    (t : Tid) (O : Oracle) (s : MachineState) (slot : Fin 2) (dst : Register)
    (hs : s.status = .running)
    (hf : P[s.pc]? = some ⟨none, .load ⟨.unsigned .w64, .param, weakAttrs, dst,
      ⟨.immediate (.bits 64 (param64Offset slot)), 0⟩⟩⟩) :
    MachineState.tick P geometry (coord t) profile (memory p) O s =
      ((s.emitMemory geometry (coord t)
        ⟨.gpuThread (thread t), .load, weakAttrs, some (param64Access p slot), none⟩).advance).write
        dst (.bits 64 (param64Value p slot)) := by
  have he : encodeMemoryValue (.unsigned .w64) (.bits 64 (param64Value p slot)) =
      some ⟨8, by decide, integerBytes 8 (param64Value p slot)⟩ := rfl
  have ha := param64_access_valid p t slot
  have hsrc := param64_readLoadValue p t O s.query slot
  dsimp [thread] at ha hsrc
  simp only [MachineState.tick, hs, hf, MachineState.step, MachineState.evalOpcode]
  have hev : s.evalLoad geometry (coord t) (memory p) O
      ⟨.unsigned .w64, .param, weakAttrs, dst, ⟨.immediate (.bits 64 (param64Offset slot)), 0⟩⟩ =
      .ok (((s.emitMemory geometry (coord t)
        ⟨.gpuThread (thread t), .load, weakAttrs, some (param64Access p slot), none⟩).advance).write
        dst (.bits 64 (param64Value p slot))) := by
    simp [MachineState.evalLoad, MachineState.memoryPointer, MachineState.pointerBits,
      MachineState.operand, hsrc, he, ordinaryMemorySemanticsIn, weakAttrs,
      MemoryOperation.wellFormed, MemoryAttributes.wellFormed, ha,
      MachineState.loadNextQuery, MachineState.emitMemory, MachineState.write,
      pure, bind, Except.bind, Except.pure, thread, MachineState.advance]
    exact MachineState.writeMemoryValue_of_noninteger16 _ _ _ _ rfl
  rw [hev]

theorem step_param32 (P : List Instruction) (p : Params) (profile : MachineProfile)
    (t : Tid) (O : Oracle) (s : MachineState) (dst : Register)
    (hs : s.status = .running)
    (hf : P[s.pc]? = some ⟨none, .load ⟨.unsigned .w32, .param, weakAttrs, dst,
      ⟨.immediate (.bits 64 16), 0⟩⟩⟩) :
    MachineState.tick P geometry (coord t) profile (memory p) O s =
      ((s.emitMemory geometry (coord t)
        ⟨.gpuThread (thread t), .load, weakAttrs, some (param32Access p), none⟩).advance).write
        dst (.bits 32 (BitVec.ofNat 32 p.kTiles)) := by
  have he : encodeMemoryValue (.unsigned .w32) (.bits 32 (BitVec.ofNat 32 p.kTiles)) =
      some ⟨4, by decide, integerBytes 4 (BitVec.ofNat 32 p.kTiles)⟩ := rfl
  have ha := param32_access_valid p t
  have hsrc := param32_readLoadValue p t O s.query
  dsimp [thread] at ha hsrc
  simp only [MachineState.tick, hs, hf, MachineState.step, MachineState.evalOpcode]
  have hev : s.evalLoad geometry (coord t) (memory p) O
      ⟨.unsigned .w32, .param, weakAttrs, dst, ⟨.immediate (.bits 64 16), 0⟩⟩ =
      .ok (((s.emitMemory geometry (coord t)
        ⟨.gpuThread (thread t), .load, weakAttrs, some (param32Access p), none⟩).advance).write
        dst (.bits 32 (BitVec.ofNat 32 p.kTiles))) := by
    simp [MachineState.evalLoad, MachineState.memoryPointer, MachineState.pointerBits,
      MachineState.operand, hsrc, he, ordinaryMemorySemanticsIn, weakAttrs,
      MemoryOperation.wellFormed, MemoryAttributes.wellFormed, ha,
      MachineState.loadNextQuery, MachineState.emitMemory, MachineState.write,
      pure, bind, Except.bind, Except.pure, thread, MachineState.advance]
    exact MachineState.writeMemoryValue_of_noninteger16 _ _ _ _ rfl
  rw [hev]

theorem step_cvta_global (P : List Instruction) (p : Params) (profile : MachineProfile)
    (t : Tid) (O : Oracle) (s : MachineState) (dst src : Register) (raw : Word64)
    (hs : s.status = .running)
    (hf : P[s.pc]? = some ⟨none, .addressConversion ⟨.fromGeneric, .global, .b64, dst, .register src⟩⟩)
    (hr : s.registers src = some (.bits 64 raw)) :
    MachineState.tick P geometry (coord t) profile (memory p) O s =
      s.advance.write dst (.bits 64 raw) := by
  have hconv : (memory p).addressing.convertAddress (geometry.threadId (coord t))
      .fromGeneric .global raw = .ok raw := by
    have hdev : (geometry.threadId (coord t)).cta.cluster.device = 0 := thread_device t
    simp only [AddressModel.convertAddress, AddressModel.cvtaFromGeneric,
      AddressModel.cvtaOrdinaryTargetSpace, AddressModel.resolve, AddressModel.matchingWindows,
      memory, AddressModel.directTarget, AddressWidths.forSpace, truncate64, hdev]
    simp [pure, Except.pure]
  simp only [MachineState.tick, hs, hf, MachineState.step, MachineState.evalOpcode,
    MachineState.evalAddressConversion, MachineState.operand, hr, MachineState.bits, AddressWidth.bits]
  simp [hconv, raw.isLt, bind, Except.bind, pure, Except.pure, Except.mapError]

theorem step_mov_tidX (P : List Instruction) (p : Params) (profile : MachineProfile)
    (t : Tid) (O : Oracle) (s : MachineState) (dst : Register)
    (hs : s.status = .running)
    (hf : P[s.pc]? = some ⟨none, .scalar (.move (.unsigned .w32) dst (.special .tidX))⟩) :
    MachineState.tick P geometry (coord t) profile (memory p) O s =
      s.advance.write dst (.bits 32 (BitVec.ofNat 32 t.val)) := by
  simp [MachineState.tick, hs, hf, MachineState.step, MachineState.evalOpcode,
    MachineState.evalScalar, MachineState.readMoveOperand, MachineState.operand,
    MachineState.requireMoveType, MachineState.moveTypeAccepts, ScalarType.acceptsRegister,
    ScalarType.accepts, IntegerWidth.bits,
    MachineState.writeInputValue, MachineState.writeMemoryValue, MachineState.write,
    coord, specialRegisterValue, bind, Except.bind, pure, Except.pure]
  rfl

theorem step_mov_imm32 (P : List Instruction) (p : Params) (profile : MachineProfile)
    (t : Tid) (O : Oracle) (s : MachineState) (dst : Register) (imm : Word32)
    (hs : s.status = .running)
    (hf : P[s.pc]? = some ⟨none, .scalar (.move (.unsigned .w32) dst (.immediate (.bits 32 imm)))⟩) :
    MachineState.tick P geometry (coord t) profile (memory p) O s =
      s.advance.write dst (.bits 32 imm) := by
  simp [MachineState.tick, hs, hf, MachineState.step, MachineState.evalOpcode,
    MachineState.evalScalar, MachineState.readMoveOperand, MachineState.operand,
    MachineState.requireMoveType, MachineState.moveTypeAccepts, ScalarType.acceptsRegister,
    ScalarType.accepts, IntegerWidth.bits,
    MachineState.writeInputValue, MachineState.writeMemoryValue, MachineState.write,
    bind, Except.bind, pure, Except.pure]
  rfl

theorem step_mul_wide_u32_imm (P : List Instruction) (p : Params) (profile : MachineProfile)
    (t : Tid) (O : Oracle) (s : MachineState) (dst a : Register) (va imm : Word32)
    (hs : s.status = .running)
    (hf : P[s.pc]? = some ⟨none, .scalar (.product .wide false .w32 dst (.register a) (.immediate (.bits 32 imm)))⟩)
    (ha : s.registers a = some (.bits 32 va)) :
    MachineState.tick P geometry (coord t) profile (memory p) O s =
      s.advance.write dst (.bits 64 (va.zeroExtend 64 * imm.zeroExtend 64)) := by
  simp [MachineState.tick, hs, hf, MachineState.step, MachineState.evalOpcode,
    MachineState.evalScalar, MachineState.operand, ha, machine_bits_self,
    IntegerWidth.bits, MachineState.productBits, MachineState.productWidth,
    integerWideProduct, MachineState.writeIntegerResult, MachineProfile.retainInteger16,
    bind, Except.bind, pure, Except.pure]
  rfl

theorem step_add_w32 (P : List Instruction) (p : Params) (profile : MachineProfile)
    (t : Tid) (O : Oracle) (s : MachineState) (dst : Register) (a b : Operand) (av bv : Word32)
    (hs : s.status = .running)
    (hf : P[s.pc]? = some ⟨none, .scalar (.integerBinary .add true .w32 dst a b)⟩)
    (ha : s.operand geometry (coord t) a = .ok (.bits 32 av))
    (hb : s.operand geometry (coord t) b = .ok (.bits 32 bv)) :
    MachineState.tick P geometry (coord t) profile (memory p) O s =
      s.advance.write dst (.bits 32 (av + bv)) := by
  simp [MachineState.tick, hs, hf, MachineState.step, MachineState.evalOpcode,
    MachineState.evalScalar, ha, hb, machine_bits_self,
    IntegerWidth.bits, integerBinary, MachineState.chooseInteger,
    MachineState.writeIntegerResult, bind, Except.bind, pure, Except.pure]
  rfl

theorem step_add_w64 (P : List Instruction) (p : Params) (profile : MachineProfile)
    (t : Tid) (O : Oracle) (s : MachineState) (dst a b : Register) (av bv : Word64)
    (hs : s.status = .running)
    (hf : P[s.pc]? = some ⟨none, .scalar (.integerBinary .add true .w64 dst (.register a) (.register b))⟩)
    (ha : s.registers a = some (.bits 64 av)) (hb : s.registers b = some (.bits 64 bv)) :
    MachineState.tick P geometry (coord t) profile (memory p) O s =
      s.advance.write dst (.bits 64 (av + bv)) := by
  simp [MachineState.tick, hs, hf, MachineState.step, MachineState.evalOpcode,
    MachineState.evalScalar, MachineState.operand, ha, hb, machine_bits_self,
    IntegerWidth.bits, integerBinary, MachineState.chooseInteger,
    MachineState.writeIntegerResult, bind, Except.bind, pure, Except.pure]
  rfl

theorem step_shl_w32_imm (P : List Instruction) (p : Params) (profile : MachineProfile)
    (t : Tid) (O : Oracle) (s : MachineState) (dst a : Register) (av amt : Word32) (hamt : amt.toNat ≤ 32)
    (hs : s.status = .running)
    (hf : P[s.pc]? = some ⟨none, .scalar (.shift true false .w32 dst (.register a) (.immediate (.bits 32 amt)))⟩)
    (ha : s.registers a = some (.bits 32 av)) :
    MachineState.tick P geometry (coord t) profile (memory p) O s =
      s.advance.write dst (.bits 32 (av <<< amt.toNat)) := by
  simp [MachineState.tick, hs, hf, MachineState.step, MachineState.evalOpcode,
    MachineState.evalScalar, MachineState.operand, ha, machine_bits_self,
    IntegerWidth.bits, integerShift, Nat.min_eq_left hamt,
    MachineState.writeIntegerResult, bind, Except.bind, pure, Except.pure]
  rfl

theorem step_cmp_w32 (P : List Instruction) (p : Params) (profile : MachineProfile)
    (t : Tid) (O : Oracle) (s : MachineState) (op : IntegerComparison) (signed : Bool)
    (dst : Register) (a b : Operand) (av bv : Word32)
    (hs : s.status = .running)
    (hf : P[s.pc]? = some ⟨none, .scalar (.compare op
      (if signed then .signed .w32 else .unsigned .w32) dst none a b none)⟩)
    (ha : s.operand geometry (coord t) a = .ok (.bits 32 av))
    (hb : s.operand geometry (coord t) b = .ok (.bits 32 bv)) :
    MachineState.tick P geometry (coord t) profile (memory p) O s =
      s.advance.write dst (.predicate (integerCompare op signed av bv)) := by
  cases signed <;>
    simp [MachineState.tick, hs, hf, MachineState.step, MachineState.evalOpcode,
      MachineState.evalScalar, ha, hb, machine_bits_self,
      MachineState.integer16Type, IntegerWidth.bits, combinePredicates,
      bind, Except.bind, pure, Except.pure]

theorem step_branch_guard (P : List Instruction) (p : Params) (profile : MachineProfile)
    (t : Tid) (O : Oracle) (s : MachineState) (pred : Register) (target : Nat) (pv : Bool)
    (hs : s.status = .running)
    (hf : P[s.pc]? = some ⟨some ⟨pred, false⟩, .scalar (.branch target)⟩)
    (hp : s.registers pred = some (.predicate pv)) :
    MachineState.tick P geometry (coord t) profile (memory p) O s =
      if pv then { s.advance with pc := target } else s.advance := by
  cases pv <;>
    simp [MachineState.tick, hs, hf, MachineState.step, MachineState.evalOpcode,
      MachineState.predicate, hp, MachineState.evalScalar, bind, Except.bind, pure, Except.pure]

theorem step_exit (P : List Instruction) (p : Params) (profile : MachineProfile)
    (t : Tid) (O : Oracle) (s : MachineState)
    (hs : s.status = .running)
    (hf : P[s.pc]? = some ⟨none, .scalar .exit⟩) :
    MachineState.tick P geometry (coord t) profile (memory p) O s =
      { s.advance with
        status := .exited
        events := s.events ++ [exitEvent t s.instruction] } := by
  simp [MachineState.tick, hs, hf, MachineState.step, MachineState.evalOpcode,
    MachineState.evalScalar, exitEvent, thread, pure, Except.pure]

theorem step_globalA_load_forward (P : List Instruction) (p : Params) (profile : MachineProfile)
    (t : Tid) (O : Oracle) (s : MachineState) (dst ptr : Register)
    (aNoWrap : p.aBase + 64 ≤ 2^64) (aAligned : p.aBase % 4 = 0)
    (idx : Nat) (hidx : idx < 16) (v : Word32)
    (hs : s.status = .running)
    (hf : P[s.pc]? = some ⟨none, .load ⟨.unsigned .w32, .global, weakAttrs, dst, ⟨.register ptr, 0⟩⟩⟩)
    (hptr : s.registers ptr = some (.bits 64 (BitVec.ofNat 64 (p.aBase + 4 * idx))))
    (hO : O s.query = .scalar (.bits 32 v)) :
    MachineState.tick P geometry (coord t) profile (memory p) O s =
      (({ (s.emitMemory geometry (coord t)
        ⟨.gpuThread (thread t), .load, weakAttrs,
          some (globalU32Access (p.aBase + 4 * idx) (by omega) v), none⟩).advance
        with query := s.query + 1 }).write dst (.bits 32 v)) := by
  have hp : s.memoryPointer geometry (coord t) ⟨.register ptr, 0⟩ =
      .ok (BitVec.ofNat 64 (p.aBase + 4 * idx)) := by
    simp [MachineState.memoryPointer, MachineState.pointerBits, MachineState.operand, hptr,
      bind, Except.bind, pure, Except.pure]
  have he : encodeMemoryValue (.unsigned .w32) (.bits 32 v) = some ⟨4, by decide, integerBytes 4 v⟩ := rfl
  have ha := globalA_access_valid p t aNoWrap aAligned idx hidx v
  have hnp := global_not_param p t (BitVec.ofNat 64 (p.aBase + 4 * idx))
  dsimp [thread] at ha hnp
  simp only [MachineState.tick, hs, hf, MachineState.step, MachineState.evalOpcode]
  have hev : s.evalLoad geometry (coord t) (memory p) O
      ⟨.unsigned .w32, .global, weakAttrs, dst, ⟨.register ptr, 0⟩⟩ =
      .ok (({ (s.emitMemory geometry (coord t)
        ⟨.gpuThread (thread t), .load, weakAttrs,
          some (globalU32Access (p.aBase + 4 * idx) (by omega) v), none⟩).advance
        with query := s.query + 1 }).write dst (.bits 32 v)) := by
    simp only [MachineState.evalLoad, MachineState.loadNextQuery, hp]
    simp [MachineState.readLoadValue, hnp,
      MachineState.inputNextQuery, MachineState.readOracle, MachineState.requireLoadType,
      MachineState.requireType, ScalarType.accepts, IntegerWidth.bits, he, ha, hO,
      ordinaryMemorySemanticsIn, weakAttrs, MemoryOperation.wellFormed, MemoryAttributes.wellFormed,
      pure, bind, Except.bind, Except.pure, Except.mapError, thread,
      MachineState.writeMemoryValue_of_noninteger16 _ (.unsigned .w32) _ _ rfl]
  rw [hev]

theorem step_globalA_load_backward (P : List Instruction) (p : Params) (profile : MachineProfile)
    (t : Tid) (O : Oracle) (s : MachineState) (dst ptr : Register)
    (aNoWrap : p.aBase + 64 ≤ 2^64) (aAligned : p.aBase % 4 = 0)
    (idx : Nat) (hidx : idx < 16)
    (hs : s.status = .running)
    (hf : P[s.pc]? = some ⟨none, .load ⟨.unsigned .w32, .global, weakAttrs, dst, ⟨.register ptr, 0⟩⟩⟩)
    (hptr : s.registers ptr = some (.bits 64 (BitVec.ofNat 64 (p.aBase + 4 * idx))))
    (hnf : (MachineState.tick P geometry (coord t) profile (memory p) O s).status = .running) :
    ∃ v : Word32,
      O s.query = .scalar (.bits 32 v) ∧
      MachineState.tick P geometry (coord t) profile (memory p) O s =
        (({ (s.emitMemory geometry (coord t)
          ⟨.gpuThread (thread t), .load, weakAttrs,
            some (globalU32Access (p.aBase + 4 * idx) (by omega) v), none⟩).advance
          with query := s.query + 1 }).write dst (.bits 32 v)) := by
  have hok : ∃ next, s.evalLoad geometry (coord t) (memory p) O
      ⟨.unsigned .w32, .global, weakAttrs, dst, ⟨.register ptr, 0⟩⟩ = .ok next := by
    simp only [MachineState.tick, hs, hf, MachineState.step, MachineState.evalOpcode] at hnf
    cases he : s.evalLoad geometry (coord t) (memory p) O
        ⟨.unsigned .w32, .global, weakAttrs, dst, ⟨.register ptr, 0⟩⟩ with
    | ok next => exact ⟨next, rfl⟩
    | error err =>
      change (match s.evalLoad geometry (coord t) (memory p) O
        ⟨.unsigned .w32, .global, weakAttrs, dst, ⟨.register ptr, 0⟩⟩ with
        | .ok state => state | .error reason => { s with status := .fault reason }).status = .running at hnf
      rw [he] at hnf; simp at hnf
  obtain ⟨next, he⟩ := hok
  obtain ⟨raw, value, _, _, hpt, hread, htype, _, _, _, _, _, _, _⟩ :=
    MachineState.evalLoad_data_provenance s next geometry (coord t) (memory p) O _ he
  have hp : s.memoryPointer geometry (coord t) ⟨.register ptr, 0⟩ =
      .ok (BitVec.ofNat 64 (p.aBase + 4 * idx)) := by
    simp [MachineState.memoryPointer, MachineState.pointerBits, MachineState.operand, hptr,
      bind, Except.bind, pure, Except.pure]
  have hrawEq : raw = BitVec.ofNat 64 (p.aBase + 4 * idx) := by injection (hpt.symm.trans hp)
  subst hrawEq
  have ord := global_not_param p t (BitVec.ofNat 64 (p.aBase + 4 * idx))
  dsimp [thread] at ord
  have hO := MachineState.readLoadValue_oracle_of_nonparam
    (memory p) (geometry.threadId (coord t)) O s.query .global
    (BitVec.ofNat 64 (p.aBase + 4 * idx)) (.unsigned .w32) value (by decide) ord hread
  cases value with
  | bits w v =>
    have hw : w = 32 := by simpa [ScalarType.acceptsMemoryRead, ScalarType.accepts, IntegerWidth.bits] using htype
    subst hw
    exact ⟨v, hO, step_globalA_load_forward P p profile t O s dst ptr aNoWrap aAligned idx hidx v hs hf hptr hO⟩
  | predicate _ | real _ _ | packedReal _ _ _ =>
    simp [ScalarType.acceptsMemoryRead, ScalarType.accepts] at htype

theorem step_globalOut_store (P : List Instruction) (p : Params) (profile : MachineProfile)
    (t : Tid) (O : Oracle) (s : MachineState) (valReg ptr : Register)
    (outNoWrap : p.outBase + 4 ≤ 2^64) (outAligned : p.outBase % 4 = 0)
    (disjoint : p.aBase + 64 ≤ p.outBase ∨ p.outBase + 4 ≤ p.aBase) (v : Word32)
    (hs : s.status = .running)
    (hf : P[s.pc]? = some ⟨none, .store ⟨.unsigned .w32, .global, weakAttrs, .register valReg, ⟨.register ptr, 0⟩⟩⟩)
    (hval : s.registers valReg = some (.bits 32 v))
    (hptr : s.registers ptr = some (.bits 64 (BitVec.ofNat 64 p.outBase))) :
    MachineState.tick P geometry (coord t) profile (memory p) O s =
      (s.emitMemory geometry (coord t)
        ⟨.gpuThread (thread t), .store, weakAttrs, none,
          some (globalU32Access p.outBase outNoWrap v)⟩).advance := by
  have hp : s.memoryPointer geometry (coord t) ⟨.register ptr, 0⟩ = .ok (BitVec.ofNat 64 p.outBase) := by
    simp [MachineState.memoryPointer, MachineState.pointerBits, MachineState.operand, hptr,
      bind, Except.bind, pure, Except.pure]
  have typed : MachineState.requireTransferType (.unsigned .w32) (.bits 32 v) = .ok (.bits 32 v) := rfl
  have he : encodeMemoryValue (.unsigned .w32) (.bits 32 v) = some ⟨4, by decide, integerBytes 4 v⟩ := rfl
  have ha := globalOut_access_valid p t outNoWrap outAligned disjoint v
  have hcw := check_param_write_globalOut p t outNoWrap v
  have hwr : ordinaryStoreWritable (globalU32Access p.outBase outNoWrap v).footprint.space = true := rfl
  dsimp [thread] at ha hcw
  simp only [MachineState.tick, hs, hf, MachineState.step, MachineState.evalOpcode]
  have hev : s.evalStore geometry (coord t) (memory p)
      ⟨.unsigned .w32, .global, weakAttrs, .register valReg, ⟨.register ptr, 0⟩⟩ =
      .ok ((s.emitMemory geometry (coord t)
        ⟨.gpuThread (thread t), .store, weakAttrs, none,
          some (globalU32Access p.outBase outNoWrap v)⟩).advance) := by
    simp only [MachineState.evalStore]
    rw [hp]
    simp [MachineState.operand, hval, typed, he, ha, hwr, hcw,
      ordinaryMemorySemanticsIn, weakAttrs, MemoryOperation.wellFormed, MemoryAttributes.wellFormed,
      pure, bind, Except.bind, Except.pure, thread]
  rw [hev]

theorem step_shared_load_reg_forward (P : List Instruction) (p : Params) (profile : MachineProfile)
    (t : Tid) (O : Oracle) (s : MachineState) (attrs : MemoryAttributes)
    (hattrs : attrs = weakAttrs ∨ attrs = acqAttrs)
    (dst ptr : Register) (off : Nat) (hoff : off + 4 ≤ 68) (halign : off % 4 = 0) (v : Word32)
    (hs : s.status = .running)
    (hf : P[s.pc]? = some ⟨none, .load ⟨.unsigned .w32, .sharedCTA, attrs, dst, ⟨.register ptr, 0⟩⟩⟩)
    (hptr : s.registers ptr = some (.bits 32 (BitVec.ofNat 32 off)))
    (hO : O s.query = .scalar (.bits 32 v)) :
    MachineState.tick P geometry (coord t) profile (memory p) O s =
      (({ (s.emitMemory geometry (coord t)
        ⟨.gpuThread (thread t), .load, attrs,
          some (sharedU32Access off hoff v), none⟩).advance
        with query := s.query + 1 }).write dst (.bits 32 v)) := by
  have hzx : (BitVec.ofNat 32 off).setWidth 64 = BitVec.ofNat 64 off := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    omega
  have hp : s.memoryPointer geometry (coord t) ⟨.register ptr, 0⟩ = .ok (BitVec.ofNat 64 off) := by
    simp [MachineState.memoryPointer, MachineState.pointerBits, MachineState.operand, hptr, hzx,
      bind, Except.bind, pure, Except.pure]
  have he : encodeMemoryValue (.unsigned .w32) (.bits 32 v) = some ⟨4, by decide, integerBytes 4 v⟩ := rfl
  have ha := shared_access_valid p t off hoff halign v
  have hnp := shared_not_param p t (BitVec.ofNat 64 off)
  dsimp [thread] at ha hnp
  have hsem : ordinaryMemorySemanticsIn attrs.semantics (.shared cta0) = true := by
    rcases hattrs with rfl | rfl <;> simp [ordinaryMemorySemanticsIn, weakAttrs, acqAttrs]
  have hwf : attrs.wellFormed := by rcases hattrs with rfl | rfl <;> simp [MemoryAttributes.wellFormed, weakAttrs, acqAttrs]
  have hproxy : attrs.proxy = .generic := by rcases hattrs with rfl | rfl <;> rfl
  have hne_rel : attrs.semantics ≠ .release := by rcases hattrs with rfl | rfl <;> decide
  simp only [MachineState.tick, hs, hf, MachineState.step, MachineState.evalOpcode]
  have hev : s.evalLoad geometry (coord t) (memory p) O
      ⟨.unsigned .w32, .sharedCTA, attrs, dst, ⟨.register ptr, 0⟩⟩ =
      .ok (({ (s.emitMemory geometry (coord t)
        ⟨.gpuThread (thread t), .load, attrs,
          some (sharedU32Access off hoff v), none⟩).advance
        with query := s.query + 1 }).write dst (.bits 32 v)) := by
    simp only [MachineState.evalLoad, MachineState.loadNextQuery, hp]
    rcases hattrs with rfl | rfl <;>
    · simp [MachineState.readLoadValue, hnp,
        MachineState.inputNextQuery, MachineState.readOracle, MachineState.requireLoadType,
        MachineState.requireType, ScalarType.accepts, IntegerWidth.bits, he, ha, hO,
        ordinaryMemorySemanticsIn, weakAttrs, acqAttrs,
        MemoryOperation.wellFormed, MemoryAttributes.wellFormed,
        pure, bind, Except.bind, Except.pure, Except.mapError, thread,
        MachineState.writeMemoryValue_of_noninteger16 _ (.unsigned .w32) _ _ rfl]
      try rfl
  rw [hev]

theorem step_shared_load_reg_backward (P : List Instruction) (p : Params) (profile : MachineProfile)
    (t : Tid) (O : Oracle) (s : MachineState) (attrs : MemoryAttributes)
    (hattrs : attrs = weakAttrs ∨ attrs = acqAttrs)
    (dst ptr : Register) (off : Nat) (hoff : off + 4 ≤ 68) (halign : off % 4 = 0)
    (hs : s.status = .running)
    (hf : P[s.pc]? = some ⟨none, .load ⟨.unsigned .w32, .sharedCTA, attrs, dst, ⟨.register ptr, 0⟩⟩⟩)
    (hptr : s.registers ptr = some (.bits 32 (BitVec.ofNat 32 off)))
    (hnf : (MachineState.tick P geometry (coord t) profile (memory p) O s).status = .running) :
    ∃ v : Word32,
      O s.query = .scalar (.bits 32 v) ∧
      MachineState.tick P geometry (coord t) profile (memory p) O s =
        (({ (s.emitMemory geometry (coord t)
          ⟨.gpuThread (thread t), .load, attrs,
            some (sharedU32Access off hoff v), none⟩).advance
          with query := s.query + 1 }).write dst (.bits 32 v)) := by
  have hzx : (BitVec.ofNat 32 off).setWidth 64 = BitVec.ofNat 64 off := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    omega
  have hok : ∃ next, s.evalLoad geometry (coord t) (memory p) O
      ⟨.unsigned .w32, .sharedCTA, attrs, dst, ⟨.register ptr, 0⟩⟩ = .ok next := by
    simp only [MachineState.tick, hs, hf, MachineState.step, MachineState.evalOpcode] at hnf
    cases he : s.evalLoad geometry (coord t) (memory p) O
        ⟨.unsigned .w32, .sharedCTA, attrs, dst, ⟨.register ptr, 0⟩⟩ with
    | ok next => exact ⟨next, rfl⟩
    | error err =>
      change (match s.evalLoad geometry (coord t) (memory p) O
        ⟨.unsigned .w32, .sharedCTA, attrs, dst, ⟨.register ptr, 0⟩⟩ with
        | .ok state => state | .error reason => { s with status := .fault reason }).status = .running at hnf
      rw [he] at hnf; simp at hnf
  obtain ⟨next, he⟩ := hok
  obtain ⟨raw, value, _, _, hpt, hread, htype, _, _, _, _, _, _, _⟩ :=
    MachineState.evalLoad_data_provenance s next geometry (coord t) (memory p) O _ he
  have hp : s.memoryPointer geometry (coord t) ⟨.register ptr, 0⟩ = .ok (BitVec.ofNat 64 off) := by
    simp [MachineState.memoryPointer, MachineState.pointerBits, MachineState.operand, hptr, hzx,
      bind, Except.bind, pure, Except.pure]
  have hrawEq : raw = BitVec.ofNat 64 off := by injection (hpt.symm.trans hp)
  subst hrawEq
  have ord := shared_not_param p t (BitVec.ofNat 64 off)
  dsimp [thread] at ord
  have hO := MachineState.readLoadValue_oracle_of_nonparam
    (memory p) (geometry.threadId (coord t)) O s.query .sharedCTA
    (BitVec.ofNat 64 off) (.unsigned .w32) value (by decide) ord hread
  cases value with
  | bits w v =>
    have hw : w = 32 := by simpa [ScalarType.acceptsMemoryRead, ScalarType.accepts, IntegerWidth.bits] using htype
    subst hw
    exact ⟨v, hO, step_shared_load_reg_forward P p profile t O s attrs hattrs dst ptr off hoff halign v hs hf hptr hO⟩
  | predicate _ | real _ _ | packedReal _ _ _ =>
    simp [ScalarType.acceptsMemoryRead, ScalarType.accepts] at htype

theorem step_shared_load_imm_forward (P : List Instruction) (p : Params) (profile : MachineProfile)
    (t : Tid) (O : Oracle) (s : MachineState) (dst : Register)
    (off : Nat) (hoff : off + 4 ≤ 68) (halign : off % 4 = 0) (v : Word32)
    (hs : s.status = .running)
    (hf : P[s.pc]? = some ⟨none, .load ⟨.unsigned .w32, .sharedCTA, weakAttrs, dst,
      ⟨.immediate (.bits 32 0), BitVec.ofNat 32 off⟩⟩⟩)
    (hO : O s.query = .scalar (.bits 32 v)) :
    MachineState.tick P geometry (coord t) profile (memory p) O s =
      (({ (s.emitMemory geometry (coord t)
        ⟨.gpuThread (thread t), .load, weakAttrs,
          some (sharedU32Access off hoff v), none⟩).advance
        with query := s.query + 1 }).write dst (.bits 32 v)) := by
  have hadd : (0#32 : BitVec 32).setWidth 64 + BitVec.ofInt 64 (BitVec.ofNat 32 off).toInt =
      BitVec.ofNat 64 off := by
    have hti : (BitVec.ofNat 32 off).toInt = (off : Int) := by
      rw [BitVec.toInt_eq_toNat_cond]
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : off < 2^32),
        show 2 * off < 2^32 by omega, ↓reduceIte]
    rw [hti, BitVec.ofInt_natCast]
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_ofNat]
  have hp : s.memoryPointer geometry (coord t) ⟨.immediate (.bits 32 0), BitVec.ofNat 32 off⟩ =
      .ok (BitVec.ofNat 64 off) := by
    simp only [MachineState.memoryPointer, MachineState.pointerBits, MachineState.operand,
      bind, Except.bind, pure, Except.pure]
    change Except.ok ((0#32 : BitVec 32).setWidth 64 + BitVec.ofInt 64 (BitVec.ofNat 32 off).toInt) = _
    exact congrArg Except.ok hadd
  have he : encodeMemoryValue (.unsigned .w32) (.bits 32 v) = some ⟨4, by decide, integerBytes 4 v⟩ := rfl
  have ha := shared_access_valid p t off hoff halign v
  have hnp := shared_not_param p t (BitVec.ofNat 64 off)
  dsimp [thread] at ha hnp
  simp only [MachineState.tick, hs, hf, MachineState.step, MachineState.evalOpcode]
  have hev : s.evalLoad geometry (coord t) (memory p) O
      ⟨.unsigned .w32, .sharedCTA, weakAttrs, dst, ⟨.immediate (.bits 32 0), BitVec.ofNat 32 off⟩⟩ =
      .ok (({ (s.emitMemory geometry (coord t)
        ⟨.gpuThread (thread t), .load, weakAttrs,
          some (sharedU32Access off hoff v), none⟩).advance
        with query := s.query + 1 }).write dst (.bits 32 v)) := by
    simp only [MachineState.evalLoad, MachineState.loadNextQuery, hp]
    simp [MachineState.readLoadValue, hnp,
      MachineState.inputNextQuery, MachineState.readOracle, MachineState.requireLoadType,
      MachineState.requireType, ScalarType.accepts, IntegerWidth.bits, he, ha, hO,
      ordinaryMemorySemanticsIn, weakAttrs, MemoryOperation.wellFormed, MemoryAttributes.wellFormed,
      pure, bind, Except.bind, Except.pure, Except.mapError, thread,
      MachineState.writeMemoryValue_of_noninteger16 _ (.unsigned .w32) _ _ rfl]
  rw [hev]

theorem step_shared_load_imm_backward (P : List Instruction) (p : Params) (profile : MachineProfile)
    (t : Tid) (O : Oracle) (s : MachineState) (dst : Register)
    (off : Nat) (hoff : off + 4 ≤ 68) (halign : off % 4 = 0)
    (hs : s.status = .running)
    (hf : P[s.pc]? = some ⟨none, .load ⟨.unsigned .w32, .sharedCTA, weakAttrs, dst,
      ⟨.immediate (.bits 32 0), BitVec.ofNat 32 off⟩⟩⟩)
    (hnf : (MachineState.tick P geometry (coord t) profile (memory p) O s).status = .running) :
    ∃ v : Word32,
      O s.query = .scalar (.bits 32 v) ∧
      MachineState.tick P geometry (coord t) profile (memory p) O s =
        (({ (s.emitMemory geometry (coord t)
          ⟨.gpuThread (thread t), .load, weakAttrs,
            some (sharedU32Access off hoff v), none⟩).advance
          with query := s.query + 1 }).write dst (.bits 32 v)) := by
  have hadd : (0#32 : BitVec 32).setWidth 64 + BitVec.ofInt 64 (BitVec.ofNat 32 off).toInt =
      BitVec.ofNat 64 off := by
    have hti : (BitVec.ofNat 32 off).toInt = (off : Int) := by
      rw [BitVec.toInt_eq_toNat_cond]
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : off < 2^32),
        show 2 * off < 2^32 by omega, ↓reduceIte]
    rw [hti, BitVec.ofInt_natCast]
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_ofNat]
  have hok : ∃ next, s.evalLoad geometry (coord t) (memory p) O
      ⟨.unsigned .w32, .sharedCTA, weakAttrs, dst, ⟨.immediate (.bits 32 0), BitVec.ofNat 32 off⟩⟩ = .ok next := by
    simp only [MachineState.tick, hs, hf, MachineState.step, MachineState.evalOpcode] at hnf
    cases he : s.evalLoad geometry (coord t) (memory p) O
        ⟨.unsigned .w32, .sharedCTA, weakAttrs, dst, ⟨.immediate (.bits 32 0), BitVec.ofNat 32 off⟩⟩ with
    | ok next => exact ⟨next, rfl⟩
    | error err =>
      change (match s.evalLoad geometry (coord t) (memory p) O
        ⟨.unsigned .w32, .sharedCTA, weakAttrs, dst, ⟨.immediate (.bits 32 0), BitVec.ofNat 32 off⟩⟩ with
        | .ok state => state | .error reason => { s with status := .fault reason }).status = .running at hnf
      rw [he] at hnf; simp at hnf
  obtain ⟨next, he⟩ := hok
  obtain ⟨raw, value, _, _, hpt, hread, htype, _, _, _, _, _, _, _⟩ :=
    MachineState.evalLoad_data_provenance s next geometry (coord t) (memory p) O _ he
  have hp : s.memoryPointer geometry (coord t) ⟨.immediate (.bits 32 0), BitVec.ofNat 32 off⟩ =
      .ok (BitVec.ofNat 64 off) := by
    simp only [MachineState.memoryPointer, MachineState.pointerBits, MachineState.operand,
      bind, Except.bind, pure, Except.pure]
    change Except.ok ((0#32 : BitVec 32).setWidth 64 + BitVec.ofInt 64 (BitVec.ofNat 32 off).toInt) = _
    exact congrArg Except.ok hadd
  have hrawEq : raw = BitVec.ofNat 64 off := by injection (hpt.symm.trans hp)
  subst hrawEq
  have ord := shared_not_param p t (BitVec.ofNat 64 off)
  dsimp [thread] at ord
  have hO := MachineState.readLoadValue_oracle_of_nonparam
    (memory p) (geometry.threadId (coord t)) O s.query .sharedCTA
    (BitVec.ofNat 64 off) (.unsigned .w32) value (by decide) ord hread
  cases value with
  | bits w v =>
    have hw : w = 32 := by simpa [ScalarType.acceptsMemoryRead, ScalarType.accepts, IntegerWidth.bits] using htype
    subst hw
    exact ⟨v, hO, step_shared_load_imm_forward P p profile t O s dst off hoff halign v hs hf hO⟩
  | predicate _ | real _ _ | packedReal _ _ _ =>
    simp [ScalarType.acceptsMemoryRead, ScalarType.accepts] at htype

theorem step_shared_store (P : List Instruction) (p : Params) (profile : MachineProfile)
    (t : Tid) (O : Oracle) (s : MachineState) (attrs : MemoryAttributes)
    (hattrs : attrs = weakAttrs ∨ attrs = relAttrs)
    (valReg ptr : Register) (off : Nat) (hoff : off + 4 ≤ 68) (halign : off % 4 = 0) (v : Word32)
    (hs : s.status = .running)
    (hf : P[s.pc]? = some ⟨none, .store ⟨.unsigned .w32, .sharedCTA, attrs, .register valReg, ⟨.register ptr, 0⟩⟩⟩)
    (hval : s.registers valReg = some (.bits 32 v))
    (hptr : s.registers ptr = some (.bits 32 (BitVec.ofNat 32 off))) :
    MachineState.tick P geometry (coord t) profile (memory p) O s =
      (s.emitMemory geometry (coord t)
        ⟨.gpuThread (thread t), .store, attrs, none,
          some (sharedU32Access off hoff v)⟩).advance := by
  have hzx : (BitVec.ofNat 32 off).setWidth 64 = BitVec.ofNat 64 off := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    omega
  have hp : s.memoryPointer geometry (coord t) ⟨.register ptr, 0⟩ = .ok (BitVec.ofNat 64 off) := by
    simp [MachineState.memoryPointer, MachineState.pointerBits, MachineState.operand, hptr, hzx,
      bind, Except.bind, pure, Except.pure]
  have typed : MachineState.requireTransferType (.unsigned .w32) (.bits 32 v) = .ok (.bits 32 v) := rfl
  have he : encodeMemoryValue (.unsigned .w32) (.bits 32 v) = some ⟨4, by decide, integerBytes 4 v⟩ := rfl
  have ha := shared_access_valid p t off hoff halign v
  have hcw := check_param_write_shared p t off hoff v
  have hwr : ordinaryStoreWritable (sharedU32Access off hoff v).footprint.space = true := rfl
  dsimp [thread] at ha hcw
  have hsem : ordinaryMemorySemanticsIn attrs.semantics (sharedU32Access off hoff v).footprint.space = true := by
    rcases hattrs with rfl | rfl <;> rfl
  have hwf : attrs.wellFormed := by rcases hattrs with rfl | rfl <;> simp [MemoryAttributes.wellFormed, weakAttrs, relAttrs]
  have hproxy : attrs.proxy = .generic := by rcases hattrs with rfl | rfl <;> rfl
  have hne_acq : attrs.semantics ≠ .acquire := by rcases hattrs with rfl | rfl <;> decide
  simp only [MachineState.tick, hs, hf, MachineState.step, MachineState.evalOpcode]
  have hev : s.evalStore geometry (coord t) (memory p)
      ⟨.unsigned .w32, .sharedCTA, attrs, .register valReg, ⟨.register ptr, 0⟩⟩ =
      .ok ((s.emitMemory geometry (coord t)
        ⟨.gpuThread (thread t), .store, attrs, none,
          some (sharedU32Access off hoff v)⟩).advance) := by
    simp only [MachineState.evalStore]
    rw [hp]
    rcases hattrs with rfl | rfl <;>
    · simp [MachineState.operand, hval, typed, he, ha, hwr, hcw,
        ordinaryMemorySemanticsIn, weakAttrs, relAttrs,
        MemoryOperation.wellFormed, MemoryAttributes.wellFormed,
        pure, bind, Except.bind, Except.pure, thread]
      try rfl
  rw [hev]

end Cutlass.Bug0018PipelineTail
