import Common.Proof.Values.Integer16FrameRules
import Common.Proof.Execution.Memory.LoadSourceRules
import Common.Proof.Execution.Trace.RunRules
import Common.Proof.Execution.Collectives.CpAsyncDataRules
import cutlass.Bug0001CpAsyncScale.SourceProof

namespace Cutlass.Bug0001CpAsyncScale
open PTX.Model
set_option maxHeartbeats 400000

@[simp] theorem put_self {α : Type} (regs : Nat → α) (dst : Nat) (v : α) :
    PTX.put regs dst v dst = v := by simp [PTX.put]

@[simp] theorem put_ne {α : Type} (regs : Nat → α) {dst r : Nat} (v : α) (hne : r ≠ dst) :
    PTX.put regs dst v r = regs r := by simp [PTX.put, hne]

@[simp] theorem machine_bits_self {n : Nat} (v : BitVec n) :
    MachineState.bits n (.bits n v) = .ok v := by
  simp [MachineState.bits]

theorem truncate64 (x : BitVec 64) : AddressWidth.truncate .b64 x = x := by
  apply BitVec.eq_of_toNat_eq
  simp [AddressWidth.truncate, AddressWidth.bits, Nat.mod_eq_of_lt x.isLt]

theorem truncate32_of_lt (n : Nat) (hn : n < 2 ^ 32) :
    AddressWidth.truncate .b32 (BitVec.ofNat 64 n) = BitVec.ofNat 64 n := by
  apply BitVec.eq_of_toNat_eq
  simp only [AddressWidth.truncate, AddressWidth.bits, BitVec.toNat_ofNat]
  omega

-- Projection-only MachineState lemmas to prevent exponential record-update blowup
theorem write_registers (s : MachineState) (r : Register) (v : Scalar) :
    (s.write r v).registers = PTX.put s.registers r (some v) := rfl
theorem advance_registers (s : MachineState) : s.advance.registers = s.registers := rfl
theorem emitMemory_registers (s : MachineState) (g : LaunchGeometry) (c : ThreadCoord g)
    (op : MemoryOperation SymbolicByte) : (s.emitMemory g c op).registers = s.registers := rfl
theorem emitKinds_registers (s : MachineState) (g : LaunchGeometry) (c : ThreadCoord g)
    (ks : List (EventKind SymbolicByte)) : (s.emitKinds g c ks).registers = s.registers := rfl

theorem write_query (s : MachineState) (r : Register) (v : Scalar) :
    (s.write r v).query = s.query := rfl
theorem advance_query (s : MachineState) : s.advance.query = s.query := rfl
theorem emitMemory_query (s : MachineState) (g : LaunchGeometry) (c : ThreadCoord g)
    (op : MemoryOperation SymbolicByte) : (s.emitMemory g c op).query = s.query := rfl
theorem emitKinds_query (s : MachineState) (g : LaunchGeometry) (c : ThreadCoord g)
    (ks : List (EventKind SymbolicByte)) : (s.emitKinds g c ks).query = s.query := rfl

theorem write_events (s : MachineState) (r : Register) (v : Scalar) :
    (s.write r v).events = s.events := rfl
theorem advance_events (s : MachineState) : s.advance.events = s.events := rfl
theorem emitMemory_events (s : MachineState) (g : LaunchGeometry) (c : ThreadCoord g)
    (op : MemoryOperation SymbolicByte) :
    (s.emitMemory g c op).events =
      s.events ++ [⟨.program ⟨g.threadId c, s.instruction, 0, 0⟩, .memory op⟩] := rfl
theorem emitKinds_events_one (s : MachineState) (g : LaunchGeometry) (c : ThreadCoord g)
    (k : EventKind SymbolicByte) :
    (s.emitKinds g c [k]).events =
      s.events ++ [⟨.program ⟨g.threadId c, s.instruction, 0, 0⟩, k⟩] := rfl
theorem emitKinds_events_two (s : MachineState) (g : LaunchGeometry) (c : ThreadCoord g)
    (k0 k1 : EventKind SymbolicByte) :
    (s.emitKinds g c [k0, k1]).events =
      s.events ++ [⟨.program ⟨g.threadId c, s.instruction, 0, 0⟩, k0⟩,
                   ⟨.program ⟨g.threadId c, s.instruction, 1, 1⟩, k1⟩] := rfl

theorem write_instruction (s : MachineState) (r : Register) (v : Scalar) :
    (s.write r v).instruction = s.instruction := rfl
theorem advance_instruction (s : MachineState) : s.advance.instruction = s.instruction + 1 := rfl
theorem emitMemory_instruction (s : MachineState) (g : LaunchGeometry) (c : ThreadCoord g)
    (op : MemoryOperation SymbolicByte) : (s.emitMemory g c op).instruction = s.instruction := rfl
theorem emitKinds_instruction (s : MachineState) (g : LaunchGeometry) (c : ThreadCoord g)
    (ks : List (EventKind SymbolicByte)) : (s.emitKinds g c ks).instruction = s.instruction := rfl

theorem write_pc (s : MachineState) (r : Register) (v : Scalar) : (s.write r v).pc = s.pc := rfl
theorem advance_pc (s : MachineState) : s.advance.pc = s.pc + 1 := rfl
theorem emitMemory_pc (s : MachineState) (g : LaunchGeometry) (c : ThreadCoord g)
    (op : MemoryOperation SymbolicByte) : (s.emitMemory g c op).pc = s.pc := rfl
theorem emitKinds_pc (s : MachineState) (g : LaunchGeometry) (c : ThreadCoord g)
    (ks : List (EventKind SymbolicByte)) : (s.emitKinds g c ks).pc = s.pc := rfl

theorem write_status (s : MachineState) (r : Register) (v : Scalar) :
    (s.write r v).status = s.status := rfl
theorem advance_status (s : MachineState) : s.advance.status = s.status := rfl
theorem emitMemory_status (s : MachineState) (g : LaunchGeometry) (c : ThreadCoord g)
    (op : MemoryOperation SymbolicByte) : (s.emitMemory g c op).status = s.status := rfl
theorem emitKinds_status (s : MachineState) (g : LaunchGeometry) (c : ThreadCoord g)
    (ks : List (EventKind SymbolicByte)) : (s.emitKinds g c ks).status = s.status := rfl

-- BitVec arithmetic identities for Tid = Fin 4
theorem peerTid_involutive (t : Tid) : peerTid (peerTid t) = t := by
  fin_cases t <;> decide

theorem tid_wide_mul_4 (t : Tid) :
    integerWideProduct false (BitVec.ofNat 32 t.val) 4 =
      BitVec.ofNat 64 (4 * t.val) := by
  fin_cases t <;> decide

theorem tid_shl_32_2 (t : Tid) :
    integerShift true false (BitVec.ofNat 32 t.val) 2 =
      BitVec.ofNat 32 (4 * t.val) := by
  fin_cases t <;> decide

theorem tid_shl_64_2 (t : Tid) :
    integerShift true false (BitVec.ofNat 64 t.val) 2 =
      BitVec.ofNat 64 (4 * t.val) := by
  fin_cases t <;> decide

theorem tid_u32_to_u64 (t : Tid) :
    (BitVec.ofNat 32 t.val).setWidth 64 = BitVec.ofNat 64 t.val := by
  fin_cases t <;> decide

theorem tid_u64_to_u32 (t : Tid) :
    (BitVec.ofNat 64 t.val).setWidth 32 = BitVec.ofNat 32 t.val := by
  fin_cases t <;> decide

theorem tid_zero_add_32 (t : Tid) :
    (0 : BitVec 32) + BitVec.ofNat 32 (4 * t.val) = BitVec.ofNat 32 (4 * t.val) := by
  fin_cases t <;> decide

theorem tid_add_zero_32 (t : Tid) :
    BitVec.ofNat 32 (4 * t.val) + (0 : BitVec 32) = BitVec.ofNat 32 (4 * t.val) := by
  fin_cases t <;> decide

theorem tid_xor_32_8 (t : Tid) :
    (BitVec.ofNat 32 (4 * t.val)) ^^^ 8 =
      BitVec.ofNat 32 (4 * (peerTid t).val) := by
  fin_cases t <;> decide

theorem tid_xor_64_8 (t : Tid) :
    (BitVec.ofNat 64 (4 * t.val)) ^^^ 8 =
      BitVec.ofNat 64 (4 * (peerTid t).val) := by
  fin_cases t <;> decide

theorem tid_gt_1_eq (t : Tid) :
    integerCompare .gt false (BitVec.ofNat 32 t.val) 1 = decide (2 ≤ t.val) := by
  fin_cases t <;> decide

theorem base_add_offset (base : Nat) (t : Tid) :
    BitVec.ofNat 64 base + BitVec.ofNat 64 (4 * t.val) = BitVec.ofNat 64 (base + 4 * t.val) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.add_mod_mod, Nat.mod_add_mod]

theorem paddedBytes_four (bs : Fin 4 → SymbolicByte) :
    paddedBytes bs 4 = bs := by
  funext i; exact paddedBytes_prefix bs i i.isLt

-- Memory access descriptors
def paramAccess64 (off : Nat) (hoff : off + 8 ≤ 24) (v : BitVec 64) : MemoryAccess SymbolicByte :=
  ⟨⟨.kernelParam 0 0, BitVec.ofNat 64 off, 8, by decide, by
    have : off < 2 ^ 64 := by omega
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt this]; omega⟩, integerBytes 8 v⟩

def globalAccessBytes4 (p : Params) (buf : Buffer) (t : Tid) (hb : p.base buf + 16 ≤ 2 ^ 64)
    (bs : Fin 4 → SymbolicByte) : MemoryAccess SymbolicByte :=
  ⟨⟨.global 0, BitVec.ofNat 64 (p.base buf + 4 * t.val), 4, by decide, by
    have ht := t.isLt
    have hlt : p.base buf + 4 * t.val < 2 ^ 64 := by omega
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]; omega⟩, bs⟩

def globalAccessU32 (p : Params) (buf : Buffer) (t : Tid) (hb : p.base buf + 16 ≤ 2 ^ 64)
    (v : Word32) : MemoryAccess SymbolicByte :=
  globalAccessBytes4 p buf t hb (integerBytes 4 v)

def sharedAccessBytes4 (t : Tid) (bs : Fin 4 → SymbolicByte) : MemoryAccess SymbolicByte :=
  ⟨⟨.shared cta0, BitVec.ofNat 64 (4 * t.val), 4, by decide, by
    have ht := t.isLt
    have hlt : 4 * t.val < 2 ^ 64 := by omega
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]; omega⟩, bs⟩

def sharedAccessU32 (t : Tid) (v : Word32) : MemoryAccess SymbolicByte :=
  sharedAccessBytes4 t (integerBytes 4 v)

theorem param64_byte_resolves (p : Params) (off : Nat) (hoff : off + 8 ≤ 24)
    (v : BitVec 64) (i : Fin 8) :
    (memory p).layout ((paramAccess64 off hoff v).footprint.byteAt i) = some ⟨4, off + i.val⟩ := by
  have hi := i.isLt
  simp [memory, paramAccess64, Footprint.byteAt, BitVec.toNat_ofNat]
  omega

theorem globalBytes4_byte_resolves (p : Params)
    (noWrap : ∀ buf, p.base buf + 16 ≤ 2 ^ 64)
    (disjoint : ∀ first last, first ≠ last →
      p.base first + 16 ≤ p.base last ∨ p.base last + 16 ≤ p.base first)
    (buf : Buffer) (t : Tid) (bs : Fin 4 → SymbolicByte) (i : Fin 4) :
    (memory p).layout ((globalAccessBytes4 p buf t (noWrap buf) bs).footprint.byteAt i) =
      some ⟨buf.alloc, 4 * t.val + i.val⟩ := by
  have ht := t.isLt; have hi := i.isLt; have hb := noWrap buf
  have heq : (globalAccessBytes4 p buf t (noWrap buf) bs).footprint.byteAt i =
      ⟨.global 0, BitVec.ofNat 64 (p.base buf + (4 * t.val + i.val))⟩ := by
    simp only [globalAccessBytes4, Footprint.byteAt, ByteAddress.mk.injEq, true_and]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ofNat]
    have h1 : p.base buf + 4 * t.val < 2 ^ 64 := by omega
    rw [Nat.mod_eq_of_lt h1]; omega
  rw [heq]
  exact memory_global_buffer p noWrap disjoint buf (4 * t.val + i.val) (by omega)

theorem sharedBytes4_byte_resolves (p : Params) (t : Tid) (bs : Fin 4 → SymbolicByte) (i : Fin 4) :
    (memory p).layout ((sharedAccessBytes4 t bs).footprint.byteAt i) =
      some ⟨3, 4 * t.val + i.val⟩ := by
  have ht := t.isLt; have hi := i.isLt
  have heq : (sharedAccessBytes4 t bs).footprint.byteAt i =
      ⟨.shared cta0, BitVec.ofNat 64 (4 * t.val + i.val)⟩ := by
    simp only [sharedAccessBytes4, Footprint.byteAt, ByteAddress.mk.injEq, true_and]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ofNat]
    omega
  rw [heq]
  exact memory_shared_byte p (4 * t.val + i.val) (by omega)

private theorem thread_launch (t : Tid) :
    (thread t).cta.cluster.device = 0 ∧ (thread t).cta.cluster.grid = 0 ∧ (thread t).cta = cta0 := by
  fin_cases t <;> decide

theorem param64_access_valid (p : Params) (t : Tid)
    (off : Nat) (hoff : off + 8 ≤ 24) (halign : off % 8 = 0) (v : BitVec 64) :
    MachineState.makeMemoryAccess (memory p) (thread t) .param (BitVec.ofNat 64 off)
      ⟨8, by decide, integerBytes 8 v⟩ 8 = .ok (paramAccess64 off hoff v) := by
  have htl := thread_launch t
  have hoff_nat : (BitVec.ofNat 64 off).toNat = off := by
    simp only [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  apply MachineState.makeMemoryAccess_of_valid (hinput := rfl) (memory p) (thread t) .param
    (BitVec.ofNat 64 off) _ 8 ⟨.kernelParam 0 0, BitVec.ofNat 64 off⟩
  · simp [memory, AddressModel.resolve, AddressModel.directTarget, AddressWidths.forSpace,
      truncate64, htl.1, htl.2.1]
  · decide
  · simpa [hoff_nat] using halign
  · simpa [hoff_nat] using halign
  · intro i
    have hi : i.val < 8 := i.isLt
    simp [memory, AddressModel.resolve, AddressModel.directTarget, AddressWidths.forSpace,
      truncate64, htl.1, htl.2.1, Footprint.byteAt, BitVec.add_def, hoff_nat]
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_ofNat]; omega
  · intro i
    change ((memory p).layout ((paramAccess64 off hoff v).footprint.byteAt i)).isSome = true
    rw [param64_byte_resolves p off hoff v i]; rfl

theorem globalBytes4_access_valid (p : Params)
    (noWrap : ∀ buf, p.base buf + 16 ≤ 2 ^ 64)
    (aligned : ∀ buf, p.base buf % 4 = 0)
    (disjoint : ∀ first last, first ≠ last →
      p.base first + 16 ≤ p.base last ∨ p.base last + 16 ≤ p.base first)
    (t : Tid) (buf : Buffer) (slot : Tid) (bs : Fin 4 → SymbolicByte) :
    MachineState.makeMemoryAccess (memory p) (thread t) .global
      (BitVec.ofNat 64 (p.base buf + 4 * slot.val)) ⟨4, by decide, bs⟩ 4 =
      .ok (globalAccessBytes4 p buf slot (noWrap buf) bs) := by
  have htl := thread_launch t
  have hs := slot.isLt; have hb := noWrap buf; have ha := aligned buf
  have hoff_nat : (BitVec.ofNat 64 (p.base buf + 4 * slot.val)).toNat = p.base buf + 4 * slot.val := by
    simp only [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  apply MachineState.makeMemoryAccess_of_valid (hinput := rfl) (memory p) (thread t) .global
    (BitVec.ofNat 64 (p.base buf + 4 * slot.val)) _ 4
    ⟨.global 0, BitVec.ofNat 64 (p.base buf + 4 * slot.val)⟩
  · simp [memory, AddressModel.resolve, AddressModel.directTarget, AddressWidths.forSpace,
      truncate64, htl.1]
  · decide
  · rw [hoff_nat]; omega
  · rw [hoff_nat]; omega
  · intro i
    have hi : i.val < 4 := i.isLt
    simp [memory, AddressModel.resolve, AddressModel.directTarget, AddressWidths.forSpace,
      truncate64, htl.1, Footprint.byteAt, BitVec.add_def, hoff_nat]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ofNat]
    have hmi : i.val % 18446744073709551616 = i.val := Nat.mod_eq_of_lt (by omega)
    rw [hmi]
  · intro i
    change ((memory p).layout ((globalAccessBytes4 p buf slot (noWrap buf) bs).footprint.byteAt i)).isSome = true
    rw [globalBytes4_byte_resolves p noWrap disjoint buf slot bs i]; rfl

theorem sharedBytes4_access_valid (p : Params) (t : Tid) (slot : Tid) (bs : Fin 4 → SymbolicByte) :
    MachineState.makeMemoryAccess (memory p) (thread t) .sharedCTA
      (BitVec.ofNat 64 (4 * slot.val)) ⟨4, by decide, bs⟩ 4 =
      .ok (sharedAccessBytes4 slot bs) := by
  have htl := thread_launch t
  have hs := slot.isLt
  have hoff_nat : (BitVec.ofNat 64 (4 * slot.val)).toNat = 4 * slot.val := by
    simp only [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  apply MachineState.makeMemoryAccess_of_valid (hinput := rfl) (memory p) (thread t) .sharedCTA
    (BitVec.ofNat 64 (4 * slot.val)) _ 4 ⟨.shared cta0, BitVec.ofNat 64 (4 * slot.val)⟩
  · simp [memory, AddressModel.resolve, AddressModel.directTarget, AddressWidths.forSpace,
      truncate32_of_lt _ (by omega : 4 * slot.val < 2 ^ 32), htl.2.2]
  · decide
  · rw [hoff_nat]; omega
  · rw [hoff_nat]; omega
  · intro i
    have hi : i.val < 4 := i.isLt
    simp [memory, AddressModel.resolve, AddressModel.directTarget, AddressWidths.forSpace,
      htl.2.2, Footprint.byteAt, BitVec.add_def, hoff_nat]
    have hmi : i.val % 18446744073709551616 = i.val := Nat.mod_eq_of_lt (by omega)
    rw [hmi, truncate32_of_lt _ (by omega : 4 * slot.val + i.val < 2 ^ 32)]
  · intro i
    change ((memory p).layout ((sharedAccessBytes4 slot bs).footprint.byteAt i)).isSome = true
    rw [sharedBytes4_byte_resolves p slot bs i]; rfl

theorem global_param_alias_none (p : Params) (t : Tid) (raw : BitVec 64) :
    (memory p).addressing.parameterAliasOfGlobal (thread t) raw = .ok none := by
  simp [AddressModel.parameterAliasOfGlobal, AddressModel.parameterAliasWindows, memory, pure, Except.pure]

theorem global_ordinary (p : Params) (t : Tid) (raw : BitVec 64) :
    (memory p).addressing.entryParameterAddress (thread t) .global raw = .ok none := by
  simp [AddressModel.entryParameterAddress, global_param_alias_none]

theorem shared_ordinary (p : Params) (t : Tid) (raw : BitVec 64) :
    (memory p).addressing.entryParameterAddress (thread t) .sharedCTA raw = .ok none := by
  simp [AddressModel.entryParameterAddress, pure, Except.pure]

theorem check_write_global_ok (p : Params) (t : Tid) (buf : Buffer) (slot : Tid)
    (hb : p.base buf + 16 ≤ 2 ^ 64) (bs : Fin 4 → SymbolicByte) :
    MachineState.checkEntryParameterWrite (memory p) (thread t)
      (globalAccessBytes4 p buf slot hb bs).footprint = .ok () := by
  simp only [MachineState.checkEntryParameterWrite, globalAccessBytes4, global_param_alias_none,
    Except.mapError, bind, Except.bind, pure, Except.pure]
  rfl

theorem check_write_shared_ok (p : Params) (t : Tid) (fp : Footprint) (hsp : fp.space = .shared cta0) :
    MachineState.checkEntryParameterWrite (memory p) (thread t) fp = .ok () := by
  simp [MachineState.checkEntryParameterWrite, hsp, pure, Except.pure]

-- Direct entry parameter loads
private theorem direct_param_source_stage0 (p : Params) (t : Tid) (O : Oracle) (q : Nat) :
    MachineState.readLoadValue (memory p) (thread t) O q .param 0 (.unsigned .w64) =
      .ok (.bits 64 (BitVec.ofNat 64 p.stage0)) := by
  have htl := thread_launch t
  have hres : (memory p).addressing.resolve (thread t) .param 0 = some ⟨.kernelParam 0 0, 0⟩ := by
    simp [memory, AddressModel.resolve, AddressModel.directTarget, AddressWidths.forSpace,
      truncate64, htl.1, htl.2.1]
  have hbytes : EntryParameters.readBytes (memory p).entryParameters ⟨.kernelParam 0 0, 0⟩ 8 (by decide) =
      some ⟨8, by decide, integerBytes 8 (BitVec.ofNat 64 p.stage0)⟩ :=
    EntryParameters.readBytes_of_image (memory p).entryParameters ⟨.kernelParam 0 0, 0⟩
      ⟨8, by decide, integerBytes 8 (BitVec.ofNat 64 p.stage0)⟩ (by simp)
      (fun i => by fin_cases i <;> simp [memory, EntryParameters.imageOfBytes, parameterByte, geometry])
  have hdec : EntryParameters.decodePayload (.unsigned .w64)
      ⟨8, by decide, integerBytes 8 (BitVec.ofNat 64 p.stage0)⟩ =
      some (.bits 64 (BitVec.ofNat 64 p.stage0)) :=
    EntryParameters.decodePayload_unsigned .w64 (BitVec.ofNat 64 p.stage0)
  have hval : EntryParameters.readValue (memory p).entryParameters ⟨.kernelParam 0 0, 0⟩ (.unsigned .w64) =
      some (.bits 64 (BitVec.ofNat 64 p.stage0),
        ⟨8, by decide, integerBytes 8 (BitVec.ofNat 64 p.stage0)⟩) := by
    unfold EntryParameters.readValue
    change (EntryParameters.readBytes (memory p).entryParameters ⟨.kernelParam 0 0, 0⟩ 8 (by decide) >>=
      fun payload => EntryParameters.decodePayload (.unsigned .w64) payload >>=
        fun value => some (value, payload)) = _
    rw [hbytes]; dsimp only [bind, Option.bind]; rw [hdec]
  simp only [MachineState.readLoadValue, ↓reduceIte, hres, bind, Except.bind, pure, Except.pure]
  change (match EntryParameters.readValue (memory p).entryParameters ⟨.kernelParam 0 0, 0⟩ (.unsigned .w64) with
    | some (value, _) => Except.ok value
    | none => Except.error (MachineFault.memory "missing or malformed kernel launch parameter")) = _
  rw [hval]

private theorem direct_param_source_prevSmem (p : Params) (t : Tid) (O : Oracle) (q : Nat) :
    MachineState.readLoadValue (memory p) (thread t) O q .param 8 (.unsigned .w64) =
      .ok (.bits 64 (BitVec.ofNat 64 p.prevSmem)) := by
  have htl := thread_launch t
  have hres : (memory p).addressing.resolve (thread t) .param 8 = some ⟨.kernelParam 0 0, 8⟩ := by
    simp [memory, AddressModel.resolve, AddressModel.directTarget, AddressWidths.forSpace,
      truncate64, htl.1, htl.2.1]
  have hbytes : EntryParameters.readBytes (memory p).entryParameters ⟨.kernelParam 0 0, 8⟩ 8 (by decide) =
      some ⟨8, by decide, integerBytes 8 (BitVec.ofNat 64 p.prevSmem)⟩ :=
    EntryParameters.readBytes_of_image (memory p).entryParameters ⟨.kernelParam 0 0, 8⟩
      ⟨8, by decide, integerBytes 8 (BitVec.ofNat 64 p.prevSmem)⟩ (by simp)
      (fun i => by fin_cases i <;> simp [memory, EntryParameters.imageOfBytes, parameterByte, geometry])
  have hdec : EntryParameters.decodePayload (.unsigned .w64)
      ⟨8, by decide, integerBytes 8 (BitVec.ofNat 64 p.prevSmem)⟩ =
      some (.bits 64 (BitVec.ofNat 64 p.prevSmem)) :=
    EntryParameters.decodePayload_unsigned .w64 (BitVec.ofNat 64 p.prevSmem)
  have hval : EntryParameters.readValue (memory p).entryParameters ⟨.kernelParam 0 0, 8⟩ (.unsigned .w64) =
      some (.bits 64 (BitVec.ofNat 64 p.prevSmem),
        ⟨8, by decide, integerBytes 8 (BitVec.ofNat 64 p.prevSmem)⟩) := by
    unfold EntryParameters.readValue
    change (EntryParameters.readBytes (memory p).entryParameters ⟨.kernelParam 0 0, 8⟩ 8 (by decide) >>=
      fun payload => EntryParameters.decodePayload (.unsigned .w64) payload >>=
        fun value => some (value, payload)) = _
    rw [hbytes]; dsimp only [bind, Option.bind]; rw [hdec]
  simp only [MachineState.readLoadValue, ↓reduceIte, hres, bind, Except.bind, pure, Except.pure]
  change (match EntryParameters.readValue (memory p).entryParameters ⟨.kernelParam 0 0, 8⟩ (.unsigned .w64) with
    | some (value, _) => Except.ok value
    | none => Except.error (MachineFault.memory "missing or malformed kernel launch parameter")) = _
  rw [hval]

private theorem direct_param_source_out (p : Params) (t : Tid) (O : Oracle) (q : Nat) :
    MachineState.readLoadValue (memory p) (thread t) O q .param 16 (.unsigned .w64) =
      .ok (.bits 64 (BitVec.ofNat 64 p.out)) := by
  have htl := thread_launch t
  have hres : (memory p).addressing.resolve (thread t) .param 16 = some ⟨.kernelParam 0 0, 16⟩ := by
    simp [memory, AddressModel.resolve, AddressModel.directTarget, AddressWidths.forSpace,
      truncate64, htl.1, htl.2.1]
  have hbytes : EntryParameters.readBytes (memory p).entryParameters ⟨.kernelParam 0 0, 16⟩ 8 (by decide) =
      some ⟨8, by decide, integerBytes 8 (BitVec.ofNat 64 p.out)⟩ :=
    EntryParameters.readBytes_of_image (memory p).entryParameters ⟨.kernelParam 0 0, 16⟩
      ⟨8, by decide, integerBytes 8 (BitVec.ofNat 64 p.out)⟩ (by simp)
      (fun i => by fin_cases i <;> simp [memory, EntryParameters.imageOfBytes, parameterByte, geometry])
  have hdec : EntryParameters.decodePayload (.unsigned .w64)
      ⟨8, by decide, integerBytes 8 (BitVec.ofNat 64 p.out)⟩ =
      some (.bits 64 (BitVec.ofNat 64 p.out)) :=
    EntryParameters.decodePayload_unsigned .w64 (BitVec.ofNat 64 p.out)
  have hval : EntryParameters.readValue (memory p).entryParameters ⟨.kernelParam 0 0, 16⟩ (.unsigned .w64) =
      some (.bits 64 (BitVec.ofNat 64 p.out),
        ⟨8, by decide, integerBytes 8 (BitVec.ofNat 64 p.out)⟩) := by
    unfold EntryParameters.readValue
    change (EntryParameters.readBytes (memory p).entryParameters ⟨.kernelParam 0 0, 16⟩ 8 (by decide) >>=
      fun payload => EntryParameters.decodePayload (.unsigned .w64) payload >>=
        fun value => some (value, payload)) = _
    rw [hbytes]; dsimp only [bind, Option.bind]; rw [hdec]
  simp only [MachineState.readLoadValue, ↓reduceIte, hres, bind, Except.bind, pure, Except.pure]
  change (match EntryParameters.readValue (memory p).entryParameters ⟨.kernelParam 0 0, 16⟩ (.unsigned .w64) with
    | some (value, _) => Except.ok value
    | none => Except.error (MachineFault.memory "missing or malformed kernel launch parameter")) = _
  rw [hval]

private theorem direct_param_source (p : Params) (t : Tid) (O : Oracle) (q : Nat) (buf : Buffer) :
    MachineState.readLoadValue (memory p) (thread t) O q .param (BitVec.ofNat 64 (8 * buf.alloc)) (.unsigned .w64) =
      .ok (.bits 64 (BitVec.ofNat 64 (p.base buf))) := by
  cases buf
  · exact direct_param_source_stage0 p t O q
  · exact direct_param_source_prevSmem p t O q
  · exact direct_param_source_out p t O q

theorem step_param_load (P : List Instruction) (p : Params) (profile : MachineProfile)
    (t : Tid) (O : Oracle) (s : MachineState) (buf : Buffer) (dst : Register)
    (hs : s.status = .running)
    (hf : P[s.pc]? = some ⟨none, .load ⟨.unsigned .w64, .param, ⟨.weak, none, .generic⟩, dst,
      ⟨.immediate (.bits 64 (BitVec.ofNat 64 (8 * buf.alloc))), 0⟩⟩⟩) :
    let hoff : 8 * buf.alloc + 8 ≤ 24 := by cases buf <;> decide
    let op : MemoryOperation SymbolicByte :=
      ⟨.gpuThread (thread t), .load, ⟨.weak, none, .generic⟩,
        some (paramAccess64 (8 * buf.alloc) hoff (BitVec.ofNat 64 (p.base buf))), none⟩
    MachineState.tick P geometry (coord t) profile (memory p) O s =
      ((s.emitMemory geometry (coord t) op).advance).write dst (.bits 64 (BitVec.ofNat 64 (p.base buf))) := by
  have hoff : 8 * buf.alloc + 8 ≤ 24 := by cases buf <;> decide
  have halign : (8 * buf.alloc) % 8 = 0 := by cases buf <;> decide
  have he : encodeMemoryValue (.unsigned .w64) (.bits 64 (BitVec.ofNat 64 (p.base buf))) =
      some ⟨8, by decide, integerBytes 8 (BitVec.ofNat 64 (p.base buf))⟩ := rfl
  have ha := param64_access_valid p t (8 * buf.alloc) hoff halign (BitVec.ofNat 64 (p.base buf))
  have hsrc := direct_param_source p t O s.query buf
  dsimp [thread] at ha hsrc
  simp only [MachineState.tick, hs, hf, MachineState.step, MachineState.evalOpcode]
  have hev : s.evalLoad geometry (coord t) (memory p) O
      ⟨.unsigned .w64, .param, ⟨.weak, none, .generic⟩, dst,
        ⟨.immediate (.bits 64 (BitVec.ofNat 64 (8 * buf.alloc))), 0⟩⟩ =
      .ok (((s.emitMemory geometry (coord t)
        ⟨.gpuThread (thread t), .load, ⟨.weak, none, .generic⟩,
          some (paramAccess64 (8 * buf.alloc) hoff (BitVec.ofNat 64 (p.base buf))), none⟩).advance).write
        dst (.bits 64 (BitVec.ofNat 64 (p.base buf)))) := by
    simp [MachineState.evalLoad, MachineState.memoryPointer, MachineState.pointerBits,
      MachineState.operand, hsrc, he, ordinaryMemorySemanticsIn,
      MemoryOperation.wellFormed, MemoryAttributes.wellFormed, ha,
      MachineState.loadNextQuery, MachineState.emitMemory, MachineState.write,
      pure, bind, Except.bind, Except.pure, thread, MachineState.advance]
    exact MachineState.writeMemoryValue_of_noninteger16 _ (.unsigned .w64) _ _ rfl
  rw [hev]

-- Scalar step rules
theorem step_cvta_global (P : List Instruction) (p : Params) (profile : MachineProfile)
    (t : Tid) (O : Oracle) (s : MachineState) (dst src : Register) (raw : BitVec 64)
    (hs : s.status = .running)
    (hf : P[s.pc]? = some ⟨none, .addressConversion ⟨.fromGeneric, .global, .b64, dst, .register src⟩⟩)
    (hr : s.registers src = some (.bits 64 raw)) :
    MachineState.tick P geometry (coord t) profile (memory p) O s =
      s.advance.write dst (.bits 64 raw) := by
  have htl := thread_launch t
  have hconv : (memory p).addressing.convertAddress (geometry.threadId (coord t))
      .fromGeneric .global raw = .ok raw := by
    have hdev : (geometry.threadId (coord t)).cta.cluster.device = 0 := htl.1
    simp only [AddressModel.convertAddress, AddressModel.cvtaFromGeneric,
      AddressModel.cvtaOrdinaryTargetSpace, AddressModel.resolve, AddressModel.matchingWindows,
      memory, AddressModel.directTarget, AddressWidths.forSpace, truncate64, hdev]
    simp [pure, Except.pure]
  simp only [MachineState.tick, hs, hf, MachineState.step, MachineState.evalOpcode,
    MachineState.evalAddressConversion, MachineState.operand, hr, MachineState.bits, AddressWidth.bits]
  simp [hconv, raw.isLt, bind, Except.bind, pure, Except.pure, Except.mapError]

theorem step_mov_u32_tidX (P : List Instruction) (p : Params) (profile : MachineProfile)
    (t : Tid) (O : Oracle) (s : MachineState) (dst : Register)
    (hs : s.status = .running)
    (hf : P[s.pc]? = some ⟨none, .scalar (.move (.unsigned .w32) dst (.special .tidX))⟩) :
    MachineState.tick P geometry (coord t) profile (memory p) O s =
      s.advance.write dst (.bits 32 (BitVec.ofNat 32 t.val)) := by
  simp [MachineState.tick, hs, hf, MachineState.step, MachineState.evalOpcode,
    MachineState.evalScalar, MachineState.readMoveOperand, MachineState.operand,
    specialRegisterValue, geometry, coord, MachineState.requireMoveType, MachineState.moveTypeAccepts,
    ScalarType.accepts, ScalarType.acceptsRegister, IntegerWidth.bits,
    MachineState.writeInputValue, MachineState.integer16Type,
    MachineState.writeMemoryValue, MachineState.canonicalInteger16Word,
    bind, Except.bind, pure, Except.pure]

theorem step_mov_u32_imm (P : List Instruction) (p : Params) (profile : MachineProfile)
    (t : Tid) (O : Oracle) (s : MachineState) (dst : Register) (imm : BitVec 32)
    (hs : s.status = .running)
    (hf : P[s.pc]? = some ⟨none, .scalar (.move (.unsigned .w32) dst (.immediate (.bits 32 imm)))⟩) :
    MachineState.tick P geometry (coord t) profile (memory p) O s =
      s.advance.write dst (.bits 32 imm) := by
  simp only [MachineState.tick, hs, hf, MachineState.step, MachineState.evalOpcode,
    MachineState.evalScalar, MachineState.readMoveOperand, MachineState.operand,
    MachineState.requireMoveType, MachineState.moveTypeAccepts, ScalarType.acceptsRegister,
    MachineState.writeInputValue, MachineState.integer16Type,
    MachineState.writeMemoryValue, MachineState.canonicalInteger16Word,
    bind, Except.bind, pure, Except.pure]
  rfl

theorem step_cvt_u64_u32 (P : List Instruction) (p : Params) (profile : MachineProfile)
    (t : Tid) (O : Oracle) (s : MachineState) (dst src : Register) (v : BitVec 32)
    (hs : s.status = .running)
    (hf : P[s.pc]? = some ⟨none, .scalar (.integerConvert ⟨false, .w32, false, .w64⟩ dst (.register src))⟩)
    (hr : s.registers src = some (.bits 32 v)) :
    MachineState.tick P geometry (coord t) profile (memory p) O s =
      s.advance.write dst (.bits 64 (v.setWidth 64)) := by
  simp [MachineState.tick, hs, hf, MachineState.step, MachineState.evalOpcode,
    MachineState.evalScalar, MachineState.readMoveOperand, MachineState.operand, hr,
    machine_bits_self, IntegerWidth.bits, IntegerConversion.apply,
    MachineState.writeMemoryValue, MachineState.canonicalInteger16Word,
    bind, Except.bind, pure, Except.pure]

theorem step_cvt_u32_u64 (P : List Instruction) (p : Params) (profile : MachineProfile)
    (t : Tid) (O : Oracle) (s : MachineState) (dst src : Register) (v : BitVec 64)
    (hs : s.status = .running)
    (hf : P[s.pc]? = some ⟨none, .scalar (.integerConvert ⟨false, .w64, false, .w32⟩ dst (.register src))⟩)
    (hr : s.registers src = some (.bits 64 v)) :
    MachineState.tick P geometry (coord t) profile (memory p) O s =
      s.advance.write dst (.bits 32 (v.setWidth 32)) := by
  simp [MachineState.tick, hs, hf, MachineState.step, MachineState.evalOpcode,
    MachineState.evalScalar, MachineState.readMoveOperand, MachineState.operand, hr,
    machine_bits_self, IntegerWidth.bits, IntegerConversion.apply,
    MachineState.writeMemoryValue, MachineState.canonicalInteger16Word,
    bind, Except.bind, pure, Except.pure]

theorem step_mul_wide_u32_imm (P : List Instruction) (p : Params) (profile : MachineProfile)
    (t : Tid) (O : Oracle) (s : MachineState) (dst a : Register) (av b : BitVec 32)
    (hs : s.status = .running)
    (hf : P[s.pc]? = some ⟨none, .scalar (.product .wide false .w32 dst (.register a) (.immediate (.bits 32 b)))⟩)
    (ha : s.registers a = some (.bits 32 av)) :
    MachineState.tick P geometry (coord t) profile (memory p) O s =
      s.advance.write dst (.bits 64 (integerWideProduct false av b)) := by
  simp [MachineState.tick, hs, hf, MachineState.step, MachineState.evalOpcode,
    MachineState.evalScalar, MachineState.operand, ha, machine_bits_self,
    IntegerWidth.bits, MachineState.productBits, MachineState.productWidth,
    MachineState.writeIntegerResult, MachineProfile.retainInteger16,
    bind, Except.bind, pure, Except.pure]

theorem step_shl_b32_imm (P : List Instruction) (p : Params) (profile : MachineProfile)
    (t : Tid) (O : Oracle) (s : MachineState) (dst a : Register) (av imm : BitVec 32)
    (hs : s.status = .running)
    (hf : P[s.pc]? = some ⟨none, .scalar (.shift true false .w32 dst (.register a) (.immediate (.bits 32 imm)))⟩)
    (ha : s.registers a = some (.bits 32 av)) :
    MachineState.tick P geometry (coord t) profile (memory p) O s =
      s.advance.write dst (.bits 32 (integerShift true false av imm)) := by
  simp [MachineState.tick, hs, hf, MachineState.step, MachineState.evalOpcode,
    MachineState.evalScalar, MachineState.operand, ha, machine_bits_self,
    IntegerWidth.bits, MachineState.writeIntegerResult, MachineProfile.retainInteger16,
    bind, Except.bind, pure, Except.pure]

theorem step_shl_b64_imm (P : List Instruction) (p : Params) (profile : MachineProfile)
    (t : Tid) (O : Oracle) (s : MachineState) (dst a : Register) (av : BitVec 64) (imm : BitVec 32)
    (hs : s.status = .running)
    (hf : P[s.pc]? = some ⟨none, .scalar (.shift true false .w64 dst (.register a) (.immediate (.bits 32 imm)))⟩)
    (ha : s.registers a = some (.bits 64 av)) :
    MachineState.tick P geometry (coord t) profile (memory p) O s =
      s.advance.write dst (.bits 64 (integerShift true false av imm)) := by
  simp [MachineState.tick, hs, hf, MachineState.step, MachineState.evalOpcode,
    MachineState.evalScalar, MachineState.operand, ha, machine_bits_self,
    IntegerWidth.bits, MachineState.writeIntegerResult, MachineProfile.retainInteger16,
    bind, Except.bind, pure, Except.pure]

theorem step_add_s32 (P : List Instruction) (p : Params) (profile : MachineProfile)
    (t : Tid) (O : Oracle) (s : MachineState) (dst a b : Register) (av bv : BitVec 32)
    (hs : s.status = .running)
    (hf : P[s.pc]? = some ⟨none, .scalar (.integerBinary .add true .w32 dst (.register a) (.register b))⟩)
    (ha : s.registers a = some (.bits 32 av))
    (hb : s.registers b = some (.bits 32 bv)) :
    MachineState.tick P geometry (coord t) profile (memory p) O s =
      s.advance.write dst (.bits 32 (av + bv)) := by
  simp [MachineState.tick, hs, hf, MachineState.step, MachineState.evalOpcode,
    MachineState.evalScalar, MachineState.operand, ha, hb, machine_bits_self,
    IntegerWidth.bits, integerBinary, MachineState.chooseInteger,
    MachineState.writeIntegerResult, MachineProfile.retainInteger16,
    bind, Except.bind, pure, Except.pure]
  rfl

theorem step_add_s64 (P : List Instruction) (p : Params) (profile : MachineProfile)
    (t : Tid) (O : Oracle) (s : MachineState) (dst a b : Register) (av bv : BitVec 64)
    (hs : s.status = .running)
    (hf : P[s.pc]? = some ⟨none, .scalar (.integerBinary .add true .w64 dst (.register a) (.register b))⟩)
    (ha : s.registers a = some (.bits 64 av))
    (hb : s.registers b = some (.bits 64 bv)) :
    MachineState.tick P geometry (coord t) profile (memory p) O s =
      s.advance.write dst (.bits 64 (av + bv)) := by
  simp [MachineState.tick, hs, hf, MachineState.step, MachineState.evalOpcode,
    MachineState.evalScalar, MachineState.operand, ha, hb, machine_bits_self,
    IntegerWidth.bits, integerBinary, MachineState.chooseInteger,
    MachineState.writeIntegerResult, MachineProfile.retainInteger16,
    bind, Except.bind, pure, Except.pure]
  rfl

theorem step_xor_b32_imm (P : List Instruction) (p : Params) (profile : MachineProfile)
    (t : Tid) (O : Oracle) (s : MachineState) (dst a : Register) (av imm : BitVec 32)
    (hs : s.status = .running)
    (hf : P[s.pc]? = some ⟨none, .scalar (.integerBinary .bitXor false .w32 dst (.register a) (.immediate (.bits 32 imm)))⟩)
    (ha : s.registers a = some (.bits 32 av)) :
    MachineState.tick P geometry (coord t) profile (memory p) O s =
      s.advance.write dst (.bits 32 (av ^^^ imm)) := by
  simp [MachineState.tick, hs, hf, MachineState.step, MachineState.evalOpcode,
    MachineState.evalScalar, MachineState.operand, ha, machine_bits_self,
    IntegerWidth.bits, integerBinary, MachineState.chooseInteger,
    MachineState.writeIntegerResult, MachineProfile.retainInteger16,
    bind, Except.bind, pure, Except.pure]
  rfl

theorem step_xor_b64_imm (P : List Instruction) (p : Params) (profile : MachineProfile)
    (t : Tid) (O : Oracle) (s : MachineState) (dst a : Register) (av imm : BitVec 64)
    (hs : s.status = .running)
    (hf : P[s.pc]? = some ⟨none, .scalar (.integerBinary .bitXor false .w64 dst (.register a) (.immediate (.bits 64 imm)))⟩)
    (ha : s.registers a = some (.bits 64 av)) :
    MachineState.tick P geometry (coord t) profile (memory p) O s =
      s.advance.write dst (.bits 64 (av ^^^ imm)) := by
  simp [MachineState.tick, hs, hf, MachineState.step, MachineState.evalOpcode,
    MachineState.evalScalar, MachineState.operand, ha, machine_bits_self,
    IntegerWidth.bits, integerBinary, MachineState.chooseInteger,
    MachineState.writeIntegerResult, MachineProfile.retainInteger16,
    bind, Except.bind, pure, Except.pure]
  rfl

theorem step_setp_gt_u32_imm (P : List Instruction) (p : Params) (profile : MachineProfile)
    (t : Tid) (O : Oracle) (s : MachineState) (dst a : Register) (av imm : BitVec 32)
    (hs : s.status = .running)
    (hf : P[s.pc]? = some ⟨none, .scalar (.compare .gt (.unsigned .w32) dst none (.register a) (.immediate (.bits 32 imm)) none)⟩)
    (ha : s.registers a = some (.bits 32 av)) :
    MachineState.tick P geometry (coord t) profile (memory p) O s =
      s.advance.write dst (.predicate (integerCompare .gt false av imm)) := by
  simp [MachineState.tick, hs, hf, MachineState.step, MachineState.evalOpcode,
    MachineState.evalScalar, MachineState.operand, ha, machine_bits_self,
    MachineState.integer16Type, IntegerWidth.bits, combinePredicates,
    bind, Except.bind, pure, Except.pure]

theorem step_branch_taken (P : List Instruction) (p : Params) (profile : MachineProfile)
    (t : Tid) (O : Oracle) (s : MachineState) (predReg : Register) (target : Nat)
    (hs : s.status = .running)
    (hf : P[s.pc]? = some ⟨some ⟨predReg, false⟩, .scalar (.branch target)⟩)
    (hp : s.registers predReg = some (.predicate true)) :
    MachineState.tick P geometry (coord t) profile (memory p) O s =
      { s.advance with pc := target } := by
  simp [MachineState.tick, hs, hf, MachineState.step, MachineState.predicate, hp,
    MachineState.evalOpcode, MachineState.evalScalar, pure, Except.pure]

theorem step_branch_not_taken (P : List Instruction) (p : Params) (profile : MachineProfile)
    (t : Tid) (O : Oracle) (s : MachineState) (predReg : Register) (target : Nat)
    (hs : s.status = .running)
    (hf : P[s.pc]? = some ⟨some ⟨predReg, false⟩, .scalar (.branch target)⟩)
    (hp : s.registers predReg = some (.predicate false)) :
    MachineState.tick P geometry (coord t) profile (memory p) O s = s.advance := by
  simp [MachineState.tick, hs, hf, MachineState.step, MachineState.predicate, hp]

theorem step_exit (P : List Instruction) (p : Params) (profile : MachineProfile)
    (t : Tid) (O : Oracle) (s : MachineState)
    (hs : s.status = .running) (hf : P[s.pc]? = some ⟨none, .scalar .exit⟩) :
    MachineState.tick P geometry (coord t) profile (memory p) O s =
      { s.advance with
        status := .exited
        events := s.events ++ [⟨.program ⟨thread t, s.instruction, 0, 0⟩, .threadExit⟩] } := by
  simp [MachineState.tick, hs, hf, MachineState.step, MachineState.evalOpcode,
    MachineState.evalScalar, MachineState.advance, thread, pure, Except.pure]

-- Async commit, wait, and CTA barrier steps
theorem step_async_commit_copy (P : List Instruction) (p : Params) (profile : MachineProfile)
    (t : Tid) (O : Oracle) (s : MachineState)
    (hs : s.status = .running)
    (hf : P[s.pc]? = some ⟨none, .asyncCommit .copy⟩) :
    MachineState.tick P geometry (coord t) profile (memory p) O s =
      (s.emitKinds geometry (coord t) [.asyncCommit .copy]).advance := by
  simp [MachineState.tick, hs, hf, MachineState.step, MachineState.evalOpcode]

theorem step_async_wait_copy_0 (P : List Instruction) (p : Params) (profile : MachineProfile)
    (t : Tid) (O : Oracle) (s : MachineState)
    (hs : s.status = .running)
    (hf : P[s.pc]? = some ⟨none, .asyncWait ⟨.copy, 0, .full⟩⟩) :
    MachineState.tick P geometry (coord t) profile (memory p) O s =
      (s.emitKinds geometry (coord t) [.asyncWait ⟨.copy, 0, .full⟩]).advance := by
  simp [MachineState.tick, hs, hf, MachineState.step, MachineState.evalOpcode]

theorem step_bar_sync_0 (P : List Instruction) (p : Params) (profile : MachineProfile)
    (t : Tid) (O : Oracle) (s : MachineState)
    (hs : s.status = .running)
    (hf : P[s.pc]? = some ⟨none, .barrier ⟨.sync, .immediate (.bits 32 0), none, true⟩⟩) :
    MachineState.tick P geometry (coord t) profile (memory p) O s =
      (s.emitKinds geometry (coord t)
        [.barrierArrive ⟨0, none, true⟩, .barrierReturn ⟨0, none, true⟩]).advance := by
  simp [MachineState.tick, hs, hf, MachineState.step, MachineState.evalOpcode,
    MachineState.evalBarrier, MachineState.operand, MachineState.bits,
    Option.mapM, bind, Except.bind, pure, Except.pure]

-- Memory load/store and cp.async step rules (forward & backward)
theorem step_ld_global_u32 (P : List Instruction) (p : Params) (profile : MachineProfile)
    (noWrap : ∀ buf, p.base buf + 16 ≤ 2 ^ 64)
    (aligned : ∀ buf, p.base buf % 4 = 0)
    (disjoint : ∀ first last, first ≠ last →
      p.base first + 16 ≤ p.base last ∨ p.base last + 16 ≤ p.base first)
    (t : Tid) (O : Oracle) (s : MachineState) (dst addrReg : Register)
    (buf : Buffer) (slot : Tid) (v : Word32)
    (hs : s.status = .running)
    (hf : P[s.pc]? = some ⟨none, .load ⟨.unsigned .w32, .global, ⟨.weak, none, .generic⟩, dst, ⟨.register addrReg, 0⟩⟩⟩)
    (haddr : s.registers addrReg = some (.bits 64 (BitVec.ofNat 64 (p.base buf + 4 * slot.val))))
    (ho : O s.query = .scalar (.bits 32 v)) :
    let op : MemoryOperation SymbolicByte :=
      ⟨.gpuThread (thread t), .load, ⟨.weak, none, .generic⟩,
        some (globalAccessU32 p buf slot (noWrap buf) v), none⟩
    MachineState.tick P geometry (coord t) profile (memory p) O s =
      ({ (s.emitMemory geometry (coord t) op).advance with query := s.query + 1 }).write dst (.bits 32 v) := by
  have ord := global_ordinary p t (BitVec.ofNat 64 (p.base buf + 4 * slot.val))
  have ha := globalBytes4_access_valid p noWrap aligned disjoint t buf slot (integerBytes 4 v)
  have he : encodeMemoryValue (.unsigned .w32) (.bits 32 v) = some ⟨4, by decide, integerBytes 4 v⟩ := rfl
  dsimp [thread] at ord ha
  simp only [MachineState.tick, hs, hf, MachineState.step, MachineState.evalOpcode]
  have hev : s.evalLoad geometry (coord t) (memory p) O
      ⟨.unsigned .w32, .global, ⟨.weak, none, .generic⟩, dst, ⟨.register addrReg, 0⟩⟩ =
      .ok (({ (s.emitMemory geometry (coord t)
        ⟨.gpuThread (thread t), .load, ⟨.weak, none, .generic⟩,
          some (globalAccessU32 p buf slot (noWrap buf) v), none⟩).advance
        with query := s.query + 1 }).write dst (.bits 32 v)) := by
    simp [MachineState.evalLoad, MachineState.memoryPointer, MachineState.pointerBits,
      MachineState.operand, haddr, MachineState.readLoadValue, MachineState.loadNextQuery,
      MachineState.inputNextQuery, ord, MachineState.readOracle, ho,
      MachineState.requireLoadType, MachineState.requireType, ScalarType.accepts,
      IntegerWidth.bits, he, ha, globalAccessU32,
      ordinaryMemorySemanticsIn, MemoryOperation.wellFormed, MemoryAttributes.wellFormed,
      pure, bind, Except.bind, Except.pure, Except.mapError, thread]
    exact MachineState.writeMemoryValue_of_noninteger16 _ (.unsigned .w32) _ _ rfl
  rw [hev]

theorem ld_global_u32_backward (p : Params)
    (noWrap : ∀ buf, p.base buf + 16 ≤ 2 ^ 64)
    (aligned : ∀ buf, p.base buf % 4 = 0)
    (disjoint : ∀ first last, first ≠ last →
      p.base first + 16 ≤ p.base last ∨ p.base last + 16 ≤ p.base first)
    (t : Tid) (O : Oracle) (s next : MachineState) (dst addrReg : Register)
    (buf : Buffer) (slot : Tid)
    (haddr : s.registers addrReg = some (.bits 64 (BitVec.ofNat 64 (p.base buf + 4 * slot.val))))
    (h : s.evalLoad geometry (coord t) (memory p) O
      ⟨.unsigned .w32, .global, ⟨.weak, none, .generic⟩, dst, ⟨.register addrReg, 0⟩⟩ = .ok next) :
    ∃ v : Word32,
      O s.query = .scalar (.bits 32 v) ∧
      next = ({ (s.emitMemory geometry (coord t)
        ⟨.gpuThread (thread t), .load, ⟨.weak, none, .generic⟩,
          some (globalAccessU32 p buf slot (noWrap buf) v), none⟩).advance
        with query := s.query + 1 }).write dst (.bits 32 v) := by
  have hp : s.memoryPointer geometry (coord t) ⟨.register addrReg, 0⟩ =
      .ok (BitVec.ofNat 64 (p.base buf + 4 * slot.val)) := by
    simp [MachineState.memoryPointer, MachineState.pointerBits, MachineState.operand, haddr,
      bind, Except.bind, pure, Except.pure]
  have ord := global_ordinary p t (BitVec.ofNat 64 (p.base buf + 4 * slot.val))
  dsimp [thread] at ord
  obtain ⟨raw, value, encoded, access, hraw, hsource, htype, henc, _, _, hacc, _, _, hnext⟩ :=
    MachineState.evalLoad_data_provenance s next geometry (coord t) (memory p) O _ h
  rw [hp] at hraw; injection hraw with hraw; subst hraw
  have ho_val : O s.query = .scalar value :=
    MachineState.readLoadValue_oracle_of_nonparam (memory p) (geometry.threadId (coord t)) O s.query
      .global (BitVec.ofNat 64 (p.base buf + 4 * slot.val)) (.unsigned .w32) value (by decide) ord hsource
  have hnq : s.loadNextQuery geometry (coord t) (memory p)
      ⟨.unsigned .w32, .global, ⟨.weak, none, .generic⟩, dst, ⟨.register addrReg, 0⟩⟩ = s.query + 1 := by
    unfold MachineState.loadNextQuery
    simp only [show AddressSpace.global ≠ .param by decide, ↓reduceIte, hp]
    simp [MachineState.inputNextQuery, ord]
  cases value with
  | bits w v =>
    have hw : w = 32 := by
      simp [MachineState.requireLoadType, MachineState.requireType, ScalarType.accepts,
        IntegerWidth.bits] at htype
      exact htype
    subst hw
    have henc' : encoded = ⟨4, by decide, integerBytes 4 v⟩ := by
      have he0 : encodeMemoryValue (.unsigned .w32) (.bits 32 v) = some ⟨4, by decide, integerBytes 4 v⟩ := rfl
      rw [he0] at henc; injection henc with h; exact h.symm
    subst henc'
    have ha := globalBytes4_access_valid p noWrap aligned disjoint t buf slot (integerBytes 4 v)
    dsimp [thread] at ha
    rw [ha] at hacc; injection hacc with hacc; subst hacc
    refine ⟨v, ho_val, ?_⟩
    rw [hnext, hnq]
    exact MachineState.writeMemoryValue_of_noninteger16 _ (.unsigned .w32) _ _ rfl
  | real _ _ | packedReal _ _ | predicate _ =>
    simp [MachineState.requireLoadType, MachineState.requireType, ScalarType.accepts] at htype
    cases htype

theorem step_st_shared_u32 (P : List Instruction) (p : Params) (profile : MachineProfile)
    (t : Tid) (O : Oracle) (s : MachineState) (valReg addrReg : Register)
    (slot : Tid) (v : Word32)
    (hs : s.status = .running)
    (hf : P[s.pc]? = some ⟨none, .store ⟨.unsigned .w32, .sharedCTA, ⟨.weak, none, .generic⟩, .register valReg, ⟨.register addrReg, 0⟩⟩⟩)
    (hv : s.registers valReg = some (.bits 32 v))
    (haddr : s.registers addrReg = some (.bits 32 (BitVec.ofNat 32 (4 * slot.val)))) :
    let op : MemoryOperation SymbolicByte :=
      ⟨.gpuThread (thread t), .store, ⟨.weak, none, .generic⟩,
        none, some (sharedAccessU32 slot v)⟩
    MachineState.tick P geometry (coord t) profile (memory p) O s =
      (s.emitMemory geometry (coord t) op).advance := by
  have hptr : s.memoryPointer geometry (coord t) ⟨.register addrReg, 0⟩ =
      .ok (BitVec.ofNat 64 (4 * slot.val)) := by
    simp [MachineState.memoryPointer, MachineState.pointerBits, MachineState.operand, haddr,
      bind, Except.bind, pure, Except.pure]
    have hlt : 4 * slot.val < 2 ^ 32 := by have := slot.isLt; omega
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    omega
  have ha := sharedBytes4_access_valid p t slot (integerBytes 4 v)
  have hparm := check_write_shared_ok p t (sharedAccessBytes4 slot (integerBytes 4 v)).footprint rfl
  dsimp [thread] at ha hparm
  simp only [MachineState.tick, hs, hf, MachineState.step, MachineState.evalOpcode]
  have hev : s.evalStore geometry (coord t) (memory p)
      ⟨.unsigned .w32, .sharedCTA, ⟨.weak, none, .generic⟩, .register valReg, ⟨.register addrReg, 0⟩⟩ =
      .ok ((s.emitMemory geometry (coord t)
        ⟨.gpuThread (thread t), .store, ⟨.weak, none, .generic⟩,
          none, some (sharedAccessU32 slot v)⟩).advance) := by
    have typed : MachineState.requireTransferType (.unsigned .w32) (.bits 32 v) = .ok (.bits 32 v) := rfl
    have enc : encodeMemoryValue (.unsigned .w32) (.bits 32 v) =
        some (⟨4, by decide, integerBytes 4 v⟩ : EncodedScalar) := rfl
    have hwr : ordinaryStoreWritable (sharedAccessBytes4 slot (integerBytes 4 v)).footprint.space = true := rfl
    simp only [MachineState.evalStore, hptr, bind, Except.bind, MachineState.operand, hv, typed, enc,
      sharedAccessU32]
    simp [ha, hwr, hparm, ordinaryMemorySemanticsIn, MemoryOperation.wellFormed,
      MemoryAttributes.wellFormed, pure, Except.pure, thread]
  rw [hev]

theorem step_ld_shared_u32 (P : List Instruction) (p : Params) (profile : MachineProfile)
    (t : Tid) (O : Oracle) (s : MachineState) (dst addrReg : Register)
    (slot : Tid) (v : Word32)
    (hs : s.status = .running)
    (hf : P[s.pc]? = some ⟨none, .load ⟨.unsigned .w32, .sharedCTA, ⟨.weak, none, .generic⟩, dst, ⟨.register addrReg, 0⟩⟩⟩)
    (haddr : s.registers addrReg = some (.bits 32 (BitVec.ofNat 32 (4 * slot.val))))
    (ho : O s.query = .scalar (.bits 32 v)) :
    let op : MemoryOperation SymbolicByte :=
      ⟨.gpuThread (thread t), .load, ⟨.weak, none, .generic⟩,
        some (sharedAccessU32 slot v), none⟩
    MachineState.tick P geometry (coord t) profile (memory p) O s =
      ({ (s.emitMemory geometry (coord t) op).advance with query := s.query + 1 }).write dst (.bits 32 v) := by
  have hptr : s.memoryPointer geometry (coord t) ⟨.register addrReg, 0#32⟩ =
      .ok (BitVec.ofNat 64 (4 * slot.val)) := by
    simp [MachineState.memoryPointer, MachineState.pointerBits, MachineState.operand, haddr,
      bind, Except.bind, pure, Except.pure]
    have hlt : 4 * slot.val < 2 ^ 32 := by have := slot.isLt; omega
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    omega
  have ord := shared_ordinary p t (BitVec.ofNat 64 (4 * slot.val))
  have ha := sharedBytes4_access_valid p t slot (integerBytes 4 v)
  have he : encodeMemoryValue (.unsigned .w32) (.bits 32 v) = some ⟨4, by decide, integerBytes 4 v⟩ := rfl
  dsimp [thread] at ord ha
  simp only [MachineState.tick, hs, hf, MachineState.step, MachineState.evalOpcode]
  have hev : s.evalLoad geometry (coord t) (memory p) O
      ⟨.unsigned .w32, .sharedCTA, ⟨.weak, none, .generic⟩, dst, ⟨.register addrReg, 0⟩⟩ =
      .ok (({ (s.emitMemory geometry (coord t)
        ⟨.gpuThread (thread t), .load, ⟨.weak, none, .generic⟩,
          some (sharedAccessU32 slot v), none⟩).advance
        with query := s.query + 1 }).write dst (.bits 32 v)) := by
    simp only [MachineState.evalLoad]
    simp [hptr, MachineState.readLoadValue, MachineState.loadNextQuery,
      MachineState.inputNextQuery, ord, MachineState.readOracle, ho,
      MachineState.requireLoadType, MachineState.requireType, ScalarType.accepts,
      IntegerWidth.bits, he, ha, sharedAccessU32,
      ordinaryMemorySemanticsIn, MemoryOperation.wellFormed, MemoryAttributes.wellFormed,
      pure, bind, Except.bind, Except.pure, Except.mapError, thread]
    exact MachineState.writeMemoryValue_of_noninteger16 _ (.unsigned .w32) _ _ rfl
  rw [hev]

theorem ld_shared_u32_backward (p : Params) (t : Tid) (O : Oracle) (s next : MachineState)
    (dst addrReg : Register) (slot : Tid)
    (haddr : s.registers addrReg = some (.bits 32 (BitVec.ofNat 32 (4 * slot.val))))
    (h : s.evalLoad geometry (coord t) (memory p) O
      ⟨.unsigned .w32, .sharedCTA, ⟨.weak, none, .generic⟩, dst, ⟨.register addrReg, 0⟩⟩ = .ok next) :
    ∃ v : Word32,
      O s.query = .scalar (.bits 32 v) ∧
      next = ({ (s.emitMemory geometry (coord t)
        ⟨.gpuThread (thread t), .load, ⟨.weak, none, .generic⟩,
          some (sharedAccessU32 slot v), none⟩).advance
        with query := s.query + 1 }).write dst (.bits 32 v) := by
  have hp : s.memoryPointer geometry (coord t) ⟨.register addrReg, 0⟩ =
      .ok (BitVec.ofNat 64 (4 * slot.val)) := by
    simp [MachineState.memoryPointer, MachineState.pointerBits, MachineState.operand, haddr,
      bind, Except.bind, pure, Except.pure]
    have hlt : 4 * slot.val < 2 ^ 32 := by have := slot.isLt; omega
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    omega
  have ord := shared_ordinary p t (BitVec.ofNat 64 (4 * slot.val))
  dsimp [thread] at ord
  obtain ⟨raw, value, encoded, access, hraw, hsource, htype, henc, _, _, hacc, _, _, hnext⟩ :=
    MachineState.evalLoad_data_provenance s next geometry (coord t) (memory p) O _ h
  rw [hp] at hraw; injection hraw with hraw; subst hraw
  have ho_val : O s.query = .scalar value :=
    MachineState.readLoadValue_oracle_of_nonparam (memory p) (geometry.threadId (coord t)) O s.query
      .sharedCTA (BitVec.ofNat 64 (4 * slot.val)) (.unsigned .w32) value (by decide) ord hsource
  have hnq : s.loadNextQuery geometry (coord t) (memory p)
      ⟨.unsigned .w32, .sharedCTA, ⟨.weak, none, .generic⟩, dst, ⟨.register addrReg, 0⟩⟩ = s.query + 1 := by
    unfold MachineState.loadNextQuery
    simp only [show AddressSpace.sharedCTA ≠ .param by decide, ↓reduceIte, hp]
    simp [MachineState.inputNextQuery, ord]
  cases value with
  | bits w v =>
    have hw : w = 32 := by
      simp [MachineState.requireLoadType, MachineState.requireType, ScalarType.accepts,
        IntegerWidth.bits] at htype
      exact htype
    subst hw
    have henc' : encoded = ⟨4, by decide, integerBytes 4 v⟩ := by
      have he0 : encodeMemoryValue (.unsigned .w32) (.bits 32 v) = some ⟨4, by decide, integerBytes 4 v⟩ := rfl
      rw [he0] at henc; injection henc with h; exact h.symm
    subst henc'
    have ha := sharedBytes4_access_valid p t slot (integerBytes 4 v)
    dsimp [thread] at ha
    rw [ha] at hacc; injection hacc with hacc; subst hacc
    refine ⟨v, ho_val, ?_⟩
    rw [hnext, hnq]
    exact MachineState.writeMemoryValue_of_noninteger16 _ (.unsigned .w32) _ _ rfl
  | real _ _ | packedReal _ _ | predicate _ =>
    simp [MachineState.requireLoadType, MachineState.requireType, ScalarType.accepts] at htype
    cases htype

theorem step_st_global_u32 (P : List Instruction) (p : Params) (profile : MachineProfile)
    (noWrap : ∀ buf, p.base buf + 16 ≤ 2 ^ 64)
    (aligned : ∀ buf, p.base buf % 4 = 0)
    (disjoint : ∀ first last, first ≠ last →
      p.base first + 16 ≤ p.base last ∨ p.base last + 16 ≤ p.base first)
    (t : Tid) (O : Oracle) (s : MachineState) (valReg addrReg : Register)
    (buf : Buffer) (slot : Tid) (v : Word32)
    (hs : s.status = .running)
    (hf : P[s.pc]? = some ⟨none, .store ⟨.unsigned .w32, .global, ⟨.weak, none, .generic⟩, .register valReg, ⟨.register addrReg, 0⟩⟩⟩)
    (hv : s.registers valReg = some (.bits 32 v))
    (haddr : s.registers addrReg = some (.bits 64 (BitVec.ofNat 64 (p.base buf + 4 * slot.val)))) :
    let op : MemoryOperation SymbolicByte :=
      ⟨.gpuThread (thread t), .store, ⟨.weak, none, .generic⟩,
        none, some (globalAccessU32 p buf slot (noWrap buf) v)⟩
    MachineState.tick P geometry (coord t) profile (memory p) O s =
      (s.emitMemory geometry (coord t) op).advance := by
  have ha := globalBytes4_access_valid p noWrap aligned disjoint t buf slot (integerBytes 4 v)
  have hparm := check_write_global_ok p t buf slot (noWrap buf) (integerBytes 4 v)
  dsimp [thread] at ha hparm
  simp only [MachineState.tick, hs, hf, MachineState.step, MachineState.evalOpcode]
  have hev : s.evalStore geometry (coord t) (memory p)
      ⟨.unsigned .w32, .global, ⟨.weak, none, .generic⟩, .register valReg, ⟨.register addrReg, 0⟩⟩ =
      .ok ((s.emitMemory geometry (coord t)
        ⟨.gpuThread (thread t), .store, ⟨.weak, none, .generic⟩,
          none, some (globalAccessU32 p buf slot (noWrap buf) v)⟩).advance) := by
    have typed : MachineState.requireTransferType (.unsigned .w32) (.bits 32 v) = .ok (.bits 32 v) := rfl
    have enc : encodeMemoryValue (.unsigned .w32) (.bits 32 v) =
        some (⟨4, by decide, integerBytes 4 v⟩ : EncodedScalar) := rfl
    have hptr : s.memoryPointer geometry (coord t) ⟨.register addrReg, 0⟩ =
        .ok (BitVec.ofNat 64 (p.base buf + 4 * slot.val)) := by
      simp [MachineState.memoryPointer, MachineState.pointerBits, MachineState.operand, haddr,
        bind, Except.bind, pure, Except.pure]
    have hwr : ordinaryStoreWritable (globalAccessBytes4 p buf slot (noWrap buf) (integerBytes 4 v)).footprint.space = true := rfl
    simp only [MachineState.evalStore, hptr, bind, Except.bind, MachineState.operand, hv, typed, enc,
      globalAccessU32]
    simp [ha, hwr, hparm, ordinaryMemorySemanticsIn, MemoryOperation.wellFormed,
      MemoryAttributes.wellFormed, pure, Except.pure, thread]
  rw [hev]

theorem step_cp_async_b4 (P : List Instruction) (p : Params) (profile : MachineProfile)
    (noWrap : ∀ buf, p.base buf + 16 ≤ 2 ^ 64)
    (aligned : ∀ buf, p.base buf % 4 = 0)
    (disjoint : ∀ first last, first ≠ last →
      p.base first + 16 ≤ p.base last ∨ p.base last + 16 ≤ p.base first)
    (t : Tid) (O : Oracle) (s : MachineState) (srcReg dstReg : Register)
    (buf : Buffer) (slot : Tid) (bs : Fin 4 → SymbolicByte)
    (hs : s.status = .running)
    (hf : P[s.pc]? = some ⟨none, .cpAsync ⟨.b4, .all, ⟨.register srcReg, 0⟩, ⟨.register dstReg, 0⟩, .full⟩⟩)
    (hsrc : s.registers srcReg = some (.bits 64 (BitVec.ofNat 64 (p.base buf + 4 * slot.val))))
    (hdst : s.registers dstReg = some (.bits 32 (BitVec.ofNat 32 (4 * slot.val))))
    (ho : O s.query = .bytes 4 bs) :
    MachineState.tick P geometry (coord t) profile (memory p) O s =
      ({ s with
        query := s.query + 1
        events := s.events ++
          cpAsyncEvents (thread t) s.instruction
            (some (globalAccessBytes4 p buf slot (noWrap buf) bs))
            (sharedAccessBytes4 slot bs) }).advance := by
  have hsp : s.memoryPointer geometry (coord t) ⟨.register srcReg, 0⟩ =
      .ok (BitVec.ofNat 64 (p.base buf + 4 * slot.val)) := by
    simp [MachineState.memoryPointer, MachineState.pointerBits, MachineState.operand, hsrc,
      bind, Except.bind, pure, Except.pure]
  have hdp : s.memoryPointer geometry (coord t) ⟨.register dstReg, 0⟩ =
      .ok (BitVec.ofNat 64 (4 * slot.val)) := by
    simp [MachineState.memoryPointer, MachineState.pointerBits, MachineState.operand, hdst,
      bind, Except.bind, pure, Except.pure]
    have hlt : 4 * slot.val < 2 ^ 32 := by have := slot.isLt; omega
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega
  have hord := global_ordinary p t (BitVec.ofNat 64 (p.base buf + 4 * slot.val))
  have hread := globalBytes4_access_valid p noWrap aligned disjoint t buf slot bs
  have hwrite := sharedBytes4_access_valid p t slot bs
  dsimp [thread] at hord hread hwrite
  have hwrite' : MachineState.makeMemoryAccess (memory p) (geometry.threadId (coord t)) .sharedCTA
      (BitVec.ofNat 64 (4 * slot.val))
      ⟨CopySize.b4.bytes, CopySize.b4.positive, paddedBytes bs CopySize.b4.bytes⟩ CopySize.b4.bytes =
      .ok (sharedAccessBytes4 slot bs) := by
    change MachineState.makeMemoryAccess (memory p) (geometry.threadId (coord t)) .sharedCTA
      (BitVec.ofNat 64 (4 * slot.val)) ⟨4, by decide, paddedBytes bs 4⟩ 4 =
      .ok (sharedAccessBytes4 slot bs)
    rw [paddedBytes_four]; exact hwrite
  have hev := MachineState.evalCpAsync_nonempty s geometry (coord t) (memory p) O
    ⟨.b4, .all, ⟨.register srcReg, 0⟩, ⟨.register dstReg, 0⟩, .full⟩
    (BitVec.ofNat 64 (p.base buf + 4 * slot.val)) (BitVec.ofNat 64 (4 * slot.val))
    4 (by decide) ⟨4, by decide, bs⟩
    (globalAccessBytes4 p buf slot (noWrap buf) bs)
    (sharedAccessBytes4 slot bs)
    rfl hsp hdp rfl (Nat.le_refl 4) hord
    (by simp [MachineState.readOracleBytes, ho])
    hread hwrite'
  simp only [MachineState.tick, hs, hf, MachineState.step, MachineState.evalOpcode, hev, thread]

theorem cp_async_b4_backward (p : Params)
    (noWrap : ∀ buf, p.base buf + 16 ≤ 2 ^ 64)
    (aligned : ∀ buf, p.base buf % 4 = 0)
    (disjoint : ∀ first last, first ≠ last →
      p.base first + 16 ≤ p.base last ∨ p.base last + 16 ≤ p.base first)
    (t : Tid) (O : Oracle) (s next : MachineState) (srcReg dstReg : Register)
    (buf : Buffer) (slot : Tid)
    (hsrc : s.registers srcReg = some (.bits 64 (BitVec.ofNat 64 (p.base buf + 4 * slot.val))))
    (hdst : s.registers dstReg = some (.bits 32 (BitVec.ofNat 32 (4 * slot.val))))
    (h : s.evalCpAsync geometry (coord t) (memory p) O
      ⟨.b4, .all, ⟨.register srcReg, 0⟩, ⟨.register dstReg, 0⟩, .full⟩ = .ok next) :
    ∃ bs : Fin 4 → SymbolicByte,
      O s.query = .bytes 4 bs ∧
      next = ({ s with
        query := s.query + 1
        events := s.events ++
          cpAsyncEvents (thread t) s.instruction
            (some (globalAccessBytes4 p buf slot (noWrap buf) bs))
            (sharedAccessBytes4 slot bs) }).advance := by
  have hsp : s.memoryPointer geometry (coord t) ⟨.register srcReg, 0⟩ =
      .ok (BitVec.ofNat 64 (p.base buf + 4 * slot.val)) := by
    simp [MachineState.memoryPointer, MachineState.pointerBits, MachineState.operand, hsrc,
      bind, Except.bind, pure, Except.pure]
  have hdp : s.memoryPointer geometry (coord t) ⟨.register dstReg, 0⟩ =
      .ok (BitVec.ofNat 64 (4 * slot.val)) := by
    simp [MachineState.memoryPointer, MachineState.pointerBits, MachineState.operand, hdst,
      bind, Except.bind, pure, Except.pure]
    have hlt : 4 * slot.val < 2 ^ 32 := by have := slot.isLt; omega
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega
  obtain ⟨source, destination, count, read, write, query, hs0, hd0, hc0, _, hdata, _, _, _, _, _, _⟩ :=
    MachineState.evalCpAsync_inputs_and_data_provenance s next geometry (coord t) (memory p) O _ h
  rw [hsp] at hs0; injection hs0 with hs0; subst hs0
  rw [hdp] at hd0; injection hd0 with hd0; subst hd0
  have hc4 : count = 4 := by
    simp [MachineState.cpAsyncSourceCount, CopySize.bytes, pure, Except.pure] at hc0
    exact hc0.symm
  subst hc4
  rcases hdata with ⟨hzero, _⟩ | ⟨_, payload, _, hrmb, _, _, _, _⟩
  · omega
  · have hord := global_ordinary p t (BitVec.ofNat 64 (p.base buf + 4 * slot.val))
    dsimp [thread] at hord
    rw [MachineState.readMemoryBytes_ordinary (memory p) (geometry.threadId (coord t)) O s.query
      .global (BitVec.ofNat 64 (p.base buf + 4 * slot.val)) 4 (by decide) hord] at hrmb
    unfold MachineState.readOracleBytes at hrmb
    cases hq : O s.query with
    | scalar _ | tensorMap2D _ | permutation _ => simp [hq, Except.map] at hrmb
    | bytes n bs =>
      by_cases hn : n = 4
      · subst hn
        have hread := globalBytes4_access_valid p noWrap aligned disjoint t buf slot bs
        have hwrite := sharedBytes4_access_valid p t slot bs
        dsimp [thread] at hread hwrite
        have hwrite' : MachineState.makeMemoryAccess (memory p) (geometry.threadId (coord t)) .sharedCTA
            (BitVec.ofNat 64 (4 * slot.val))
            ⟨CopySize.b4.bytes, CopySize.b4.positive, paddedBytes bs CopySize.b4.bytes⟩ CopySize.b4.bytes =
            .ok (sharedAccessBytes4 slot bs) := by
          change MachineState.makeMemoryAccess (memory p) (geometry.threadId (coord t)) .sharedCTA
            (BitVec.ofNat 64 (4 * slot.val)) ⟨4, by decide, paddedBytes bs 4⟩ 4 =
            .ok (sharedAccessBytes4 slot bs)
          rw [paddedBytes_four]; exact hwrite
        have hev := MachineState.evalCpAsync_nonempty s geometry (coord t) (memory p) O
          ⟨.b4, .all, ⟨.register srcReg, 0⟩, ⟨.register dstReg, 0⟩, .full⟩
          (BitVec.ofNat 64 (p.base buf + 4 * slot.val)) (BitVec.ofNat 64 (4 * slot.val))
          4 (by decide) ⟨4, by decide, bs⟩
          (globalAccessBytes4 p buf slot (noWrap buf) bs)
          (sharedAccessBytes4 slot bs)
          rfl hsp hdp rfl (Nat.le_refl 4) hord
          (by simp [MachineState.readOracleBytes, hq])
          hread hwrite'
        rw [hev] at h; injection h with h
        exact ⟨bs, rfl, h.symm⟩
      · simp [hq, hn, Except.map] at hrmb

end Cutlass.Bug0001CpAsyncScale
