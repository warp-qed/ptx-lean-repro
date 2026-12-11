import Common.Proof.Values.Integer16FrameRules
import Common.Proof.Execution.Memory.LoadSourceRules
import Common.Proof.Execution.Trace.RunRules
import cutlass.Bug0024RmsNormOffset.SourceProof

namespace Cutlass.Bug0024RmsNormOffset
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

def paramAccess64 (off : Nat) (hoff : off + 8 ≤ 24) (v : BitVec 64) : MemoryAccess SymbolicByte :=
  ⟨⟨.kernelParam 0 0, BitVec.ofNat 64 off, 8, by decide, by
    have : off < 2^64 := by omega
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt this]; omega⟩, integerBytes 8 v⟩

def paramAccess32 (off : Nat) (hoff : off + 4 ≤ 24) (v : BitVec 32) : MemoryAccess SymbolicByte :=
  ⟨⟨.kernelParam 0 0, BitVec.ofNat 64 off, 4, by decide, by
    have : off < 2^64 := by omega
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt this]; omega⟩, integerBytes 4 v⟩

noncomputable def globalAccessF32 (p : Params) (buf : Buffer) (l : Lane) (hb : p.base buf + 8 ≤ 2^64) (v : ℝ) :
    MemoryAccess SymbolicByte :=
  ⟨⟨.global 0, BitVec.ofNat 64 (p.base buf + 4 * l.val), 4, by decide, by
    have hl := l.isLt
    have hlt : p.base buf + 4 * l.val < 2^64 := by omega
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]; omega⟩, realBytes .f32 v⟩

theorem param64_byte_resolves (p : Params) (off : Nat) (hoff : off + 8 ≤ 24) (v : BitVec 64) (i : Fin 8) :
    (memory p).layout ((paramAccess64 off hoff v).footprint.byteAt i) = some ⟨4, off + i.val⟩ := by
  have hi : i.val < 8 := i.isLt
  simp [memory, paramAccess64, Footprint.byteAt, BitVec.toNat_ofNat]
  omega

theorem param32_byte_resolves (p : Params) (off : Nat) (hoff : off + 4 ≤ 24) (v : BitVec 32) (i : Fin 4) :
    (memory p).layout ((paramAccess32 off hoff v).footprint.byteAt i) = some ⟨4, off + i.val⟩ := by
  have hi : i.val < 4 := i.isLt
  simp [memory, paramAccess32, Footprint.byteAt, BitVec.toNat_ofNat]
  omega

private theorem thread_launch (b : Cta) (l : Lane) : (thread b l).cta.cluster.device = 0 ∧
    (thread b l).cta.cluster.grid = 0 := by
  fin_cases b <;> fin_cases l <;> decide

theorem param64_access_valid (p : Params) (b : Cta) (l : Lane)
    (off : Nat) (hoff : off + 8 ≤ 24) (halign : off % 8 = 0) (v : BitVec 64) :
    MachineState.makeMemoryAccess (memory p) (thread b l) .param (BitVec.ofNat 64 off)
      ⟨8, by decide, integerBytes 8 v⟩ 8 = .ok (paramAccess64 off hoff v) := by
  have htl := thread_launch b l
  have hoff_nat : (BitVec.ofNat 64 off).toNat = off := by
    simp only [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  apply MachineState.makeMemoryAccess_of_valid (hinput := rfl) (memory p) (thread b l) .param
    (BitVec.ofNat 64 off) _ 8 ⟨.kernelParam 0 0, BitVec.ofNat 64 off⟩
  · simp [memory, AddressModel.resolve, AddressModel.directTarget, AddressWidths.forSpace,
      truncate64, htl.1, htl.2]
  · decide
  · simpa [hoff_nat] using halign
  · simpa [hoff_nat] using halign
  · intro i
    have hi : i.val < 8 := i.isLt
    simp [memory, AddressModel.resolve, AddressModel.directTarget, AddressWidths.forSpace,
      truncate64, htl.1, htl.2, Footprint.byteAt, BitVec.add_def, hoff_nat]
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_ofNat]; omega
  · intro i
    change ((memory p).layout ((paramAccess64 off hoff v).footprint.byteAt i)).isSome = true
    rw [param64_byte_resolves p off hoff v i]; rfl

theorem param32_access_valid (p : Params) (b : Cta) (l : Lane)
    (off : Nat) (hoff : off + 4 ≤ 24) (halign : off % 4 = 0) (v : BitVec 32) :
    MachineState.makeMemoryAccess (memory p) (thread b l) .param (BitVec.ofNat 64 off)
      ⟨4, by decide, integerBytes 4 v⟩ 4 = .ok (paramAccess32 off hoff v) := by
  have htl := thread_launch b l
  have hoff_nat : (BitVec.ofNat 64 off).toNat = off := by
    simp only [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  apply MachineState.makeMemoryAccess_of_valid (hinput := rfl) (memory p) (thread b l) .param
    (BitVec.ofNat 64 off) _ 4 ⟨.kernelParam 0 0, BitVec.ofNat 64 off⟩
  · simp [memory, AddressModel.resolve, AddressModel.directTarget, AddressWidths.forSpace,
      truncate64, htl.1, htl.2]
  · decide
  · simpa [hoff_nat] using halign
  · simpa [hoff_nat] using halign
  · intro i
    have hi : i.val < 4 := i.isLt
    simp [memory, AddressModel.resolve, AddressModel.directTarget, AddressWidths.forSpace,
      truncate64, htl.1, htl.2, Footprint.byteAt, BitVec.add_def, hoff_nat]
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_ofNat]; omega
  · intro i
    change ((memory p).layout ((paramAccess32 off hoff v).footprint.byteAt i)).isSome = true
    rw [param32_byte_resolves p off hoff v i]; rfl

private theorem direct_param_source_xPtr (p : Params) (b : Cta) (l : Lane) (O : Oracle) (q : Nat) :
    MachineState.readLoadValue (memory p) (thread b l) O q .param 0 (.unsigned .w64) =
      .ok (.bits 64 (BitVec.ofNat 64 p.xPtr)) := by
  have htl := thread_launch b l
  have hres : (memory p).addressing.resolve (thread b l) .param 0 = some ⟨.kernelParam 0 0, 0⟩ := by
    simp [memory, AddressModel.resolve, AddressModel.directTarget, AddressWidths.forSpace,
      truncate64, htl.1, htl.2]
  have hbytes : EntryParameters.readBytes (memory p).entryParameters ⟨.kernelParam 0 0, 0⟩ 8 (by decide) =
      some ⟨8, by decide, integerBytes 8 (BitVec.ofNat 64 p.xPtr)⟩ :=
    EntryParameters.readBytes_of_image (memory p).entryParameters ⟨.kernelParam 0 0, 0⟩
      ⟨8, by decide, integerBytes 8 (BitVec.ofNat 64 p.xPtr)⟩ (by simp)
      (fun i => by fin_cases i <;> simp [memory, EntryParameters.imageOfBytes, parameterByte, geometry])
  have hdec : EntryParameters.decodePayload (.unsigned .w64) ⟨8, by decide, integerBytes 8 (BitVec.ofNat 64 p.xPtr)⟩ =
      some (.bits 64 (BitVec.ofNat 64 p.xPtr)) :=
    EntryParameters.decodePayload_unsigned .w64 (BitVec.ofNat 64 p.xPtr)
  have hval : EntryParameters.readValue (memory p).entryParameters ⟨.kernelParam 0 0, 0⟩ (.unsigned .w64) =
      some (.bits 64 (BitVec.ofNat 64 p.xPtr), ⟨8, by decide, integerBytes 8 (BitVec.ofNat 64 p.xPtr)⟩) := by
    unfold EntryParameters.readValue
    change (EntryParameters.readBytes (memory p).entryParameters ⟨.kernelParam 0 0, 0⟩ 8 (by decide) >>= fun payload =>
      EntryParameters.decodePayload (.unsigned .w64) payload >>= fun value => some (value, payload)) = _
    rw [hbytes]; dsimp only [bind, Option.bind]; rw [hdec]
  simp only [MachineState.readLoadValue, ↓reduceIte, hres, bind, Except.bind, pure, Except.pure]
  change (match EntryParameters.readValue (memory p).entryParameters ⟨.kernelParam 0 0, 0⟩ (.unsigned .w64) with
    | some (value, _) => Except.ok value
    | none => Except.error (MachineFault.memory "missing or malformed kernel launch parameter")) = _
  rw [hval]

private theorem direct_param_source_outPtr (p : Params) (b : Cta) (l : Lane) (O : Oracle) (q : Nat) :
    MachineState.readLoadValue (memory p) (thread b l) O q .param 8 (.unsigned .w64) =
      .ok (.bits 64 (BitVec.ofNat 64 p.outPtr)) := by
  have htl := thread_launch b l
  have hres : (memory p).addressing.resolve (thread b l) .param 8 = some ⟨.kernelParam 0 0, 8⟩ := by
    simp [memory, AddressModel.resolve, AddressModel.directTarget, AddressWidths.forSpace,
      truncate64, htl.1, htl.2]
  have hbytes : EntryParameters.readBytes (memory p).entryParameters ⟨.kernelParam 0 0, 8⟩ 8 (by decide) =
      some ⟨8, by decide, integerBytes 8 (BitVec.ofNat 64 p.outPtr)⟩ :=
    EntryParameters.readBytes_of_image (memory p).entryParameters ⟨.kernelParam 0 0, 8⟩
      ⟨8, by decide, integerBytes 8 (BitVec.ofNat 64 p.outPtr)⟩ (by simp)
      (fun i => by fin_cases i <;> simp [memory, EntryParameters.imageOfBytes, parameterByte, geometry])
  have hdec : EntryParameters.decodePayload (.unsigned .w64) ⟨8, by decide, integerBytes 8 (BitVec.ofNat 64 p.outPtr)⟩ =
      some (.bits 64 (BitVec.ofNat 64 p.outPtr)) :=
    EntryParameters.decodePayload_unsigned .w64 (BitVec.ofNat 64 p.outPtr)
  have hval : EntryParameters.readValue (memory p).entryParameters ⟨.kernelParam 0 0, 8⟩ (.unsigned .w64) =
      some (.bits 64 (BitVec.ofNat 64 p.outPtr), ⟨8, by decide, integerBytes 8 (BitVec.ofNat 64 p.outPtr)⟩) := by
    unfold EntryParameters.readValue
    change (EntryParameters.readBytes (memory p).entryParameters ⟨.kernelParam 0 0, 8⟩ 8 (by decide) >>= fun payload =>
      EntryParameters.decodePayload (.unsigned .w64) payload >>= fun value => some (value, payload)) = _
    rw [hbytes]; dsimp only [bind, Option.bind]; rw [hdec]
  simp only [MachineState.readLoadValue, ↓reduceIte, hres, bind, Except.bind, pure, Except.pure]
  change (match EntryParameters.readValue (memory p).entryParameters ⟨.kernelParam 0 0, 8⟩ (.unsigned .w64) with
    | some (value, _) => Except.ok value
    | none => Except.error (MachineFault.memory "missing or malformed kernel launch parameter")) = _
  rw [hval]

private theorem direct_param_source_rows (p : Params) (b : Cta) (l : Lane) (O : Oracle) (q : Nat) :
    MachineState.readLoadValue (memory p) (thread b l) O q .param 16 (.unsigned .w32) =
      .ok (.bits 32 p.rowsPerBlock) := by
  have htl := thread_launch b l
  have hres : (memory p).addressing.resolve (thread b l) .param 16 = some ⟨.kernelParam 0 0, 16⟩ := by
    simp [memory, AddressModel.resolve, AddressModel.directTarget, AddressWidths.forSpace,
      truncate64, htl.1, htl.2]
  have hbytes : EntryParameters.readBytes (memory p).entryParameters ⟨.kernelParam 0 0, 16⟩ 4 (by decide) =
      some ⟨4, by decide, integerBytes 4 p.rowsPerBlock⟩ :=
    EntryParameters.readBytes_of_image (memory p).entryParameters ⟨.kernelParam 0 0, 16⟩
      ⟨4, by decide, integerBytes 4 p.rowsPerBlock⟩ (by simp)
      (fun i => by fin_cases i <;> simp [memory, EntryParameters.imageOfBytes, parameterByte, geometry])
  have hdec : EntryParameters.decodePayload (.unsigned .w32) ⟨4, by decide, integerBytes 4 p.rowsPerBlock⟩ =
      some (.bits 32 p.rowsPerBlock) :=
    EntryParameters.decodePayload_unsigned .w32 p.rowsPerBlock
  have hval : EntryParameters.readValue (memory p).entryParameters ⟨.kernelParam 0 0, 16⟩ (.unsigned .w32) =
      some (.bits 32 p.rowsPerBlock, ⟨4, by decide, integerBytes 4 p.rowsPerBlock⟩) := by
    unfold EntryParameters.readValue
    change (EntryParameters.readBytes (memory p).entryParameters ⟨.kernelParam 0 0, 16⟩ 4 (by decide) >>= fun payload =>
      EntryParameters.decodePayload (.unsigned .w32) payload >>= fun value => some (value, payload)) = _
    rw [hbytes]; dsimp only [bind, Option.bind]; rw [hdec]
  simp only [MachineState.readLoadValue, ↓reduceIte, hres, bind, Except.bind, pure, Except.pure]
  change (match EntryParameters.readValue (memory p).entryParameters ⟨.kernelParam 0 0, 16⟩ (.unsigned .w32) with
    | some (value, _) => Except.ok value
    | none => Except.error (MachineFault.memory "missing or malformed kernel launch parameter")) = _
  rw [hval]

private theorem direct_param_source_N (p : Params) (b : Cta) (l : Lane) (O : Oracle) (q : Nat) :
    MachineState.readLoadValue (memory p) (thread b l) O q .param 20 (.unsigned .w32) =
      .ok (.bits 32 p.N) := by
  have htl := thread_launch b l
  have hres : (memory p).addressing.resolve (thread b l) .param 20 = some ⟨.kernelParam 0 0, 20⟩ := by
    simp [memory, AddressModel.resolve, AddressModel.directTarget, AddressWidths.forSpace,
      truncate64, htl.1, htl.2]
  have hbytes : EntryParameters.readBytes (memory p).entryParameters ⟨.kernelParam 0 0, 20⟩ 4 (by decide) =
      some ⟨4, by decide, integerBytes 4 p.N⟩ :=
    EntryParameters.readBytes_of_image (memory p).entryParameters ⟨.kernelParam 0 0, 20⟩
      ⟨4, by decide, integerBytes 4 p.N⟩ (by simp)
      (fun i => by fin_cases i <;> simp [memory, EntryParameters.imageOfBytes, parameterByte, geometry])
  have hdec : EntryParameters.decodePayload (.unsigned .w32) ⟨4, by decide, integerBytes 4 p.N⟩ =
      some (.bits 32 p.N) :=
    EntryParameters.decodePayload_unsigned .w32 p.N
  have hval : EntryParameters.readValue (memory p).entryParameters ⟨.kernelParam 0 0, 20⟩ (.unsigned .w32) =
      some (.bits 32 p.N, ⟨4, by decide, integerBytes 4 p.N⟩) := by
    unfold EntryParameters.readValue
    change (EntryParameters.readBytes (memory p).entryParameters ⟨.kernelParam 0 0, 20⟩ 4 (by decide) >>= fun payload =>
      EntryParameters.decodePayload (.unsigned .w32) payload >>= fun value => some (value, payload)) = _
    rw [hbytes]; dsimp only [bind, Option.bind]; rw [hdec]
  simp only [MachineState.readLoadValue, ↓reduceIte, hres, bind, Except.bind, pure, Except.pure]
  change (match EntryParameters.readValue (memory p).entryParameters ⟨.kernelParam 0 0, 20⟩ (.unsigned .w32) with
    | some (value, _) => Except.ok value
    | none => Except.error (MachineFault.memory "missing or malformed kernel launch parameter")) = _
  rw [hval]

theorem step_param_load_xPtr (P : List Instruction) (p : Params) (profile : MachineProfile)
    (b : Cta) (l : Lane) (O : Oracle) (s : MachineState) (dst : Register)
    (hs : s.status = .running)
    (hf : P[s.pc]? = some ⟨none, .load ⟨.unsigned .w64, .param, ⟨.weak, none, .generic⟩, dst,
      ⟨.immediate (.bits 64 0), 0⟩⟩⟩) :
    let op : MemoryOperation SymbolicByte :=
      ⟨.gpuThread (thread b l), .load, ⟨.weak, none, .generic⟩,
        some (paramAccess64 0 (by decide) (BitVec.ofNat 64 p.xPtr)), none⟩
    MachineState.tick P geometry (coord b l) profile (memory p) O s =
      ((s.emitMemory geometry (coord b l) op).advance).write dst (.bits 64 (BitVec.ofNat 64 p.xPtr)) := by
  have he : encodeMemoryValue (.unsigned .w64) (.bits 64 (BitVec.ofNat 64 p.xPtr)) =
      some ⟨8, by decide, integerBytes 8 (BitVec.ofNat 64 p.xPtr)⟩ := rfl
  have ha := param64_access_valid p b l 0 (by decide) (by decide) (BitVec.ofNat 64 p.xPtr)
  have hsrc := direct_param_source_xPtr p b l O s.query
  dsimp [thread] at ha hsrc
  simp only [MachineState.tick, hs, hf, MachineState.step, MachineState.evalOpcode]
  have hev : s.evalLoad geometry (coord b l) (memory p) O
      ⟨.unsigned .w64, .param, ⟨.weak, none, .generic⟩, dst, ⟨.immediate (.bits 64 0), 0⟩⟩ =
      .ok (((s.emitMemory geometry (coord b l)
        ⟨.gpuThread (thread b l), .load, ⟨.weak, none, .generic⟩,
          some (paramAccess64 0 (by decide) (BitVec.ofNat 64 p.xPtr)), none⟩).advance).write
        dst (.bits 64 (BitVec.ofNat 64 p.xPtr))) := by
    simp [MachineState.evalLoad, MachineState.memoryPointer, MachineState.pointerBits,
      MachineState.operand, hsrc, he, ordinaryMemorySemanticsIn,
      MemoryOperation.wellFormed, MemoryAttributes.wellFormed, ha,
      MachineState.loadNextQuery, MachineState.emitMemory, MachineState.write,
      pure, bind, Except.bind, Except.pure, thread, MachineState.advance]
    exact MachineState.writeMemoryValue_of_noninteger16 _ (.unsigned .w64) _ _ rfl
  rw [hev]

theorem step_param_load_outPtr (P : List Instruction) (p : Params) (profile : MachineProfile)
    (b : Cta) (l : Lane) (O : Oracle) (s : MachineState) (dst : Register)
    (hs : s.status = .running)
    (hf : P[s.pc]? = some ⟨none, .load ⟨.unsigned .w64, .param, ⟨.weak, none, .generic⟩, dst,
      ⟨.immediate (.bits 64 8), 0⟩⟩⟩) :
    let op : MemoryOperation SymbolicByte :=
      ⟨.gpuThread (thread b l), .load, ⟨.weak, none, .generic⟩,
        some (paramAccess64 8 (by decide) (BitVec.ofNat 64 p.outPtr)), none⟩
    MachineState.tick P geometry (coord b l) profile (memory p) O s =
      ((s.emitMemory geometry (coord b l) op).advance).write dst (.bits 64 (BitVec.ofNat 64 p.outPtr)) := by
  have he : encodeMemoryValue (.unsigned .w64) (.bits 64 (BitVec.ofNat 64 p.outPtr)) =
      some ⟨8, by decide, integerBytes 8 (BitVec.ofNat 64 p.outPtr)⟩ := rfl
  have ha := param64_access_valid p b l 8 (by decide) (by decide) (BitVec.ofNat 64 p.outPtr)
  have hsrc := direct_param_source_outPtr p b l O s.query
  dsimp [thread] at ha hsrc
  simp only [MachineState.tick, hs, hf, MachineState.step, MachineState.evalOpcode]
  have hev : s.evalLoad geometry (coord b l) (memory p) O
      ⟨.unsigned .w64, .param, ⟨.weak, none, .generic⟩, dst, ⟨.immediate (.bits 64 8), 0⟩⟩ =
      .ok (((s.emitMemory geometry (coord b l)
        ⟨.gpuThread (thread b l), .load, ⟨.weak, none, .generic⟩,
          some (paramAccess64 8 (by decide) (BitVec.ofNat 64 p.outPtr)), none⟩).advance).write
        dst (.bits 64 (BitVec.ofNat 64 p.outPtr))) := by
    simp [MachineState.evalLoad, MachineState.memoryPointer, MachineState.pointerBits,
      MachineState.operand, hsrc, he, ordinaryMemorySemanticsIn,
      MemoryOperation.wellFormed, MemoryAttributes.wellFormed, ha,
      MachineState.loadNextQuery, MachineState.emitMemory, MachineState.write,
      pure, bind, Except.bind, Except.pure, thread, MachineState.advance]
    exact MachineState.writeMemoryValue_of_noninteger16 _ (.unsigned .w64) _ _ rfl
  rw [hev]

theorem step_param_load_rows (P : List Instruction) (p : Params) (profile : MachineProfile)
    (b : Cta) (l : Lane) (O : Oracle) (s : MachineState) (dst : Register)
    (hs : s.status = .running)
    (hf : P[s.pc]? = some ⟨none, .load ⟨.unsigned .w32, .param, ⟨.weak, none, .generic⟩, dst,
      ⟨.immediate (.bits 64 16), 0⟩⟩⟩) :
    let op : MemoryOperation SymbolicByte :=
      ⟨.gpuThread (thread b l), .load, ⟨.weak, none, .generic⟩,
        some (paramAccess32 16 (by decide) p.rowsPerBlock), none⟩
    MachineState.tick P geometry (coord b l) profile (memory p) O s =
      ((s.emitMemory geometry (coord b l) op).advance).write dst (.bits 32 p.rowsPerBlock) := by
  have he : encodeMemoryValue (.unsigned .w32) (.bits 32 p.rowsPerBlock) =
      some ⟨4, by decide, integerBytes 4 p.rowsPerBlock⟩ := rfl
  have ha := param32_access_valid p b l 16 (by decide) (by decide) p.rowsPerBlock
  have hsrc := direct_param_source_rows p b l O s.query
  dsimp [thread] at ha hsrc
  simp only [MachineState.tick, hs, hf, MachineState.step, MachineState.evalOpcode]
  have hev : s.evalLoad geometry (coord b l) (memory p) O
      ⟨.unsigned .w32, .param, ⟨.weak, none, .generic⟩, dst, ⟨.immediate (.bits 64 16), 0⟩⟩ =
      .ok (((s.emitMemory geometry (coord b l)
        ⟨.gpuThread (thread b l), .load, ⟨.weak, none, .generic⟩,
          some (paramAccess32 16 (by decide) p.rowsPerBlock), none⟩).advance).write
        dst (.bits 32 p.rowsPerBlock)) := by
    simp [MachineState.evalLoad, MachineState.memoryPointer, MachineState.pointerBits,
      MachineState.operand, hsrc, he, ordinaryMemorySemanticsIn,
      MemoryOperation.wellFormed, MemoryAttributes.wellFormed, ha,
      MachineState.loadNextQuery, MachineState.emitMemory, MachineState.write,
      pure, bind, Except.bind, Except.pure, thread, MachineState.advance]
    exact MachineState.writeMemoryValue_of_noninteger16 _ (.unsigned .w32) _ _ rfl
  rw [hev]

theorem step_param_load_N_u32 (P : List Instruction) (p : Params) (profile : MachineProfile)
    (b : Cta) (l : Lane) (O : Oracle) (s : MachineState) (dst : Register)
    (hs : s.status = .running)
    (hf : P[s.pc]? = some ⟨none, .load ⟨.unsigned .w32, .param, ⟨.weak, none, .generic⟩, dst,
      ⟨.immediate (.bits 64 20), 0⟩⟩⟩) :
    let op : MemoryOperation SymbolicByte :=
      ⟨.gpuThread (thread b l), .load, ⟨.weak, none, .generic⟩,
        some (paramAccess32 20 (by decide) p.N), none⟩
    MachineState.tick P geometry (coord b l) profile (memory p) O s =
      ((s.emitMemory geometry (coord b l) op).advance).write dst (.bits 32 p.N) := by
  have he : encodeMemoryValue (.unsigned .w32) (.bits 32 p.N) =
      some ⟨4, by decide, integerBytes 4 p.N⟩ := rfl
  have ha := param32_access_valid p b l 20 (by decide) (by decide) p.N
  have hsrc := direct_param_source_N p b l O s.query
  dsimp [thread] at ha hsrc
  simp only [MachineState.tick, hs, hf, MachineState.step, MachineState.evalOpcode]
  have hev : s.evalLoad geometry (coord b l) (memory p) O
      ⟨.unsigned .w32, .param, ⟨.weak, none, .generic⟩, dst, ⟨.immediate (.bits 64 20), 0⟩⟩ =
      .ok (((s.emitMemory geometry (coord b l)
        ⟨.gpuThread (thread b l), .load, ⟨.weak, none, .generic⟩,
          some (paramAccess32 20 (by decide) p.N), none⟩).advance).write
        dst (.bits 32 p.N)) := by
    simp [MachineState.evalLoad, MachineState.memoryPointer, MachineState.pointerBits,
      MachineState.operand, hsrc, he, ordinaryMemorySemanticsIn,
      MemoryOperation.wellFormed, MemoryAttributes.wellFormed, ha,
      MachineState.loadNextQuery, MachineState.emitMemory, MachineState.write,
      pure, bind, Except.bind, Except.pure, thread, MachineState.advance]
    exact MachineState.writeMemoryValue_of_noninteger16 _ (.unsigned .w32) _ _ rfl
  rw [hev]

theorem step_param_load_N_u64 (P : List Instruction) (p : Params) (profile : MachineProfile)
    (b : Cta) (l : Lane) (O : Oracle) (s : MachineState) (dst : Register)
    (hs : s.status = .running)
    (hf : P[s.pc]? = some ⟨none, .registerMemory (.load ⟨⟨.unsigned .w32, .param, ⟨.weak, none, .generic⟩, dst,
      ⟨.immediate (.bits 64 20), 0⟩⟩, 64⟩)⟩) :
    let op : MemoryOperation SymbolicByte :=
      ⟨.gpuThread (thread b l), .load, ⟨.weak, none, .generic⟩,
        some (paramAccess32 20 (by decide) p.N), none⟩
    MachineState.tick P geometry (coord b l) profile (memory p) O s =
      (((s.emitMemory geometry (coord b l) op).advance).write dst (.bits 32 p.N)).write dst (.bits 64 (p.N.setWidth 64)) := by
  have he : encodeMemoryValue (.unsigned .w32) (.bits 32 p.N) =
      some ⟨4, by decide, integerBytes 4 p.N⟩ := rfl
  have ha := param32_access_valid p b l 20 (by decide) (by decide) p.N
  have hsrc := direct_param_source_N p b l O s.query
  dsimp [thread] at ha hsrc
  have hload : s.evalLoad geometry (coord b l) (memory p) O
      ⟨.unsigned .w32, .param, ⟨.weak, none, .generic⟩, dst, ⟨.immediate (.bits 64 20), 0⟩⟩ =
      .ok (((s.emitMemory geometry (coord b l)
        ⟨.gpuThread (thread b l), .load, ⟨.weak, none, .generic⟩,
          some (paramAccess32 20 (by decide) p.N), none⟩).advance).write
        dst (.bits 32 p.N)) := by
    simp [MachineState.evalLoad, MachineState.memoryPointer, MachineState.pointerBits,
      MachineState.operand, hsrc, he, ordinaryMemorySemanticsIn,
      MemoryOperation.wellFormed, MemoryAttributes.wellFormed, ha,
      MachineState.loadNextQuery, MachineState.emitMemory, MachineState.write,
      pure, bind, Except.bind, Except.pure, thread, MachineState.advance]
    exact MachineState.writeMemoryValue_of_noninteger16 _ (.unsigned .w32) _ _ rfl
  simp only [MachineState.tick, hs, hf, MachineState.step, MachineState.evalOpcode,
    MachineState.evalRegisterMemory, MachineState.evalRegisterLoad, hload, bind, Except.bind]
  simp [MachineState.write, MachineState.loadRegisterValue, integerMemoryWidth,
    memoryInstructionSigned, IntegerWidth.bits, MachineState.requireType, ScalarType.accepts,
    MachineState.bits, MachineState.writeDeclaredMemoryValue, MachineState.writeMemoryValue,
    MachineState.integer16Type, pure, Except.pure]
  rfl

theorem step_cvta_global (P : List Instruction) (p : Params) (profile : MachineProfile)
    (b : Cta) (l : Lane) (O : Oracle) (s : MachineState) (dst src : Register) (raw : BitVec 64)
    (hs : s.status = .running)
    (hf : P[s.pc]? = some ⟨none, .addressConversion ⟨.fromGeneric, .global, .b64, dst, .register src⟩⟩)
    (hr : s.registers src = some (.bits 64 raw)) :
    MachineState.tick P geometry (coord b l) profile (memory p) O s =
      s.advance.write dst (.bits 64 raw) := by
  have htl := thread_launch b l
  have hconv : (memory p).addressing.convertAddress (geometry.threadId (coord b l))
      .fromGeneric .global raw = .ok raw := by
    have hdev : (geometry.threadId (coord b l)).cta.cluster.device = 0 := htl.1
    simp only [AddressModel.convertAddress, AddressModel.cvtaFromGeneric,
      AddressModel.cvtaOrdinaryTargetSpace, AddressModel.resolve, AddressModel.matchingWindows,
      memory, AddressModel.directTarget, AddressWidths.forSpace, truncate64, hdev]
    simp [pure, Except.pure]
  simp only [MachineState.tick, hs, hf, MachineState.step, MachineState.evalOpcode,
    MachineState.evalAddressConversion, MachineState.operand, hr, MachineState.bits, AddressWidth.bits]
  simp [hconv, raw.isLt, bind, Except.bind, pure, Except.pure, Except.mapError]

theorem step_mov_ctaidX (P : List Instruction) (p : Params) (profile : MachineProfile)
    (b : Cta) (l : Lane) (O : Oracle) (s : MachineState) (dst : Register)
    (hs : s.status = .running)
    (hf : P[s.pc]? = some ⟨none, .scalar (.move (.unsigned .w32) dst (.special .ctaidX))⟩) :
    MachineState.tick P geometry (coord b l) profile (memory p) O s =
      s.advance.write dst (.bits 32 (BitVec.ofNat 32 b.val)) := by
  simp [MachineState.tick, hs, hf, MachineState.step, MachineState.evalOpcode,
    MachineState.evalScalar, MachineState.readMoveOperand, MachineState.operand,
    specialRegisterValue, coord, MachineState.requireMoveType, MachineState.moveTypeAccepts,
    MachineState.canonicalInteger16Word, ScalarType.acceptsRegister, ScalarType.accepts,
    IntegerWidth.bits, MachineState.writeInputValue, MachineState.writeMemoryValue,
    MachineState.integer16Type, bind, Except.bind, pure, Except.pure]

theorem step_mov_tidX (P : List Instruction) (p : Params) (profile : MachineProfile)
    (b : Cta) (l : Lane) (O : Oracle) (s : MachineState) (dst : Register)
    (hs : s.status = .running)
    (hf : P[s.pc]? = some ⟨none, .scalar (.move (.unsigned .w32) dst (.special .tidX))⟩) :
    MachineState.tick P geometry (coord b l) profile (memory p) O s =
      s.advance.write dst (.bits 32 (BitVec.ofNat 32 l.val)) := by
  simp [MachineState.tick, hs, hf, MachineState.step, MachineState.evalOpcode,
    MachineState.evalScalar, MachineState.readMoveOperand, MachineState.operand,
    specialRegisterValue, coord, MachineState.requireMoveType, MachineState.moveTypeAccepts,
    MachineState.canonicalInteger16Word, ScalarType.acceptsRegister, ScalarType.accepts,
    IntegerWidth.bits, MachineState.writeInputValue, MachineState.writeMemoryValue,
    MachineState.integer16Type, bind, Except.bind, pure, Except.pure]

theorem step_mov_u32_imm (P : List Instruction) (p : Params) (profile : MachineProfile)
    (b : Cta) (l : Lane) (O : Oracle) (s : MachineState) (dst : Register) (imm : BitVec 32)
    (hs : s.status = .running)
    (hf : P[s.pc]? = some ⟨none, .scalar (.move (.unsigned .w32) dst (.immediate (.bits 32 imm)))⟩) :
    MachineState.tick P geometry (coord b l) profile (memory p) O s =
      s.advance.write dst (.bits 32 imm) := by
  simp [MachineState.tick, hs, hf, MachineState.step, MachineState.evalOpcode,
    MachineState.evalScalar, MachineState.readMoveOperand, MachineState.operand,
    MachineState.requireMoveType, MachineState.moveTypeAccepts,
    MachineState.canonicalInteger16Word, ScalarType.acceptsRegister, ScalarType.accepts,
    IntegerWidth.bits, MachineState.writeInputValue, MachineState.writeMemoryValue,
    MachineState.integer16Type, bind, Except.bind, pure, Except.pure]

theorem step_mov_raw32_f32 (P : List Instruction) (p : Params) (profile : MachineProfile)
    (b : Cta) (l : Lane) (O : Oracle) (s : MachineState) (dst src : Register) (x : ℝ)
    (hs : s.status = .running)
    (hf : P[s.pc]? = some ⟨none, .scalar (.move (.raw .w32) dst (.register src))⟩)
    (hr : s.registers src = some (.real .f32 x)) :
    MachineState.tick P geometry (coord b l) profile (memory p) O s =
      s.advance.write dst (.real .f32 x) := by
  simp [MachineState.tick, hs, hf, MachineState.step, MachineState.evalOpcode,
    MachineState.evalScalar, MachineState.readMoveOperand, MachineState.operand, hr,
    MachineState.requireMoveType, MachineState.moveTypeAccepts,
    MachineState.canonicalInteger16Word, IntegerWidth.bytes, IntegerWidth.bits, FloatFormat.bytes,
    MachineState.writeInputValue, MachineState.writeMemoryValue, MachineState.integer16Type,
    bind, Except.bind, pure, Except.pure]

theorem step_mul_lo_s32 (P : List Instruction) (p : Params) (profile : MachineProfile)
    (b : Cta) (l : Lane) (O : Oracle) (s : MachineState) (dst r1 r2 : Register) (v1 v2 : BitVec 32)
    (hs : s.status = .running)
    (hf : P[s.pc]? = some ⟨none, .scalar (.product .low true .w32 dst (.register r1) (.register r2))⟩)
    (h1 : s.registers r1 = some (.bits 32 v1)) (h2 : s.registers r2 = some (.bits 32 v2)) :
    MachineState.tick P geometry (coord b l) profile (memory p) O s =
      s.advance.write dst (.bits 32 (v1 * v2)) := by
  simp [MachineState.tick, hs, hf, MachineState.step, MachineState.evalOpcode,
    MachineState.evalScalar, MachineState.operand, h1, h2, machine_bits_self,
    IntegerWidth.bits, MachineState.productBits, MachineState.productWidth,
    MachineState.writeIntegerResult, MachineProfile.retainInteger16,
    bind, Except.bind, pure, Except.pure]
  rfl

theorem step_mul_wide_u32 (P : List Instruction) (p : Params) (profile : MachineProfile)
    (b : Cta) (l : Lane) (O : Oracle) (s : MachineState) (dst r1 r2 : Register) (v1 v2 : BitVec 32)
    (hs : s.status = .running)
    (hf : P[s.pc]? = some ⟨none, .scalar (.product .wide false .w32 dst (.register r1) (.register r2))⟩)
    (h1 : s.registers r1 = some (.bits 32 v1)) (h2 : s.registers r2 = some (.bits 32 v2)) :
    MachineState.tick P geometry (coord b l) profile (memory p) O s =
      s.advance.write dst (.bits 64 (BitVec.ofNat 64 (v1.toNat * v2.toNat))) := by
  simp [MachineState.tick, hs, hf, MachineState.step, MachineState.evalOpcode,
    MachineState.evalScalar, MachineState.operand, h1, h2, machine_bits_self,
    IntegerWidth.bits, MachineState.productBits, MachineState.productWidth,
    MachineState.writeIntegerResult, MachineProfile.retainInteger16,
    bind, Except.bind, pure, Except.pure]
  rfl

theorem step_mul_lo_s64 (P : List Instruction) (p : Params) (profile : MachineProfile)
    (b : Cta) (l : Lane) (O : Oracle) (s : MachineState) (dst r1 r2 : Register) (v1 v2 : BitVec 64)
    (hs : s.status = .running)
    (hf : P[s.pc]? = some ⟨none, .scalar (.product .low true .w64 dst (.register r1) (.register r2))⟩)
    (h1 : s.registers r1 = some (.bits 64 v1)) (h2 : s.registers r2 = some (.bits 64 v2)) :
    MachineState.tick P geometry (coord b l) profile (memory p) O s =
      s.advance.write dst (.bits 64 (v1 * v2)) := by
  simp [MachineState.tick, hs, hf, MachineState.step, MachineState.evalOpcode,
    MachineState.evalScalar, MachineState.operand, h1, h2, machine_bits_self,
    IntegerWidth.bits, MachineState.productBits, MachineState.productWidth,
    MachineState.writeIntegerResult, MachineProfile.retainInteger16,
    bind, Except.bind, pure, Except.pure]
  rfl

theorem step_cvt_u64_u32 (P : List Instruction) (p : Params) (profile : MachineProfile)
    (b : Cta) (l : Lane) (O : Oracle) (s : MachineState) (dst src : Register) (v : BitVec 32)
    (hs : s.status = .running)
    (hf : P[s.pc]? = some ⟨none, .scalar (.integerConvert ⟨false, .w32, false, .w64⟩ dst (.register src))⟩)
    (hr : s.registers src = some (.bits 32 v)) :
    MachineState.tick P geometry (coord b l) profile (memory p) O s =
      s.advance.write dst (.bits 64 (v.setWidth 64)) := by
  simp [MachineState.tick, hs, hf, MachineState.step, MachineState.evalOpcode,
    MachineState.evalScalar, MachineState.readMoveOperand, MachineState.operand, hr,
    machine_bits_self, IntegerWidth.bits, IntegerConversion.apply,
    MachineState.writeMemoryValue, MachineState.integer16Type,
    bind, Except.bind, pure, Except.pure]
  rfl

theorem step_add_s64 (P : List Instruction) (p : Params) (profile : MachineProfile)
    (b : Cta) (l : Lane) (O : Oracle) (s : MachineState) (dst r1 r2 : Register) (v1 v2 : BitVec 64)
    (hs : s.status = .running)
    (hf : P[s.pc]? = some ⟨none, .scalar (.integerBinary .add true .w64 dst (.register r1) (.register r2))⟩)
    (h1 : s.registers r1 = some (.bits 64 v1)) (h2 : s.registers r2 = some (.bits 64 v2)) :
    MachineState.tick P geometry (coord b l) profile (memory p) O s =
      s.advance.write dst (.bits 64 (v1 + v2)) := by
  simp [MachineState.tick, hs, hf, MachineState.step, MachineState.evalOpcode,
    MachineState.evalScalar, MachineState.operand, h1, h2, machine_bits_self,
    IntegerWidth.bits, integerBinary, MachineState.chooseInteger,
    MachineState.writeIntegerResult, MachineProfile.retainInteger16,
    bind, Except.bind, pure, Except.pure]
  rfl

theorem step_shl_b64_2 (P : List Instruction) (p : Params) (profile : MachineProfile)
    (b : Cta) (l : Lane) (O : Oracle) (s : MachineState) (dst src : Register) (v : BitVec 64)
    (hs : s.status = .running)
    (hf : P[s.pc]? = some ⟨none, .scalar (.shift true false .w64 dst (.register src) (.immediate (.bits 32 2)))⟩)
    (hr : s.registers src = some (.bits 64 v)) :
    MachineState.tick P geometry (coord b l) profile (memory p) O s =
      s.advance.write dst (.bits 64 (v <<< 2)) := by
  simp [MachineState.tick, hs, hf, MachineState.step, MachineState.evalOpcode,
    MachineState.evalScalar, MachineState.operand, hr, machine_bits_self,
    IntegerWidth.bits, integerShift, MachineState.writeIntegerResult,
    MachineProfile.retainInteger16, bind, Except.bind, pure, Except.pure]
  rfl

theorem global_f32_access_valid (p : Params) (b : Cta) (l : Lane) (buf : Buffer) (lane : Lane)
    (noWrap : ∀ buf, p.base buf + 8 ≤ 2^64)
    (aligned : ∀ buf, p.base buf % 4 = 0)
    (disjoint : ∀ first last, first ≠ last →
      p.base first + 8 ≤ p.base last ∨ p.base last + 8 ≤ p.base first)
    (v : ℝ) :
    MachineState.makeMemoryAccess (memory p) (thread b l) .global
      (BitVec.ofNat 64 (p.base buf + 4 * lane.val)) ⟨4, by decide, realBytes .f32 v⟩ 4 =
      .ok (globalAccessF32 p buf lane (noWrap buf) v) := by
  have htl := thread_launch b l
  have hb := noWrap buf; have hal := aligned buf; have hl := lane.isLt
  have hbase : (BitVec.ofNat 64 (p.base buf + 4 * lane.val)).toNat = p.base buf + 4 * lane.val := by
    simp only [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  apply MachineState.makeMemoryAccess_of_valid (hinput := rfl) (memory p) (thread b l) .global
    (BitVec.ofNat 64 (p.base buf + 4 * lane.val)) _ 4 ⟨.global 0, BitVec.ofNat 64 (p.base buf + 4 * lane.val)⟩
  · simp [memory, AddressModel.resolve, AddressModel.directTarget, AddressWidths.forSpace,
      truncate64, htl.1]
  · decide
  · rw [hbase]; omega
  · rw [hbase]; omega
  · intro i
    have hi : i.val < 4 := i.isLt
    simp [memory, AddressModel.resolve, AddressModel.directTarget, AddressWidths.forSpace,
      truncate64, htl.1, Footprint.byteAt, BitVec.add_def, hbase]
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_ofNat]; omega
  · intro i
    have hi : i.val < 4 := i.isLt
    change ((memory p).layout ⟨.global 0, BitVec.ofNat 64 ((BitVec.ofNat 64 (p.base buf + 4 * lane.val)).toNat + i.val)⟩).isSome = true
    rw [hbase, Nat.add_assoc, memory_global_buffer p noWrap disjoint buf (4 * lane.val + i.val) (by omega)]; rfl

theorem global_param_alias_none (p : Params) (b : Cta) (l : Lane) (raw : BitVec 64) :
    (memory p).addressing.parameterAliasOfGlobal (thread b l) raw = .ok none := by
  simp [AddressModel.parameterAliasOfGlobal, AddressModel.parameterAliasWindows, memory, pure, Except.pure]

theorem global_not_param (p : Params) (b : Cta) (l : Lane) (raw : BitVec 64) :
    (memory p).addressing.entryParameterAddress (thread b l) .global raw = .ok none := by
  simp [AddressModel.entryParameterAddress, global_param_alias_none]

theorem global_check_param_write (p : Params) (b : Cta) (l : Lane) (buf : Buffer) (lane : Lane)
    (hb : p.base buf + 8 ≤ 2^64) (v : ℝ) :
    MachineState.checkEntryParameterWrite (memory p) (thread b l)
      (globalAccessF32 p buf lane hb v).footprint = .ok () := by
  simp only [MachineState.checkEntryParameterWrite, globalAccessF32, global_param_alias_none,
    Except.mapError, bind, Except.bind, pure, Except.pure]
  rfl

theorem step_global_load_f32_forward (P : List Instruction) (p : Params) (profile : MachineProfile)
    (b : Cta) (l : Lane) (O : Oracle) (s : MachineState) (buf : Buffer) (lane : Lane) (dst src : Register)
    (noWrap : ∀ buf, p.base buf + 8 ≤ 2^64) (aligned : ∀ buf, p.base buf % 4 = 0)
    (disjoint : ∀ first last, first ≠ last →
      p.base first + 8 ≤ p.base last ∨ p.base last + 8 ≤ p.base first)
    (v : ℝ)
    (hs : s.status = .running)
    (hf : P[s.pc]? = some ⟨none, .load ⟨.float .f32, .global, ⟨.weak, none, .generic⟩, dst, ⟨.register src, 0⟩⟩⟩)
    (hr : s.registers src = some (.bits 64 (BitVec.ofNat 64 (p.base buf + 4 * lane.val))))
    (hO : O s.query = .scalar (.real .f32 v)) :
    let op : MemoryOperation SymbolicByte :=
      ⟨.gpuThread (thread b l), .load, ⟨.weak, none, .generic⟩,
        some (globalAccessF32 p buf lane (noWrap buf) v), none⟩
    MachineState.tick P geometry (coord b l) profile (memory p) O s =
      ({ (s.emitMemory geometry (coord b l) op).advance with query := s.query + 1 }).write dst (.real .f32 v) := by
  have hp : s.memoryPointer geometry (coord b l) ⟨.register src, 0#32⟩ =
      .ok (BitVec.ofNat 64 (p.base buf + 4 * lane.val)) := by
    simp [MachineState.memoryPointer, MachineState.pointerBits, MachineState.operand, hr,
      bind, Except.bind, pure, Except.pure]
  have ord := global_not_param p b l (BitVec.ofNat 64 (p.base buf + 4 * lane.val))
  have ha := global_f32_access_valid p b l buf lane noWrap aligned disjoint v
  dsimp [thread] at ord ha
  have he : encodeMemoryValue (.float .f32) (.real .f32 v) = some ⟨4, by decide, realBytes .f32 v⟩ := rfl
  simp only [MachineState.tick, hs, hf, MachineState.step, MachineState.evalOpcode]
  have hev : s.evalLoad geometry (coord b l) (memory p) O
      ⟨.float .f32, .global, ⟨.weak, none, .generic⟩, dst, ⟨.register src, 0⟩⟩ =
      .ok (({ (s.emitMemory geometry (coord b l)
        ⟨.gpuThread (thread b l), .load, ⟨.weak, none, .generic⟩,
          some (globalAccessF32 p buf lane (noWrap buf) v), none⟩).advance
        with query := s.query + 1 }).write dst (.real .f32 v)) := by
    simp only [MachineState.evalLoad]
    simp [MachineState.readLoadValue, MachineState.loadNextQuery, hp, ord,
      MachineState.inputNextQuery, MachineState.readOracle, MachineState.requireLoadType,
      MachineState.requireType, ScalarType.accepts, FloatFormat.bytes, he, ha, hO,
      ordinaryMemorySemanticsIn, MemoryOperation.wellFormed, MemoryAttributes.wellFormed,
      pure, bind, Except.bind, Except.pure, Except.mapError, thread]
    exact MachineState.writeMemoryValue_of_noninteger16 _ (.float .f32) _ _ rfl
  rw [hev]

theorem step_global_store_f32 (P : List Instruction) (p : Params) (profile : MachineProfile)
    (b : Cta) (l : Lane) (O : Oracle) (s : MachineState) (buf : Buffer) (lane : Lane) (valReg addrReg : Register)
    (noWrap : ∀ buf, p.base buf + 8 ≤ 2^64) (aligned : ∀ buf, p.base buf % 4 = 0)
    (disjoint : ∀ first last, first ≠ last →
      p.base first + 8 ≤ p.base last ∨ p.base last + 8 ≤ p.base first)
    (v : ℝ)
    (hs : s.status = .running)
    (hf : P[s.pc]? = some ⟨none, .store ⟨.float .f32, .global, ⟨.weak, none, .generic⟩, .register valReg, ⟨.register addrReg, 0⟩⟩⟩)
    (hval : s.registers valReg = some (.real .f32 v))
    (haddrR : s.registers addrReg = some (.bits 64 (BitVec.ofNat 64 (p.base buf + 4 * lane.val)))) :
    let op : MemoryOperation SymbolicByte :=
      ⟨.gpuThread (thread b l), .store, ⟨.weak, none, .generic⟩, none,
        some (globalAccessF32 p buf lane (noWrap buf) v)⟩
    MachineState.tick P geometry (coord b l) profile (memory p) O s =
      (s.emitMemory geometry (coord b l) op).advance := by
  have hp : s.memoryPointer geometry (coord b l) ⟨.register addrReg, 0⟩ =
      .ok (BitVec.ofNat 64 (p.base buf + 4 * lane.val)) := by
    simp [MachineState.memoryPointer, MachineState.pointerBits, MachineState.operand, haddrR,
      bind, Except.bind, pure, Except.pure]
  have hv : s.operand geometry (coord b l) (.register valReg) = .ok (.real .f32 v) := by
    simp [MachineState.operand, hval]
  have ha := global_f32_access_valid p b l buf lane noWrap aligned disjoint v
  have hparm := global_check_param_write p b l buf lane (noWrap buf) v
  have hwr : ordinaryStoreWritable (globalAccessF32 p buf lane (noWrap buf) v).footprint.space = true := rfl
  dsimp [thread] at ha hparm
  simp only [MachineState.tick, hs, hf, MachineState.step, MachineState.evalOpcode]
  have hev : s.evalStore geometry (coord b l) (memory p)
      ⟨.float .f32, .global, ⟨.weak, none, .generic⟩, .register valReg, ⟨.register addrReg, 0⟩⟩ =
      .ok ((s.emitMemory geometry (coord b l)
        ⟨.gpuThread (thread b l), .store, ⟨.weak, none, .generic⟩, none,
          some (globalAccessF32 p buf lane (noWrap buf) v)⟩).advance) := by
    have typed : MachineState.requireTransferType (.float .f32) (.real .f32 v) = .ok (.real .f32 v) := rfl
    have enc : encodeMemoryValue (.float .f32) (.real .f32 v) = some ⟨4, by decide, realBytes .f32 v⟩ := rfl
    simp only [MachineState.evalStore, hp, bind, Except.bind, hv, typed, enc]
    simp [ha, hwr, hparm, thread, ordinaryMemorySemanticsIn,
      MemoryOperation.wellFormed, MemoryAttributes.wellFormed, pure, Except.pure]
  rw [hev]

theorem step_real_mul_f32 (P : List Instruction) (p : Params) (profile : MachineProfile)
    (b : Cta) (l : Lane) (O : Oracle) (s : MachineState) (dst r1 r2 : Register) (x1 x2 : ℝ)
    (hs : s.status = .running)
    (hf : P[s.pc]? = some ⟨none, .scalar (.realBinary .mul .f32 ⟨none, .precise, false, false⟩ dst (.register r1) (.register r2))⟩)
    (h1 : s.registers r1 = some (.real .f32 x1)) (h2 : s.registers r2 = some (.real .f32 x2)) :
    MachineState.tick P geometry (coord b l) profile (memory p) O s =
      s.advance.write dst (.real .f32 (x1 * x2)) := by
  simp [MachineState.tick, hs, hf, MachineState.step, MachineState.evalOpcode,
    MachineState.evalScalar, MachineState.operand, h1, h2, MachineState.real,
    MachineState.saturateReal, realBinary, bind, Except.bind, pure, Except.pure]

theorem step_real_add_f32 (P : List Instruction) (p : Params) (profile : MachineProfile)
    (b : Cta) (l : Lane) (O : Oracle) (s : MachineState) (dst r1 r2 : Register) (x1 x2 : ℝ)
    (hs : s.status = .running)
    (hf : P[s.pc]? = some ⟨none, .scalar (.realBinary .add .f32 ⟨none, .precise, false, false⟩ dst (.register r1) (.register r2))⟩)
    (h1 : s.registers r1 = some (.real .f32 x1)) (h2 : s.registers r2 = some (.real .f32 x2)) :
    MachineState.tick P geometry (coord b l) profile (memory p) O s =
      s.advance.write dst (.real .f32 (x1 + x2)) := by
  simp [MachineState.tick, hs, hf, MachineState.step, MachineState.evalOpcode,
    MachineState.evalScalar, MachineState.operand, h1, h2, MachineState.real,
    MachineState.saturateReal, realBinary, bind, Except.bind, pure, Except.pure]

theorem step_real_fma_f32 (P : List Instruction) (p : Params) (profile : MachineProfile)
    (b : Cta) (l : Lane) (O : Oracle) (s : MachineState) (dst r1 : Register) (x1 c1 c2 : ℝ)
    (hs : s.status = .running)
    (hf : P[s.pc]? = some ⟨none, .scalar (.realFma .f32 ⟨some .rn, .precise, false, false⟩ dst
      (.register r1) (.immediate (.real .f32 c1)) (.immediate (.real .f32 c2)))⟩)
    (h1 : s.registers r1 = some (.real .f32 x1)) :
    MachineState.tick P geometry (coord b l) profile (memory p) O s =
      s.advance.write dst (.real .f32 (x1 * c1 + c2)) := by
  simp [MachineState.tick, hs, hf, MachineState.step, MachineState.evalOpcode,
    MachineState.evalScalar, MachineState.operand, h1, MachineState.real,
    MachineState.saturateReal, realFma, bind, Except.bind, pure, Except.pure]

theorem step_real_rsqrt_f32 (P : List Instruction) (p : Params) (profile : MachineProfile)
    (b : Cta) (l : Lane) (O : Oracle) (s : MachineState) (dst src : Register) (x : ℝ)
    (hs : s.status = .running)
    (hf : P[s.pc]? = some ⟨none, .scalar (.realUnary .reciprocalSqrt .f32 ⟨none, .approx, false, false⟩ dst (.register src))⟩)
    (hr : s.registers src = some (.real .f32 x)) :
    MachineState.tick P geometry (coord b l) profile (memory p) O s =
      s.advance.write dst (.real .f32 (Real.sqrt x)⁻¹) := by
  simp [MachineState.tick, hs, hf, MachineState.step, MachineState.evalOpcode,
    MachineState.evalScalar, MachineState.operand, hr, MachineState.real,
    MachineState.saturateReal, realUnary, bind, Except.bind, pure, Except.pure]

theorem step_shfl_bfly_f32 (P : List Instruction) (p : Params) (profile : MachineProfile)
    (b : Cta) (l : Lane) (O : Oracle) (s : MachineState)
    (dst pDst input offset clamp members : Register) (x y : ℝ)
    (hs : s.status = .running)
    (hf : P[s.pc]? = some ⟨none, .shuffle ⟨.butterfly, dst, some pDst, .register input,
      .register offset, .register clamp, .register members⟩⟩)
    (hin : s.registers input = some (.real .f32 x))
    (hoff : s.registers offset = some (.bits 32 1))
    (hcl : s.registers clamp = some (.bits 32 31))
    (hmem : s.registers members = some (.bits 32 3))
    (ho : O s.query = .scalar (.real .f32 y)) :
    MachineState.tick P geometry (coord b l) profile (memory p) O s =
      let control : ShuffleControl := ⟨1, 31, 3⟩
      let valid := (shufflePartner .butterfly (thread b l).lane control).2
      let ev : Event SymbolicByte :=
        ⟨.program ⟨thread b l, s.instruction, 0, 0⟩,
          .shuffle ⟨.butterfly, control, .real .f32 x, .real .f32 y⟩⟩
      let next := { s.advance with query := s.query + 1, events := s.events ++ [ev] }
      (next.write dst (.real .f32 y)).write pDst (.predicate valid) := by
  simp [MachineState.tick, hs, hf, MachineState.step, MachineState.evalOpcode,
    MachineState.evalShuffle, MachineState.operand, hin, hoff, hcl, hmem,
    MachineState.bits, MachineState.readOracle, ho,
    shuffleWord, thread, bind, Except.bind, pure, Except.pure]

theorem step_exit (P : List Instruction) (p : Params) (profile : MachineProfile)
    (b : Cta) (l : Lane) (O : Oracle) (s : MachineState)
    (hs : s.status = .running)
    (hf : P[s.pc]? = some ⟨none, .scalar .exit⟩) :
    MachineState.tick P geometry (coord b l) profile (memory p) O s =
      { s.advance with
        status := .exited
        events := s.events ++ [⟨.program ⟨thread b l, s.instruction, 0, 0⟩, .threadExit⟩] } := by
  simp [MachineState.tick, hs, hf, MachineState.step, MachineState.evalOpcode,
    MachineState.evalScalar, thread, pure, Except.pure]

/-- Core 64-bit address calculation for `fixedProgram`: widening `bidx` before multiplying
by `rowsPerBlock` and `N` produces the exact non-wrapping byte offset `base + 4*(b*stride + l)`. -/
theorem fixed_byte_addr_eq (p : Params) (b : Cta) (l : Lane) (baseAddr : Nat)
    (hstride : 4 * (p.stride + 2) ≤ 2^64)
    (hbase : baseAddr + b.val * (4 * p.stride) + 8 ≤ 2^64) :
    BitVec.ofNat 64 baseAddr +
      ((BitVec.ofNat 64 (p.rowsPerBlock.toNat * (BitVec.ofNat 32 b.val).toNat) * p.N.setWidth 64) +
        (BitVec.ofNat 32 l.val).setWidth 64) <<< 2 =
      BitVec.ofNat 64 (baseAddr + b.val * (4 * p.stride) + 4 * l.val) := by
  apply BitVec.eq_of_toNat_eq
  have hb : b.val < 2 := b.isLt; have hl : l.val < 2 := l.isLt
  have hbn : (BitVec.ofNat 32 b.val).toNat = b.val := by simp [BitVec.toNat_ofNat]; omega
  have hln : (BitVec.ofNat 32 l.val).toNat = l.val := by simp [BitVec.toNat_ofNat]; omega
  have hrp : p.rowsPerBlock.toNat < 2^32 := p.rowsPerBlock.isLt
  have hNn : p.N.toNat < 2^32 := p.N.isLt
  have hsetN : (p.N.setWidth 64).toNat = p.N.toNat := by
    simp [BitVec.toNat_setWidth]; omega
  have hsetL : ((BitVec.ofNat 32 l.val).setWidth 64).toNat = l.val := by
    simp [BitVec.toNat_setWidth, hln]; omega
  have hprod1 : p.rowsPerBlock.toNat * b.val < 2^64 := by
    have : b.val = 0 ∨ b.val = 1 := by omega
    rcases this with h0 | h1
    · rw [h0]; omega
    · rw [h1]; omega
  have hprod2 : p.rowsPerBlock.toNat * b.val * p.N.toNat = b.val * p.stride := by
    simp only [Params.stride]; ring
  have hsum_lt : b.val * p.stride + l.val < 2^64 := by
    have : b.val = 0 ∨ b.val = 1 := by omega
    rcases this with h0 | h1
    · rw [h0]; omega
    · rw [h1]; omega
  have hshl_lt : (b.val * p.stride + l.val) * 4 < 2^64 := by
    have : b.val = 0 ∨ b.val = 1 := by omega
    rcases this with h0 | h1
    · rw [h0]; omega
    · rw [h1]; omega
  simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_mul, BitVec.toNat_ofNat,
    hbn, hsetN, hsetL, Nat.shiftLeft_eq]
  rw [Nat.mod_eq_of_lt hprod1, hprod2]
  rw [Nat.mod_eq_of_lt (by omega : b.val * p.stride < 2^64)]
  rw [Nat.mod_eq_of_lt hsum_lt]
  have h4 : (b.val * p.stride + l.val) * 2^2 = b.val * (4 * p.stride) + 4 * l.val := by ring
  rw [h4, Nat.mod_eq_of_lt (by omega : b.val * (4 * p.stride) + 4 * l.val < 2^64)]
  rw [Nat.mod_eq_of_lt (by omega : baseAddr < 2^64)]
  rw [Nat.mod_eq_of_lt (by omega : baseAddr + (b.val * (4 * p.stride) + 4 * l.val) < 2^64)]
  rw [Nat.mod_eq_of_lt (by omega : baseAddr + b.val * (4 * p.stride) + 4 * l.val < 2^64)]
  omega

/-- Core 32-bit overflow wrap-around for `buggyProgram` on `overflowParams`
(`rowsPerBlock = 2`, `N = 0x80000000`): BOTH CTA 0 and CTA 1 compute offset `4 * l.val`,
aliasing CTA 0's row! -/
theorem buggy_overflow_addr_eq (b : Cta) (l : Lane) (baseAddr : Nat)
    (hbase : baseAddr + 8 ≤ 2^64) :
    BitVec.ofNat 64 baseAddr +
      (((BitVec.ofNat 32 b.val * overflowParams.rowsPerBlock * overflowParams.N).setWidth 64) +
        (BitVec.ofNat 32 l.val).setWidth 64) <<< 2 =
      BitVec.ofNat 64 (baseAddr + 4 * l.val) := by
  have hwrap : BitVec.ofNat 32 b.val * overflowParams.rowsPerBlock * overflowParams.N = 0 := by
    fin_cases b <;> decide
  rw [hwrap]
  apply BitVec.eq_of_toNat_eq
  have hl : l.val < 2 := l.isLt
  have hln : (BitVec.ofNat 32 l.val).toNat = l.val := by simp [BitVec.toNat_ofNat]; omega
  have hsetL : ((BitVec.ofNat 32 l.val).setWidth 64).toNat = l.val := by
    simp [BitVec.toNat_setWidth, hln]; omega
  simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_setWidth,
    hsetL, Nat.shiftLeft_eq]
  rw [Nat.mod_eq_of_lt (by omega : baseAddr < 2^64)]
  fin_cases l <;> simp

end Cutlass.Bug0024RmsNormOffset
