import Common.Proof.Values.Integer16FrameRules
import Common.Proof.Execution.Memory.RealMemoryForwardRules
import Common.Proof.Execution.Trace.RunRules
import cutlass.Bug0007CtaReduce.DirectParameterProof

namespace Cutlass.Bug0007CtaReduce
open PTX.Model

noncomputable def runB (p : Params) (profile : MachineProfile)
    (t : Tid) (O : Oracle) (steps : Nat) : MachineState :=
  MachineState.run buggyProgram geometry (coord t) profile (memory p) O steps

noncomputable def runF (p : Params) (profile : MachineProfile)
    (t : Tid) (O : Oracle) (steps : Nat) : MachineState :=
  MachineState.run fixedProgram geometry (coord t) profile (memory p) O steps

@[simp] theorem put_self {α : Type} (regs : Nat → α) (dst : Nat) (v : α) :
    PTX.put regs dst v dst = v := by simp [PTX.put]

@[simp] theorem put_ne {α : Type} (regs : Nat → α) {dst r : Nat} (v : α) (hne : r ≠ dst) :
    PTX.put regs dst v r = regs r := by simp [PTX.put, hne]

@[simp] theorem machine_bits_self {n : Nat} (v : BitVec n) :
    MachineState.bits n (.bits n v) = .ok v := by
  simp [MachineState.bits]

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

theorem step_mov_b32_real (P : List Instruction) (p : Params) (profile : MachineProfile)
    (t : Tid) (O : Oracle) (s : MachineState) (dst src : Register) (x : ℝ)
    (hs : s.status = .running)
    (hf : P[s.pc]? = some ⟨none, .scalar (.move (.raw .w32) dst (.register src))⟩)
    (hr : s.registers src = some (.real .f32 x)) :
    MachineState.tick P geometry (coord t) profile (memory p) O s =
      s.advance.write dst (.real .f32 x) := by
  simp [MachineState.tick, hs, hf, MachineState.step, MachineState.evalOpcode,
    MachineState.evalScalar, MachineState.readMoveOperand, MachineState.operand, hr,
    MachineState.requireMoveType, MachineState.moveTypeAccepts,
    IntegerWidth.bytes, IntegerWidth.bits, FloatFormat.bytes, MachineState.writeInputValue,
    MachineState.integer16Type, MachineState.writeMemoryValue, MachineState.canonicalInteger16Word,
    bind, Except.bind, pure, Except.pure]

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

theorem step_mul_wide_u32_imm (P : List Instruction) (p : Params) (profile : MachineProfile)
    (t : Tid) (O : Oracle) (s : MachineState) (dst a : Register) (av b : BitVec 32)
    (hs : s.status = .running)
    (hf : P[s.pc]? = some ⟨none, .scalar (.product .wide false .w32 dst (.register a) (.immediate (.bits 32 b)))⟩)
    (ha : s.registers a = some (.bits 32 av)) :
    MachineState.tick P geometry (coord t) profile (memory p) O s =
      s.advance.write dst (.bits 64 (integerWideProduct false av b)) := by
  simp [MachineState.tick, hs, hf, MachineState.step, MachineState.evalOpcode,
    MachineState.evalScalar, MachineState.operand, ha, machine_bits_self,
    IntegerWidth.bits, MachineState.productBits,
    MachineState.productWidth, MachineState.writeIntegerResult,
    MachineProfile.retainInteger16, bind, Except.bind, pure, Except.pure]

theorem step_add_u64 (P : List Instruction) (p : Params) (profile : MachineProfile)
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

theorem step_add_u32 (P : List Instruction) (p : Params) (profile : MachineProfile)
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

theorem step_and_b32_imm (P : List Instruction) (p : Params) (profile : MachineProfile)
    (t : Tid) (O : Oracle) (s : MachineState) (dst a : Register) (av imm : BitVec 32)
    (hs : s.status = .running)
    (hf : P[s.pc]? = some ⟨none, .scalar (.integerBinary .bitAnd false .w32 dst (.register a) (.immediate (.bits 32 imm)))⟩)
    (ha : s.registers a = some (.bits 32 av)) :
    MachineState.tick P geometry (coord t) profile (memory p) O s =
      s.advance.write dst (.bits 32 (av &&& imm)) := by
  simp [MachineState.tick, hs, hf, MachineState.step, MachineState.evalOpcode,
    MachineState.evalScalar, MachineState.operand, ha, machine_bits_self,
    IntegerWidth.bits, integerBinary, MachineState.chooseInteger,
    MachineState.writeIntegerResult, MachineProfile.retainInteger16,
    bind, Except.bind, pure, Except.pure]
  rfl

theorem step_shr_u32_imm (P : List Instruction) (p : Params) (profile : MachineProfile)
    (t : Tid) (O : Oracle) (s : MachineState) (dst a : Register) (av imm : BitVec 32)
    (hs : s.status = .running)
    (hf : P[s.pc]? = some ⟨none, .scalar (.shift false false .w32 dst (.register a) (.immediate (.bits 32 imm)))⟩)
    (ha : s.registers a = some (.bits 32 av)) :
    MachineState.tick P geometry (coord t) profile (memory p) O s =
      s.advance.write dst (.bits 32 (integerShift false false av imm)) := by
  simp [MachineState.tick, hs, hf, MachineState.step, MachineState.evalOpcode,
    MachineState.evalScalar, MachineState.operand, ha, machine_bits_self,
    IntegerWidth.bits, MachineState.writeIntegerResult,
    MachineProfile.retainInteger16, bind, Except.bind, pure, Except.pure]

theorem step_shl_b64_imm (P : List Instruction) (p : Params) (profile : MachineProfile)
    (t : Tid) (O : Oracle) (s : MachineState) (dst a : Register) (av : BitVec 64) (imm : BitVec 32)
    (hs : s.status = .running)
    (hf : P[s.pc]? = some ⟨none, .scalar (.shift true false .w64 dst (.register a) (.immediate (.bits 32 imm)))⟩)
    (ha : s.registers a = some (.bits 64 av)) :
    MachineState.tick P geometry (coord t) profile (memory p) O s =
      s.advance.write dst (.bits 64 (integerShift true false av imm)) := by
  simp [MachineState.tick, hs, hf, MachineState.step, MachineState.evalOpcode,
    MachineState.evalScalar, MachineState.operand, ha, machine_bits_self,
    IntegerWidth.bits, MachineState.writeIntegerResult,
    MachineProfile.retainInteger16, bind, Except.bind, pure, Except.pure]

theorem step_setp_s32_imm (P : List Instruction) (p : Params) (profile : MachineProfile)
    (t : Tid) (O : Oracle) (s : MachineState) (cmp : IntegerComparison)
    (dst a : Register) (av imm : BitVec 32)
    (hs : s.status = .running)
    (hf : P[s.pc]? = some ⟨none, .scalar (.compare cmp (.signed .w32) dst none (.register a) (.immediate (.bits 32 imm)) none)⟩)
    (ha : s.registers a = some (.bits 32 av)) :
    MachineState.tick P geometry (coord t) profile (memory p) O s =
      s.advance.write dst (.predicate (integerCompare cmp true av imm)) := by
  simp [MachineState.tick, hs, hf, MachineState.step, MachineState.evalOpcode,
    MachineState.evalScalar, MachineState.operand, ha, machine_bits_self,
    IntegerWidth.bits, combinePredicates,
    bind, Except.bind, pure, Except.pure]

theorem step_add_f32 (P : List Instruction) (p : Params) (profile : MachineProfile)
    (t : Tid) (O : Oracle) (s : MachineState) (dst a b : Register) (xa xb : ℝ)
    (hs : s.status = .running)
    (hf : P[s.pc]? = some ⟨none, .scalar (.realBinary .add .f32 ⟨none, .precise, false, false⟩ dst (.register a) (.register b))⟩)
    (ha : s.registers a = some (.real .f32 xa))
    (hb : s.registers b = some (.real .f32 xb)) :
    MachineState.tick P geometry (coord t) profile (memory p) O s =
      s.advance.write dst (.real .f32 (xa + xb)) := by
  simp [MachineState.tick, hs, hf, MachineState.step, MachineState.evalOpcode,
    MachineState.evalScalar, MachineState.operand, ha, hb, MachineState.real,
    MachineState.saturateReal, realBinary, bind, Except.bind, pure, Except.pure]

theorem step_add_f32_zero (P : List Instruction) (p : Params) (profile : MachineProfile)
    (t : Tid) (O : Oracle) (s : MachineState) (dst a : Register) (xa : ℝ)
    (hs : s.status = .running)
    (hf : P[s.pc]? = some ⟨none, .scalar (.realBinary .add .f32 ⟨none, .precise, false, false⟩ dst (.register a) (.immediate (.real .f32 0)))⟩)
    (ha : s.registers a = some (.real .f32 xa)) :
    MachineState.tick P geometry (coord t) profile (memory p) O s =
      s.advance.write dst (.real .f32 xa) := by
  simp [MachineState.tick, hs, hf, MachineState.step, MachineState.evalOpcode,
    MachineState.evalScalar, MachineState.operand, ha, MachineState.real,
    MachineState.saturateReal, realBinary, bind, Except.bind, pure, Except.pure]

theorem step_selp_f32 (P : List Instruction) (p : Params) (profile : MachineProfile)
    (t : Tid) (O : Oracle) (s : MachineState) (dst a b pr : Register) (xa xb : ℝ) (pv : Bool)
    (hs : s.status = .running)
    (hf : P[s.pc]? = some ⟨none, .scalar (.select (.float .f32) dst (.register a) (.register b) ⟨pr, false⟩)⟩)
    (ha : s.registers a = some (.real .f32 xa))
    (hb : s.registers b = some (.real .f32 xb))
    (hp : s.registers pr = some (.predicate pv)) :
    MachineState.tick P geometry (coord t) profile (memory p) O s =
      s.advance.write dst (.real .f32 (if pv then xa else xb)) := by
  cases pv <;>
    simp [MachineState.tick, hs, hf, MachineState.step, MachineState.evalOpcode,
      MachineState.evalScalar, MachineState.operand, MachineState.predicate, ha, hb, hp,
      MachineState.requireMoveType, MachineState.moveTypeAccepts, ScalarType.accepts,
      ScalarType.acceptsRegister, MachineState.writeInputValue,
      MachineState.integer16Type, MachineState.writeMemoryValue, MachineState.canonicalInteger16Word,
      bind, Except.bind, pure, Except.pure]

theorem step_bra_pred (P : List Instruction) (p : Params) (profile : MachineProfile)
    (t : Tid) (O : Oracle) (s : MachineState) (pr : Register) (target : Nat) (pv : Bool)
    (hs : s.status = .running)
    (hf : P[s.pc]? = some ⟨some ⟨pr, false⟩, .scalar (.branch target)⟩)
    (hp : s.registers pr = some (.predicate pv)) :
    MachineState.tick P geometry (coord t) profile (memory p) O s =
      (if pv then { s with pc := target, instruction := s.instruction + 1 } else s.advance) := by
  cases pv <;>
    simp [MachineState.tick, hs, hf, MachineState.step, MachineState.predicate, hp,
      MachineState.evalOpcode, MachineState.evalScalar, MachineState.advance,
      pure, Except.pure]

theorem step_exit (P : List Instruction) (p : Params) (profile : MachineProfile)
    (t : Tid) (O : Oracle) (s : MachineState)
    (hs : s.status = .running) (hf : P[s.pc]? = some ⟨none, .scalar .exit⟩) :
    MachineState.tick P geometry (coord t) profile (memory p) O s =
      { s.advance with
        status := .exited
        events := s.events ++ [⟨.program ⟨thread t, s.instruction, 0, 0⟩, .threadExit⟩] } := by
  simp [MachineState.tick, hs, hf, MachineState.step, MachineState.evalOpcode,
    MachineState.evalScalar, MachineState.advance, thread, pure, Except.pure]

theorem step_ld_param (P : List Instruction) (p : Params) (profile : MachineProfile)
    (t : Tid) (O : Oracle) (s : MachineState) (slot : Fin 4) (dst : Register)
    (hs : s.status = .running) (hf : P[s.pc]? = some ⟨none, .load (parameterLoad slot dst)⟩) :
    MachineState.tick P geometry (coord t) profile (memory p) O s =
      parameterResult s t slot dst (parameterPointer p slot.val) := by
  simp only [MachineState.tick, hs, hf, MachineState.step, MachineState.evalOpcode,
    actual_parameter_load p s t slot dst (parameterPointer p slot.val) O rfl]

theorem step_cvta_global (P : List Instruction) (p : Params) (profile : MachineProfile)
    (t : Tid) (O : Oracle) (s : MachineState) (dst src : Register) (raw : BitVec 64)
    (hs : s.status = .running)
    (hf : P[s.pc]? = some ⟨none, .addressConversion ⟨.fromGeneric, .global, .b64, dst, .register src⟩⟩)
    (hr : s.registers src = some (.bits 64 raw)) :
    MachineState.tick P geometry (coord t) profile (memory p) O s =
      s.advance.write dst (.bits 64 raw) := by
  simp only [MachineState.tick, hs, hf, MachineState.step, MachineState.evalOpcode,
    cvta_global_fromGeneric_identity p s t dst src raw hr]

theorem step_bar_sync (P : List Instruction) (p : Params) (profile : MachineProfile)
    (t : Tid) (O : Oracle) (s : MachineState) (resReg cntReg : Register)
    (hs : s.status = .running)
    (hf : P[s.pc]? = some ⟨none, .barrier ⟨.sync, .register resReg, some (.register cntReg), true⟩⟩)
    (hres : s.registers resReg = some (.bits 32 1))
    (hcnt : s.registers cntReg = some (.bits 32 64)) :
    MachineState.tick P geometry (coord t) profile (memory p) O s =
      (s.emitKinds geometry (coord t)
        [.barrierArrive ⟨1, some 64, true⟩, .barrierReturn ⟨1, some 64, true⟩]).advance := by
  simp [MachineState.tick, hs, hf, MachineState.step, MachineState.evalOpcode,
    MachineState.evalBarrier, MachineState.operand, hres, hcnt, MachineState.bits,
    Option.mapM, Functor.map, Except.map, bind, Except.bind, pure, Except.pure]
  rfl

theorem step_shfl_real (P : List Instruction) (p : Params) (profile : MachineProfile)
    (t : Tid) (O : Oracle) (s : MachineState) (mode : ShuffleMode)
    (dst pDst input offset clamp members : Register)
    (x y : ℝ) (offVal clVal memVal : BitVec 32)
    (hs : s.status = .running)
    (hf : P[s.pc]? = some ⟨none, .shuffle ⟨mode, dst, some pDst, .register input, .register offset, .register clamp, .register members⟩⟩)
    (hin : s.registers input = some (.real .f32 x))
    (hoff : s.registers offset = some (.bits 32 offVal))
    (hcl : s.registers clamp = some (.bits 32 clVal))
    (hmem : s.registers members = some (.bits 32 memVal))
    (ho : O s.query = .scalar (.real .f32 y)) :
    MachineState.tick P geometry (coord t) profile (memory p) O s =
      let control : ShuffleControl := ⟨offVal, clVal, memVal⟩
      let valid := (shufflePartner mode (thread t).lane control).2
      let ev : Event SymbolicByte :=
        ⟨.program ⟨thread t, s.instruction, 0, 0⟩,
          .shuffle ⟨mode, control, .real .f32 x, .real .f32 y⟩⟩
      let next := { s.advance with query := s.query + 1, events := s.events ++ [ev] }
      (next.write dst (.real .f32 y)).write pDst (.predicate valid) := by
  simp [MachineState.tick, hs, hf, MachineState.step, MachineState.evalOpcode,
    MachineState.evalShuffle, MachineState.operand, hin, hoff, hcl, hmem,
    MachineState.bits, MachineState.readOracle, ho,
    shuffleWord, thread, bind, Except.bind, pure, Except.pure]

theorem shared_f32_ordinary (p : Params) (t : Tid) (raw : BitVec 64) :
    (memory p).addressing.entryParameterAddress (thread t) .sharedCTA raw = .ok none := by
  simp [AddressModel.entryParameterAddress, pure, Except.pure]

theorem global_f32_ordinary (p : Params) (t : Tid) (raw : BitVec 64) :
    (memory p).addressing.entryParameterAddress (thread t) .global raw = .ok none := by
  simp [AddressModel.entryParameterAddress, AddressModel.parameterAliasOfGlobal,
    AddressModel.parameterAliasWindows, memory, pure, Except.pure]

theorem shared_store_f32_access (p : Params) (t : Tid) (off : Nat) (hoff : off < 8)
    (halign : off % 4 = 0) (x : ℝ) :
    MachineState.makeMemoryAccess (memory p) (thread t) .sharedCTA (BitVec.ofNat 64 off)
      ⟨4, by decide, realBytes .f32 x⟩ 4 =
      .ok ⟨⟨.shared cta0, BitVec.ofNat 64 off, 4, by decide,
        by simp only [BitVec.toNat_ofNat]; omega⟩, realBytes .f32 x⟩ := by
  have hoff64 : (BitVec.ofNat 64 off).toNat = off := by
    simp only [BitVec.toNat_ofNat]; omega
  apply MachineState.makeMemoryAccess_of_valid (hinput := by rfl)
    (address := ⟨.shared cta0, BitVec.ofNat 64 off⟩)
  · simp [memory, AddressModel.resolve, AddressModel.directTarget, AddressWidths.forSpace,
      AddressWidth.truncate, AddressWidth.bits, thread, geometry, coord, LaunchGeometry.threadId, cta0]
    refine ⟨⟨by decide, by decide⟩, ?_⟩
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega
  · decide
  · simpa [hoff64] using halign
  · simpa [hoff64] using halign
  · intro i
    have hi : i.val < 4 := i.isLt
    simp [memory, AddressModel.resolve, AddressModel.directTarget,
      AddressWidths.forSpace, AddressWidth.truncate, AddressWidth.bits,
      thread, geometry, coord, LaunchGeometry.threadId, cta0, Footprint.byteAt, hoff64]
    refine ⟨⟨by decide, by decide⟩, ?_⟩
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega
  · intro i
    have hi : i.val < 4 := i.isLt
    have hmod : (off + i.val) % 18446744073709551616 = off + i.val :=
      Nat.mod_eq_of_lt (by omega)
    have hlt : off + i.val < 8 := by omega
    simp [memory, Footprint.byteAt, BitVec.toNat_ofNat, hoff64, hmod, hlt]

theorem shared_load_f32_forward (p : Params) (t : Tid) (O : Oracle) (s : MachineState)
    (dst : Register) (addr : MemoryOperand) (raw : BitVec 64) (x : ℝ) (access : MemoryAccess SymbolicByte)
    (hp : s.memoryPointer geometry (coord t) addr = .ok raw)
    (ho : O s.query = .scalar (.real .f32 x))
    (ha : MachineState.makeMemoryAccess (memory p) (thread t) .sharedCTA raw
      ⟨4, by decide, realBytes .f32 x⟩ 4 = .ok access) :
    s.evalLoad geometry (coord t) (memory p) O ⟨.float .f32, .sharedCTA, ⟨.weak, none, .generic⟩, dst, addr⟩ =
      .ok (({(s.emitMemory geometry (coord t)
        ⟨.gpuThread (thread t), .load, ⟨.weak, none, .generic⟩, some access, none⟩).advance
        with query := s.query + 1}).write dst (.real .f32 x)) := by
  have ord := shared_f32_ordinary p t raw
  dsimp [thread] at ord ha
  simp only [MachineState.evalLoad, hp]
  simp [MachineState.readLoadValue, MachineState.loadNextQuery, hp, ord,
    MachineState.inputNextQuery, MachineState.readOracle, MachineState.requireLoadType,
    MachineState.requireType, ScalarType.accepts, encodeMemoryValue, FloatFormat.bytes, ha, ho,
    ordinaryMemorySemanticsIn, MemoryOperation.wellFormed, MemoryAttributes.wellFormed,
    pure, bind, Except.bind, Except.pure, Except.mapError, thread]
  all_goals exact MachineState.writeMemoryValue_of_noninteger16 _ _ _ _ rfl

theorem shared_store_f32_forward (p : Params) (t : Tid) (s : MachineState)
    (op : Operand) (addr : MemoryOperand) (raw : BitVec 64) (x : ℝ) (access : MemoryAccess SymbolicByte)
    (hp : s.memoryPointer geometry (coord t) addr = .ok raw)
    (hv : s.operand geometry (coord t) op = .ok (.real .f32 x))
    (ha : MachineState.makeMemoryAccess (memory p) (thread t) .sharedCTA raw
      ⟨4, by decide, realBytes .f32 x⟩ 4 = .ok access)
    (hwr : ordinaryStoreWritable access.footprint.space = true)
    (hparm : MachineState.checkEntryParameterWrite (memory p) (thread t) access.footprint = .ok ()) :
    s.evalStore geometry (coord t) (memory p) ⟨.float .f32, .sharedCTA, ⟨.weak, none, .generic⟩, op, addr⟩ =
      .ok ((s.emitMemory geometry (coord t)
        ⟨.gpuThread (thread t), .store, ⟨.weak, none, .generic⟩, none, some access⟩).advance) := by
  have typed : MachineState.requireTransferType (.float .f32) (.real .f32 x) = .ok (.real .f32 x) := rfl
  have enc : encodeMemoryValue (.float .f32) (.real .f32 x) =
      some (⟨4, by decide, realBytes .f32 x⟩ : EncodedScalar) := rfl
  dsimp only [thread] at ha hparm
  simp only [MachineState.evalStore, hp, bind, Except.bind, hv, typed, enc]
  simp [ha, hwr, hparm, thread, ordinaryMemorySemanticsIn, MemoryOperation.wellFormed,
    MemoryAttributes.wellFormed, pure, Except.pure]

theorem shared_load_f32_backward (p : Params) (t : Tid) (O : Oracle) (s next : MachineState)
    (dst : Register) (addr : MemoryOperand)
    (h : s.evalLoad geometry (coord t) (memory p) O
      ⟨.float .f32, .sharedCTA, ⟨.weak, none, .generic⟩, dst, addr⟩ = .ok next) :
    ∃ (raw : BitVec 64) (x : ℝ) (access : MemoryAccess SymbolicByte),
      s.memoryPointer geometry (coord t) addr = .ok raw ∧
      O s.query = .scalar (.real .f32 x) ∧
      MachineState.makeMemoryAccess (memory p) (thread t) .sharedCTA raw
        ⟨4, by decide, realBytes .f32 x⟩ 4 = .ok access ∧
      next = ({(s.emitMemory geometry (coord t)
        ⟨.gpuThread (thread t), .load, ⟨.weak, none, .generic⟩, some access, none⟩).advance
        with query := s.query + 1}).write dst (.real .f32 x) := by
  obtain ⟨raw, value, encoded, access, hr, ho, ht, he, _, _, haccess, _, _, hn⟩ :=
    MachineState.evalLoad_data_provenance s next geometry (coord t) (memory p) O _ h
  have ord := shared_f32_ordinary p t raw
  dsimp [thread] at ord
  have oracleRead := MachineState.readLoadValue_oracle_of_nonparam
    (memory p) (thread t) O s.query .sharedCTA raw (.float .f32) value (by decide) ord ho
  obtain ⟨x, rfl⟩ := RealMemory.real32_shape value ht
  change some (⟨4, by decide, realBytes .f32 x⟩ : EncodedScalar) = some encoded at he
  cases he
  have cursor : s.loadNextQuery geometry (coord t) (memory p)
      ⟨.float .f32, .sharedCTA, ⟨.weak, none, .generic⟩, dst, addr⟩ = s.query + 1 := by
    unfold MachineState.loadNextQuery
    simp only [show AddressSpace.sharedCTA ≠ .param by decide, ↓reduceIte]
    change s.memoryPointer geometry (coord t) addr = .ok raw at hr
    rw [hr]
    simp [MachineState.inputNextQuery, ord]
  rw [cursor] at hn
  have hwm : next = ({(s.emitMemory geometry (coord t)
      ⟨.gpuThread (thread t), .load, ⟨.weak, none, .generic⟩, some access, none⟩).advance
      with query := s.query + 1}).write dst (.real .f32 x) := by
    rw [hn]
    exact MachineState.writeMemoryValue_of_noninteger16 _ _ _ _ rfl
  exact ⟨raw, x, access, hr, oracleRead, haccess, hwm⟩

theorem shared_store_f32_backward (p : Params) (t : Tid) (s next : MachineState)
    (op : Operand) (addr : MemoryOperand) (x : ℝ)
    (hv : s.operand geometry (coord t) op = .ok (.real .f32 x))
    (h : s.evalStore geometry (coord t) (memory p)
      ⟨.float .f32, .sharedCTA, ⟨.weak, none, .generic⟩, op, addr⟩ = .ok next) :
    ∃ (raw : BitVec 64) (access : MemoryAccess SymbolicByte),
      s.memoryPointer geometry (coord t) addr = .ok raw ∧
      MachineState.makeMemoryAccess (memory p) (thread t) .sharedCTA raw
        ⟨4, by decide, realBytes .f32 x⟩ 4 = .ok access ∧
      next = (s.emitMemory geometry (coord t)
        ⟨.gpuThread (thread t), .store, ⟨.weak, none, .generic⟩, none, some access⟩).advance := by
  obtain ⟨raw, actual, encoded, access, hr, hactual, _, he, _, _, _, _, haccess, _, _, _, hn⟩ :=
    MachineState.evalStore_data_provenance s next geometry (coord t) (memory p) _ h
  have eq : actual = .real .f32 x := Except.ok.inj (hactual.symm.trans hv)
  subst actual
  change some (⟨4, by decide, realBytes .f32 x⟩ : EncodedScalar) = some encoded at he
  cases he
  exact ⟨raw, access, hr, haccess, hn⟩

theorem global_f32_access (p : Params) (t : Tid) (b : Buffer)
    (hbound : ∀ buffer, p.base buffer + 256 ≤ 2^64) (halign : p.base b % 4 = 0)
    (hdisj : ∀ first last, first ≠ last →
      p.base first + 256 ≤ p.base last ∨ p.base last + 256 ≤ p.base first)
    (tid : Tid) (x : ℝ) :
    MachineState.makeMemoryAccess (memory p) (thread t) .global
      (BitVec.ofNat 64 (p.base b + 4 * tid.val))
      ⟨4, by decide, realBytes .f32 x⟩ 4 =
      .ok ⟨⟨.global 0, BitVec.ofNat 64 (p.base b + 4 * tid.val), 4, by decide,
        by have h := tid.isLt; have hb := hbound b; simp only [BitVec.toNat_ofNat]; rw [Nat.mod_eq_of_lt (by omega : p.base b + 4 * tid.val < 2^64)]; omega⟩,
        realBytes .f32 x⟩ := by
  have htid := tid.isLt
  have hb := hbound b
  have hlt64 : p.base b + 4 * tid.val < 2^64 := by omega
  have hmod : (p.base b + 4 * tid.val) % 2^64 = p.base b + 4 * tid.val := Nat.mod_eq_of_lt hlt64
  apply MachineState.makeMemoryAccess_of_valid (hinput := by rfl)
    (address := ⟨.global 0, BitVec.ofNat 64 (p.base b + 4 * tid.val)⟩)
  · simp [memory, AddressModel.resolve, AddressModel.directTarget, AddressWidths.forSpace,
      truncate64, thread, geometry, coord, LaunchGeometry.threadId]
  · decide
  · simp [BitVec.toNat_ofNat]; omega
  · simp [BitVec.toNat_ofNat]; omega
  · intro i
    have hi : i.val < 4 := i.isLt
    have hi64 : i.val % 18446744073709551616 = i.val := Nat.mod_eq_of_lt (by omega)
    simp [memory, AddressModel.resolve, AddressModel.directTarget,
      AddressWidths.forSpace, truncate64, thread, geometry, coord, LaunchGeometry.threadId,
      Footprint.byteAt, BitVec.add_def, BitVec.toNat_ofNat, hi64]
  · intro i
    have hi : i.val < 4 := i.isLt
    have hlt256 : 4 * tid.val + i.val < 256 := by omega
    have hltSum64 : (p.base b + 4 * tid.val + i.val) % 18446744073709551616 =
        p.base b + (4 * tid.val + i.val) := by
      rw [Nat.add_assoc]; exact Nat.mod_eq_of_lt (by omega)
    have hlay := memory_global_buffer p hbound hdisj b (4 * tid.val + i.val) hlt256
    simp only [Footprint.byteAt, BitVec.toNat_ofNat, hmod]
    rw [Nat.add_assoc, hlay]
    rfl


theorem space_f32_ordinary (p : Params) (t : Tid) (space : AddressSpace)
    (hspace : space = .sharedCTA ∨ space = .global) (raw : BitVec 64) :
    (memory p).addressing.entryParameterAddress (thread t) space raw = .ok none := by
  rcases hspace with rfl | rfl
  · exact shared_f32_ordinary p t raw
  · exact global_f32_ordinary p t raw

theorem mem_load_f32_forward (p : Params) (t : Tid) (space : AddressSpace)
    (hspace : space = .sharedCTA ∨ space = .global) (hne : space ≠ .param)
    (O : Oracle) (s : MachineState)
    (dst : Register) (addr : MemoryOperand) (raw : BitVec 64) (x : ℝ)
    (access : MemoryAccess SymbolicByte)
    (hp : s.memoryPointer geometry (coord t) addr = .ok raw)
    (ho : O s.query = .scalar (.real .f32 x))
    (ha : MachineState.makeMemoryAccess (memory p) (thread t) space raw
      ⟨4, by decide, realBytes .f32 x⟩ 4 = .ok access) :
    s.evalLoad geometry (coord t) (memory p) O ⟨.float .f32, space, ⟨.weak, none, .generic⟩, dst, addr⟩ =
      .ok (({(s.emitMemory geometry (coord t)
        ⟨.gpuThread (thread t), .load, ⟨.weak, none, .generic⟩, some access, none⟩).advance
        with query := s.query + 1}).write dst (.real .f32 x)) := by
  have ord := space_f32_ordinary p t space hspace raw
  dsimp [thread] at ord ha
  simp only [MachineState.evalLoad, hp]
  simp [MachineState.readLoadValue, MachineState.loadNextQuery, hp, hne, ord,
    MachineState.inputNextQuery, MachineState.readOracle, MachineState.requireLoadType,
    MachineState.requireType, ScalarType.accepts, encodeMemoryValue, FloatFormat.bytes, ha, ho,
    ordinaryMemorySemanticsIn, MemoryOperation.wellFormed, MemoryAttributes.wellFormed,
    pure, bind, Except.bind, Except.pure, Except.mapError, thread]
  all_goals exact MachineState.writeMemoryValue_of_noninteger16 _ _ _ _ rfl

theorem step_ld_f32 (P : List Instruction) (p : Params) (profile : MachineProfile)
    (t : Tid) (space : AddressSpace) (hspace : space = .sharedCTA ∨ space = .global)
    (hne : space ≠ .param) (O : Oracle) (s : MachineState)
    (dst : Register) (addr : MemoryOperand) (raw : BitVec 64) (x : ℝ)
    (access : MemoryAccess SymbolicByte)
    (hs : s.status = .running)
    (hf : P[s.pc]? = some ⟨none, .load ⟨.float .f32, space, ⟨.weak, none, .generic⟩, dst, addr⟩⟩)
    (hp : s.memoryPointer geometry (coord t) addr = .ok raw)
    (ho : O s.query = .scalar (.real .f32 x))
    (ha : MachineState.makeMemoryAccess (memory p) (thread t) space raw
      ⟨4, by decide, realBytes .f32 x⟩ 4 = .ok access) :
    MachineState.tick P geometry (coord t) profile (memory p) O s =
      ({(s.emitMemory geometry (coord t)
        ⟨.gpuThread (thread t), .load, ⟨.weak, none, .generic⟩, some access, none⟩).advance
        with query := s.query + 1}).write dst (.real .f32 x) := by
  simp only [MachineState.tick, hs, hf, MachineState.step, MachineState.evalOpcode,
    mem_load_f32_forward p t space hspace hne O s dst addr raw x access hp ho ha]

theorem mem_store_f32_forward (p : Params) (t : Tid) (space : AddressSpace)
    (hspace : space = .sharedCTA ∨ space = .global)
    (s : MachineState) (op : Operand) (addr : MemoryOperand) (raw : BitVec 64) (x : ℝ)
    (access : MemoryAccess SymbolicByte)
    (hp : s.memoryPointer geometry (coord t) addr = .ok raw)
    (hv : s.operand geometry (coord t) op = .ok (.real .f32 x))
    (ha : MachineState.makeMemoryAccess (memory p) (thread t) space raw
      ⟨4, by decide, realBytes .f32 x⟩ 4 = .ok access)
    (hwr : ordinaryStoreWritable access.footprint.space = true)
    (hparm : MachineState.checkEntryParameterWrite (memory p) (thread t) access.footprint = .ok ()) :
    s.evalStore geometry (coord t) (memory p) ⟨.float .f32, space, ⟨.weak, none, .generic⟩, op, addr⟩ =
      .ok ((s.emitMemory geometry (coord t)
        ⟨.gpuThread (thread t), .store, ⟨.weak, none, .generic⟩, none, some access⟩).advance) := by
  have typed : MachineState.requireTransferType (.float .f32) (.real .f32 x) = .ok (.real .f32 x) := rfl
  have enc : encodeMemoryValue (.float .f32) (.real .f32 x) =
      some (⟨4, by decide, realBytes .f32 x⟩ : EncodedScalar) := rfl
  dsimp only [thread] at ha hparm
  rcases hspace with rfl | rfl <;>
    simp only [MachineState.evalStore, hp, bind, Except.bind, hv, typed, enc] <;>
    simp [ha, hwr, hparm, thread, ordinaryMemorySemanticsIn, MemoryOperation.wellFormed,
      MemoryAttributes.wellFormed, pure, Except.pure]

theorem step_st_f32 (P : List Instruction) (p : Params) (profile : MachineProfile)
    (t : Tid) (space : AddressSpace) (hspace : space = .sharedCTA ∨ space = .global)
    (s : MachineState)
    (op : Operand) (addr : MemoryOperand) (raw : BitVec 64) (x : ℝ)
    (access : MemoryAccess SymbolicByte)
    (hs : s.status = .running)
    (hf : P[s.pc]? = some ⟨none, .store ⟨.float .f32, space, ⟨.weak, none, .generic⟩, op, addr⟩⟩)
    (hp : s.memoryPointer geometry (coord t) addr = .ok raw)
    (hv : s.operand geometry (coord t) op = .ok (.real .f32 x))
    (ha : MachineState.makeMemoryAccess (memory p) (thread t) space raw
      ⟨4, by decide, realBytes .f32 x⟩ 4 = .ok access)
    (hwr : ordinaryStoreWritable access.footprint.space = true)
    (hparm : MachineState.checkEntryParameterWrite (memory p) (thread t) access.footprint = .ok ()) :
    MachineState.tick P geometry (coord t) profile (memory p) O s =
      (s.emitMemory geometry (coord t)
        ⟨.gpuThread (thread t), .store, ⟨.weak, none, .generic⟩, none, some access⟩).advance := by
  simp only [MachineState.tick, hs, hf, MachineState.step, MachineState.evalOpcode,
    mem_store_f32_forward p t space hspace s op addr raw x access hp hv ha hwr hparm]

theorem mem_load_f32_backward (p : Params) (t : Tid) (space : AddressSpace)
    (hspace : space = .sharedCTA ∨ space = .global) (hne : space ≠ .param)
    (O : Oracle) (s next : MachineState) (dst : Register) (addr : MemoryOperand)
    (h : s.evalLoad geometry (coord t) (memory p) O
      ⟨.float .f32, space, ⟨.weak, none, .generic⟩, dst, addr⟩ = .ok next) :
    ∃ (raw : BitVec 64) (x : ℝ) (access : MemoryAccess SymbolicByte),
      s.memoryPointer geometry (coord t) addr = .ok raw ∧
      O s.query = .scalar (.real .f32 x) ∧
      MachineState.makeMemoryAccess (memory p) (thread t) space raw
        ⟨4, by decide, realBytes .f32 x⟩ 4 = .ok access ∧
      next = ({(s.emitMemory geometry (coord t)
        ⟨.gpuThread (thread t), .load, ⟨.weak, none, .generic⟩, some access, none⟩).advance
        with query := s.query + 1}).write dst (.real .f32 x) := by
  obtain ⟨raw, value, encoded, access, hr, ho, ht, he, _, _, haccess, _, _, hn⟩ :=
    MachineState.evalLoad_data_provenance s next geometry (coord t) (memory p) O _ h
  have ord := space_f32_ordinary p t space hspace raw
  dsimp [thread] at ord
  have oracleRead := MachineState.readLoadValue_oracle_of_nonparam
    (memory p) (thread t) O s.query space raw (.float .f32) value hne ord ho
  obtain ⟨x, rfl⟩ := RealMemory.real32_shape value ht
  change some (⟨4, by decide, realBytes .f32 x⟩ : EncodedScalar) = some encoded at he
  cases he
  have cursor : s.loadNextQuery geometry (coord t) (memory p)
      ⟨.float .f32, space, ⟨.weak, none, .generic⟩, dst, addr⟩ = s.query + 1 := by
    unfold MachineState.loadNextQuery
    simp only [hne, ↓reduceIte]
    change s.memoryPointer geometry (coord t) addr = .ok raw at hr
    rw [hr]
    simp [MachineState.inputNextQuery, ord]
  rw [cursor] at hn
  have hwm : next = ({(s.emitMemory geometry (coord t)
      ⟨.gpuThread (thread t), .load, ⟨.weak, none, .generic⟩, some access, none⟩).advance
      with query := s.query + 1}).write dst (.real .f32 x) := by
    rw [hn]
    exact MachineState.writeMemoryValue_of_noninteger16 _ _ _ _ rfl
  exact ⟨raw, x, access, hr, oracleRead, haccess, hwm⟩

theorem mem_store_f32_backward (p : Params) (t : Tid) (space : AddressSpace)
    (s next : MachineState) (op : Operand) (addr : MemoryOperand) (x : ℝ)
    (hv : s.operand geometry (coord t) op = .ok (.real .f32 x))
    (h : s.evalStore geometry (coord t) (memory p)
      ⟨.float .f32, space, ⟨.weak, none, .generic⟩, op, addr⟩ = .ok next) :
    ∃ (raw : BitVec 64) (access : MemoryAccess SymbolicByte),
      s.memoryPointer geometry (coord t) addr = .ok raw ∧
      MachineState.makeMemoryAccess (memory p) (thread t) space raw
        ⟨4, by decide, realBytes .f32 x⟩ 4 = .ok access ∧
      next = (s.emitMemory geometry (coord t)
        ⟨.gpuThread (thread t), .store, ⟨.weak, none, .generic⟩, none, some access⟩).advance := by
  obtain ⟨raw, actual, encoded, access, hr, hactual, _, he, _, _, _, _, haccess, _, _, _, hn⟩ :=
    MachineState.evalStore_data_provenance s next geometry (coord t) (memory p) _ h
  have eq : actual = .real .f32 x := Except.ok.inj (hactual.symm.trans hv)
  subst actual
  change some (⟨4, by decide, realBytes .f32 x⟩ : EncodedScalar) = some encoded at he
  cases he
  exact ⟨raw, access, hr, haccess, hn⟩


theorem step_bfly_triple (P : List Instruction) (p : Params) (profile : MachineProfile)
    (t : Tid) (O : Oracle) (s : MachineState)
    (rShfl pDst rIn rOff rClamp rMask rOther rAcc rCur : Register)
    (x y : ℝ) (offVal clVal memVal : BitVec 32)
    (hne_cur : rCur ≠ rShfl) (hne_cur_p : rCur ≠ pDst) (hne_cur_o : rCur ≠ rOther)
    (hne_shfl_p : rShfl ≠ pDst)
    (hs : s.status = .running)
    (hf0 : P[s.pc]? = some ⟨none, .shuffle ⟨.butterfly, rShfl, some pDst, .register rIn, .register rOff, .register rClamp, .register rMask⟩⟩)
    (hf1 : P[s.pc + 1]? = some ⟨none, .scalar (.move (.raw .w32) rOther (.register rShfl))⟩)
    (hf2 : P[s.pc + 2]? = some ⟨none, .scalar (.realBinary .add .f32 ⟨none, .precise, false, false⟩ rAcc (.register rCur) (.register rOther))⟩)
    (hin : s.registers rIn = some (.real .f32 x))
    (hcur : s.registers rCur = some (.real .f32 x))
    (hoff : s.registers rOff = some (.bits 32 offVal))
    (hcl : s.registers rClamp = some (.bits 32 clVal))
    (hmem : s.registers rMask = some (.bits 32 memVal))
    (ho : O s.query = .scalar (.real .f32 y)) :
    let control : ShuffleControl := ⟨offVal, clVal, memVal⟩
    let valid := (shufflePartner .butterfly (thread t).lane control).2
    let ev : Event SymbolicByte :=
      ⟨.program ⟨thread t, s.instruction, 0, 0⟩,
        .shuffle ⟨.butterfly, control, .real .f32 x, .real .f32 y⟩⟩
    let s1 := (({ s.advance with query := s.query + 1, events := s.events ++ [ev] }.write rShfl (.real .f32 y)).write pDst (.predicate valid))
    let s2 := s1.advance.write rOther (.real .f32 y)
    let s3 := s2.advance.write rAcc (.real .f32 (x + y))
    MachineState.tick P geometry (coord t) profile (memory p) O
      (MachineState.tick P geometry (coord t) profile (memory p) O
        (MachineState.tick P geometry (coord t) profile (memory p) O s)) = s3 := by
  dsimp only
  have ht0 := step_shfl_real P p profile t O s .butterfly rShfl pDst rIn rOff rClamp rMask x y offVal clVal memVal
    hs hf0 hin hoff hcl hmem ho
  dsimp only at ht0
  let ev : Event SymbolicByte := ⟨.program ⟨thread t, s.instruction, 0, 0⟩,
    .shuffle ⟨.butterfly, ⟨offVal, clVal, memVal⟩, .real .f32 x, .real .f32 y⟩⟩
  let s1 := (({ s.advance with query := s.query + 1, events := s.events ++ [ev] }.write
    rShfl (.real .f32 y)).write pDst (.predicate (shufflePartner .butterfly (thread t).lane ⟨offVal, clVal, memVal⟩).2))
  have ht1 : MachineState.tick P geometry (coord t) profile (memory p) O s1 = s1.advance.write rOther (.real .f32 y) :=
    step_mov_b32_real P p profile t O s1 rOther rShfl y
      (by simp [s1, MachineState.write, MachineState.advance, hs])
      (by simp [s1, MachineState.write, MachineState.advance]; exact hf1)
      (by simp [s1, MachineState.write, PTX.put, hne_shfl_p])
  let s2 := s1.advance.write rOther (.real .f32 y)
  have ht2 : MachineState.tick P geometry (coord t) profile (memory p) O s2 = s2.advance.write rAcc (.real .f32 (x + y)) :=
    step_add_f32 P p profile t O s2 rAcc rCur rOther x y
      (by simp [s2, s1, MachineState.write, MachineState.advance, hs])
      (by simp [s2, s1, MachineState.write, MachineState.advance]; rw [Nat.add_assoc]; exact hf2)
      (by simp [s2, s1, MachineState.write, MachineState.advance, PTX.put, hne_cur, hne_cur_p, hne_cur_o, hcur])
      (by simp [s2, MachineState.write, PTX.put])
  change MachineState.tick P geometry (coord t) profile (memory p) O
      (MachineState.tick P geometry (coord t) profile (memory p) O
        (MachineState.tick P geometry (coord t) profile (memory p) O s)) =
      s2.advance.write rAcc (.real .f32 (x + y))
  have h12 : MachineState.tick P geometry (coord t) profile (memory p) O
      (MachineState.tick P geometry (coord t) profile (memory p) O s) =
      MachineState.tick P geometry (coord t) profile (memory p) O s1 :=
    congrArg (MachineState.tick P geometry (coord t) profile (memory p) O) ht0
  have h123 : MachineState.tick P geometry (coord t) profile (memory p) O
      (MachineState.tick P geometry (coord t) profile (memory p) O
        (MachineState.tick P geometry (coord t) profile (memory p) O s)) =
      MachineState.tick P geometry (coord t) profile (memory p) O s2 := by
    rw [h12, ht1]
  rw [h123, ht2]

end Cutlass.Bug0007CtaReduce
