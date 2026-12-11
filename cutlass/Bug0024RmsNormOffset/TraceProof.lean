import cutlass.Bug0024RmsNormOffset.StepRules

namespace Cutlass.Bug0024RmsNormOffset
open PTX.Model
set_option maxHeartbeats 400000

private theorem write_registers (s : MachineState) (r : Register) (v : Scalar) :
    (s.write r v).registers = PTX.put s.registers r (some v) := rfl
private theorem advance_registers (s : MachineState) :
    s.advance.registers = s.registers := rfl
private theorem emitMemory_registers (s : MachineState) (g : LaunchGeometry) (c : ThreadCoord g)
    (op : MemoryOperation SymbolicByte) :
    (s.emitMemory g c op).registers = s.registers := rfl
private theorem write_query (s : MachineState) (r : Register) (v : Scalar) :
    (s.write r v).query = s.query := rfl
private theorem advance_query (s : MachineState) :
    s.advance.query = s.query := rfl
private theorem emitMemory_query (s : MachineState) (g : LaunchGeometry) (c : ThreadCoord g)
    (op : MemoryOperation SymbolicByte) :
    (s.emitMemory g c op).query = s.query := rfl
private theorem write_events (s : MachineState) (r : Register) (v : Scalar) :
    (s.write r v).events = s.events := rfl
private theorem advance_events (s : MachineState) :
    s.advance.events = s.events := rfl
private theorem emitMemory_events (s : MachineState) (g : LaunchGeometry) (c : ThreadCoord g)
    (op : MemoryOperation SymbolicByte) :
    (s.emitMemory g c op).events =
      s.events ++ [⟨.program ⟨g.threadId c, s.instruction, 0, 0⟩, .memory op⟩] := rfl
private theorem write_instruction (s : MachineState) (r : Register) (v : Scalar) :
    (s.write r v).instruction = s.instruction := rfl
private theorem advance_instruction (s : MachineState) :
    s.advance.instruction = s.instruction + 1 := rfl
private theorem emitMemory_instruction (s : MachineState) (g : LaunchGeometry) (c : ThreadCoord g)
    (op : MemoryOperation SymbolicByte) :
    (s.emitMemory g c op).instruction = s.instruction := rfl
private theorem write_status (s : MachineState) (r : Register) (v : Scalar) :
    (s.write r v).status = s.status := rfl
private theorem advance_status (s : MachineState) :
    s.advance.status = s.status := rfl
private theorem emitMemory_status (s : MachineState) (g : LaunchGeometry) (c : ThreadCoord g)
    (op : MemoryOperation SymbolicByte) :
    (s.emitMemory g c op).status = s.status := rfl

local macro "reg_step" : tactic =>
  `(tactic| (simp only [write_registers, advance_registers, emitMemory_registers,
    put_self, put_ne, ne_eq, Nat.reduceEqDiff, not_false_eq_true]; try rfl))

def startEvent (b : Cta) (l : Lane) : Event SymbolicByte :=
  ⟨.program ⟨thread b l, 0, 0, 0⟩, .threadStart⟩

def paramEvent64 (b : Cta) (l : Lane) (inst off : Nat) (hoff : off + 8 ≤ 24) (v : BitVec 64) :
    Event SymbolicByte :=
  ⟨.program ⟨thread b l, inst, 0, 0⟩,
   .memory ⟨.gpuThread (thread b l), .load, ⟨.weak, none, .generic⟩,
     some (paramAccess64 off hoff v), none⟩⟩

def paramEvent32 (b : Cta) (l : Lane) (inst off : Nat) (hoff : off + 4 ≤ 24) (v : BitVec 32) :
    Event SymbolicByte :=
  ⟨.program ⟨thread b l, inst, 0, 0⟩,
   .memory ⟨.gpuThread (thread b l), .load, ⟨.weak, none, .generic⟩,
     some (paramAccess32 off hoff v), none⟩⟩

noncomputable def loadGlobalEvent (p : Params) (b : Cta) (l : Lane) (buf : Buffer)
    (hb : p.base buf + 8 ≤ 2^64) (inst : Nat) (v : ℝ) : Event SymbolicByte :=
  ⟨.program ⟨thread b l, inst, 0, 0⟩,
   .memory ⟨.gpuThread (thread b l), .load, ⟨.weak, none, .generic⟩,
     some (globalAccessF32 p buf l hb v), none⟩⟩

noncomputable def shflEventScalar (b : Cta) (l : Lane) (inst : Nat) (inVal : ℝ) (outVal : Scalar) :
    Event SymbolicByte :=
  ⟨.program ⟨thread b l, inst, 0, 0⟩,
   .shuffle ⟨.butterfly, ⟨1, 31, 3⟩, .real .f32 inVal, outVal⟩⟩

noncomputable def shflEvent (b : Cta) (l : Lane) (inst : Nat) (inVal outVal : ℝ) :
    Event SymbolicByte :=
  shflEventScalar b l inst inVal (.real .f32 outVal)

noncomputable def storeGlobalEvent (p : Params) (b : Cta) (l : Lane) (buf : Buffer)
    (hb : p.base buf + 8 ≤ 2^64) (inst : Nat) (v : ℝ) : Event SymbolicByte :=
  ⟨.program ⟨thread b l, inst, 0, 0⟩,
   .memory ⟨.gpuThread (thread b l), .store, ⟨.weak, none, .generic⟩,
     none, some (globalAccessF32 p buf l hb v)⟩⟩

def exitEvent (b : Cta) (l : Lane) (inst : Nat) : Event SymbolicByte :=
  ⟨.program ⟨thread b l, inst, 0, 0⟩, .threadExit⟩

noncomputable def threadOutput (val partnerSq : ℝ) : ℝ :=
  val * (Real.sqrt ((val * val + partnerSq) * ((1 / 2 : ℚ) : ℝ) + ((1 : ℚ) : ℝ)))⁻¹

noncomputable def fixedThreadEventsGen (p : Params) (noWrap : ∀ buf, p.base buf + 8 ≤ 2^64)
    (b : Cta) (l : Lane) (val : ℝ) (outScalar : Scalar) (partnerSq : ℝ) : List (Event SymbolicByte) :=
  [ startEvent b l
  , paramEvent64 b l 1 0 (by decide) (BitVec.ofNat 64 p.xPtr)
  , paramEvent64 b l 2 8 (by decide) (BitVec.ofNat 64 p.outPtr)
  , paramEvent32 b l 3 16 (by decide) p.rowsPerBlock
  , paramEvent32 b l 4 20 (by decide) p.N
  , loadGlobalEvent p b l (Buffer.inFor b) (noWrap (Buffer.inFor b)) 15 val
  , shflEventScalar b l 21 (val * val) outScalar
  , storeGlobalEvent p b l (Buffer.outFor b) (noWrap (Buffer.outFor b)) 28 (threadOutput val partnerSq)
  , exitEvent b l 29 ]

noncomputable def fixedThreadEvents (p : Params) (noWrap : ∀ buf, p.base buf + 8 ≤ 2^64)
    (b : Cta) (l : Lane) (val partnerSq : ℝ) : List (Event SymbolicByte) :=
  fixedThreadEventsGen p noWrap b l val (.real .f32 partnerSq) partnerSq

noncomputable def buggyOverflowThreadEvents (noWrap : ∀ buf, overflowParams.base buf + 8 ≤ 2^64)
    (b : Cta) (l : Lane) (val partnerSq : ℝ) : List (Event SymbolicByte) :=
  [ startEvent b l
  , paramEvent64 b l 1 0 (by decide) (BitVec.ofNat 64 overflowParams.xPtr)
  , paramEvent64 b l 2 8 (by decide) (BitVec.ofNat 64 overflowParams.outPtr)
  , paramEvent32 b l 3 16 (by decide) overflowParams.rowsPerBlock
  , paramEvent32 b l 4 20 (by decide) overflowParams.N
  , loadGlobalEvent overflowParams b l .in0 (noWrap .in0) 16 val
  , shflEvent b l 22 (val * val) partnerSq
  , storeGlobalEvent overflowParams b l .out0 (noWrap .out0) 29 (threadOutput val partnerSq)
  , exitEvent b l 30 ]

private theorem inFor_base (p : Params) (b : Cta) :
    p.base (Buffer.inFor b) = p.xPtr + b.val * (4 * p.stride) := by
  fin_cases b <;> simp [Buffer.inFor, Params.base]

private theorem outFor_base (p : Params) (b : Cta) :
    p.base (Buffer.outFor b) = p.outPtr + b.val * (4 * p.stride) := by
  fin_cases b <;> simp [Buffer.outFor, Params.base]

private theorem tick_eq_run_succ (P : List Instruction) (p : Params) (profile : MachineProfile)
    (b : Cta) (l : Lane) (O : Oracle) (k : Nat) :
    MachineState.run P geometry (coord b l) profile (memory p) O (k + 1) =
      MachineState.tick P geometry (coord b l) profile (memory p) O
        (MachineState.run P geometry (coord b l) profile (memory p) O k) := rfl

private theorem load_f32_from_exit (P : List Instruction) (p : Params) (profile : MachineProfile)
    (b : Cta) (l : Lane) (O : Oracle) (steps idx : Nat) (buf : Buffer) (dst src : Register)
    (noWrap : ∀ buf, p.base buf + 8 ≤ 2^64) (aligned : ∀ buf, p.base buf % 4 = 0)
    (disjoint : ∀ first last, first ≠ last →
      p.base first + 8 ≤ p.base last ∨ p.base last + 8 ≤ p.base first)
    (hexit : (MachineState.run P geometry (coord b l) profile (memory p) O steps).status = .exited)
    (s : MachineState) (hrun : MachineState.run P geometry (coord b l) profile (memory p) O idx = s)
    (hs : s.status = .running)
    (hf : P[s.pc]? = some ⟨none, .load ⟨.float .f32, .global, ⟨.weak, none, .generic⟩, dst, ⟨.register src, 0⟩⟩⟩)
    (hr : s.registers src = some (.bits 64 (BitVec.ofNat 64 (p.base buf + 4 * l.val)))) :
    ∃ v : ℝ, O s.query = .scalar (.real .f32 v) ∧
      MachineState.run P geometry (coord b l) profile (memory p) O (idx + 1) =
        ({ (s.emitMemory geometry (coord b l)
            ⟨.gpuThread (thread b l), .load, ⟨.weak, none, .generic⟩,
              some (globalAccessF32 p buf l (noWrap buf) v), none⟩).advance
          with query := s.query + 1 }).write dst (.real .f32 v) := by
  have hlt : idx < steps :=
    MachineState.running_index_before_exit P geometry (coord b l) profile (memory p) O steps idx hexit
      (by simpa [hrun] using hs)
  obtain ⟨next, hev, _⟩ := MachineState.run_unconditional_load_success_of_exit
    P geometry (coord b l) profile (memory p) O steps idx
    ⟨.float .f32, .global, ⟨.weak, none, .generic⟩, dst, ⟨.register src, 0⟩⟩
    hexit hlt (by simpa [hrun] using hs) (by simpa [hrun] using hf)
  rw [hrun] at hev
  obtain ⟨raw, value, _, _, hptr, hread, htype, _, _, _, _, _, _, _⟩ :=
    MachineState.evalLoad_data_provenance s next geometry (coord b l) (memory p) O _ hev
  have hp : s.memoryPointer geometry (coord b l) ⟨.register src, 0⟩ =
      .ok (BitVec.ofNat 64 (p.base buf + 4 * l.val)) := by
    simp [MachineState.memoryPointer, MachineState.pointerBits, MachineState.operand, hr,
      bind, Except.bind, pure, Except.pure]
  have hraw : raw = BitVec.ofNat 64 (p.base buf + 4 * l.val) := by
    have : Except.ok raw = Except.ok (BitVec.ofNat 64 (p.base buf + 4 * l.val)) := hptr.symm.trans hp
    injection this
  subst hraw
  have ord := global_not_param p b l (BitVec.ofNat 64 (p.base buf + 4 * l.val))
  dsimp [thread] at ord
  have hO := MachineState.readLoadValue_oracle_of_nonparam
    (memory p) (geometry.threadId (coord b l)) O s.query .global
    (BitVec.ofNat 64 (p.base buf + 4 * l.val)) (.float .f32) value (by decide) ord hread
  cases value with
  | real fmt v =>
    have hfmt : fmt = .f32 := (by simpa [ScalarType.acceptsMemoryRead, ScalarType.accepts] using htype : FloatFormat.f32 = fmt).symm
    subst hfmt
    refine ⟨v, hO, ?_⟩
    rw [tick_eq_run_succ, hrun]
    exact step_global_load_f32_forward P p profile b l O s buf l dst src noWrap aligned disjoint v hs hf hr hO
  | bits _ _ | predicate _ | packedReal _ _ _ =>
    simp [ScalarType.acceptsMemoryRead, ScalarType.accepts] at htype

private theorem step_shfl_bfly_gen (P : List Instruction) (p : Params) (profile : MachineProfile)
    (b : Cta) (l : Lane) (O : Oracle) (s : MachineState)
    (dst pDst input offset clamp members : Register) (x : ℝ) (outScalar : Scalar)
    (hs : s.status = .running)
    (hf : P[s.pc]? = some ⟨none, .shuffle ⟨.butterfly, dst, some pDst, .register input,
      .register offset, .register clamp, .register members⟩⟩)
    (hin : s.registers input = some (.real .f32 x))
    (hoff : s.registers offset = some (.bits 32 1))
    (hcl : s.registers clamp = some (.bits 32 31))
    (hmem : s.registers members = some (.bits 32 3))
    (hsw : shuffleWord outScalar)
    (hO : O s.query = .scalar outScalar) :
    let ev : Event SymbolicByte :=
      ⟨.program ⟨thread b l, s.instruction, 0, 0⟩,
       .shuffle ⟨.butterfly, ⟨1, 31, 3⟩, .real .f32 x, outScalar⟩⟩
    MachineState.tick P geometry (coord b l) profile (memory p) O s =
      (({ s.advance with query := s.query + 1, events := s.events ++ [ev] }).write
        dst outScalar).write
        pDst (.predicate (shufflePartner .butterfly (thread b l).lane ⟨1, 31, 3⟩).2) := by
  have hswx : shuffleWord (.real .f32 x) := Or.inl rfl
  simp [MachineState.tick, hs, hf, MachineState.step, MachineState.evalOpcode,
    MachineState.evalShuffle, MachineState.operand, hin, hoff, hcl, hmem,
    MachineState.bits, MachineState.readOracle, hO, hswx, hsw,
    thread, bind, Except.bind, pure, Except.pure]

private theorem step_mov_raw32_gen (P : List Instruction) (p : Params) (profile : MachineProfile)
    (b : Cta) (l : Lane) (O : Oracle) (s : MachineState) (dst src : Register) (v : Scalar)
    (hs : s.status = .running)
    (hf : P[s.pc]? = some ⟨none, .scalar (.move (.raw .w32) dst (.register src))⟩)
    (hr : s.registers src = some v)
    (hacc : MachineState.moveTypeAccepts (.raw .w32) v) :
    MachineState.tick P geometry (coord b l) profile (memory p) O s =
      s.advance.write dst v := by
  simp [MachineState.tick, hs, hf, MachineState.step, MachineState.evalOpcode,
    MachineState.evalScalar, MachineState.readMoveOperand, MachineState.operand, hr,
    MachineState.requireMoveType, hacc, MachineState.canonicalInteger16Word,
    MachineState.writeInputValue, MachineState.writeMemoryValue, MachineState.integer16Type,
    bind, Except.bind, pure, Except.pure]

private theorem step_real_add_f32_gen (P : List Instruction) (p : Params) (profile : MachineProfile)
    (b : Cta) (l : Lane) (O : Oracle) (s : MachineState) (dst r1 r2 : Register)
    (x1 x2 : ℝ) (v2 : Scalar)
    (hs : s.status = .running)
    (hf : P[s.pc]? = some ⟨none, .scalar (.realBinary .add .f32 ⟨none, .precise, false, false⟩ dst (.register r1) (.register r2))⟩)
    (h1 : s.registers r1 = some (.real .f32 x1)) (h2 : s.registers r2 = some v2)
    (hr2 : MachineState.real .f32 v2 = .ok x2) :
    MachineState.tick P geometry (coord b l) profile (memory p) O s =
      s.advance.write dst (.real .f32 (x1 + x2)) := by
  have hr1 : MachineState.real .f32 (.real .f32 x1) = .ok x1 := rfl
  simp [MachineState.tick, hs, hf, MachineState.step, MachineState.evalOpcode,
    MachineState.evalScalar, MachineState.operand, h1, h2, hr1, hr2,
    MachineState.saturateReal, realBinary, bind, Except.bind, pure, Except.pure]

private theorem shfl_f32_from_exit (P : List Instruction) (p : Params) (profile : MachineProfile)
    (b : Cta) (l : Lane) (O : Oracle) (steps idx : Nat)
    (dst pDst input offset clamp members : Register) (x : ℝ)
    (hexit : (MachineState.run P geometry (coord b l) profile (memory p) O steps).status = .exited)
    (s : MachineState) (hrun : MachineState.run P geometry (coord b l) profile (memory p) O idx = s)
    (hs : s.status = .running)
    (hf : P[s.pc]? = some ⟨none, .shuffle ⟨.butterfly, dst, some pDst, .register input,
      .register offset, .register clamp, .register members⟩⟩)
    (hin : s.registers input = some (.real .f32 x))
    (hoff : s.registers offset = some (.bits 32 1))
    (hcl : s.registers clamp = some (.bits 32 31))
    (hmem : s.registers members = some (.bits 32 3))
    (hnextMove : P[s.pc + 1]? = some ⟨none, .scalar (.move (.raw .w32) 5 (.register dst))⟩)
    (hnextAdd : P[s.pc + 2]? = some ⟨none, .scalar (.realBinary .add .f32 ⟨none, .precise, false, false⟩ 6 (.register 4) (.register 5))⟩)
    (hr4 : s.registers 4 = some (.real .f32 x))
    (hdst_ne4 : dst ≠ 4) (hpDst_ne4 : pDst ≠ 4) (hpDst_ne_dst : pDst ≠ dst) :
    ∃ (outScalar : Scalar) (y : ℝ),
      O s.query = .scalar outScalar ∧
      shuffleWord outScalar ∧
      MachineState.moveTypeAccepts (.raw .w32) outScalar ∧
      MachineState.real .f32 outScalar = .ok y := by
  have hlt : idx < steps :=
    MachineState.running_index_before_exit P geometry (coord b l) profile (memory p) O steps idx hexit
      (by simpa [hrun] using hs)
  obtain ⟨next, hev, hrun1⟩ := MachineState.run_unconditional_opcode_success_of_exit
    P geometry (coord b l) profile (memory p) O steps idx
    (.shuffle ⟨.butterfly, dst, some pDst, .register input, .register offset, .register clamp, .register members⟩)
    hexit hlt (by simpa [hrun] using hs) (by simpa [hrun] using hf)
  rw [hrun] at hev
  have hswx : shuffleWord (.real .f32 x) := Or.inl rfl
  cases hO : O s.query with
  | scalar val =>
    by_cases hsw : shuffleWord val
    · simp [MachineState.evalOpcode, MachineState.evalShuffle, MachineState.operand,
        hin, hoff, hcl, hmem, MachineState.bits, MachineState.readOracle, hO,
        hswx, hsw, bind, Except.bind, pure, Except.pure] at hev
      subst hev
      have hst1 : (MachineState.run P geometry (coord b l) profile (memory p) O (idx + 1)).status = .running := by
        rw [hrun1]; simp [MachineState.write, MachineState.advance, hs]
      have hlt1 : idx + 1 < steps :=
        MachineState.running_index_before_exit P geometry (coord b l) profile (memory p) O steps (idx + 1) hexit hst1
      have hpc1 : (MachineState.run P geometry (coord b l) profile (memory p) O (idx + 1)).pc = s.pc + 1 := by
        rw [hrun1]; simp [MachineState.write, MachineState.advance]
      obtain ⟨next2, hev2, hrun2⟩ := MachineState.run_unconditional_opcode_success_of_exit
        P geometry (coord b l) profile (memory p) O steps (idx + 1)
        (.scalar (.move (.raw .w32) 5 (.register dst))) hexit hlt1 hst1 (by rw [hpc1]; exact hnextMove)
      have hrdst : (MachineState.run P geometry (coord b l) profile (memory p) O (idx + 1)).registers dst =
          some val := by
        rw [hrun1]; simp [MachineState.write, put_self, put_ne, hpDst_ne_dst.symm]
      have hr4_1 : (MachineState.run P geometry (coord b l) profile (memory p) O (idx + 1)).registers 4 =
          some (.real .f32 x) := by
        rw [hrun1]; simp [MachineState.write, MachineState.advance, put_ne, hpDst_ne4.symm, hdst_ne4.symm, hr4]
      by_cases hacc : MachineState.moveTypeAccepts (.raw .w32) val
      · simp [MachineState.evalOpcode, MachineState.evalScalar, MachineState.readMoveOperand,
          MachineState.operand, hrdst, MachineState.requireMoveType,
          hacc, MachineState.canonicalInteger16Word,
          MachineState.writeInputValue, MachineState.writeMemoryValue, MachineState.integer16Type,
          bind, Except.bind, pure, Except.pure] at hev2
        subst hev2
        have hst2 : (MachineState.run P geometry (coord b l) profile (memory p) O (idx + 2)).status = .running := by
          rw [hrun2]; simp [MachineState.write, MachineState.advance, hst1]
        have hlt2 : idx + 2 < steps :=
          MachineState.running_index_before_exit P geometry (coord b l) profile (memory p) O steps (idx + 2) hexit hst2
        have hpc2 : (MachineState.run P geometry (coord b l) profile (memory p) O (idx + 2)).pc = s.pc + 2 := by
          rw [hrun2]; simp [MachineState.write, MachineState.advance, hpc1]
        obtain ⟨_, hev3, _⟩ := MachineState.run_unconditional_opcode_success_of_exit
          P geometry (coord b l) profile (memory p) O steps (idx + 2)
          (.scalar (.realBinary .add .f32 ⟨none, .precise, false, false⟩ 6 (.register 4) (.register 5)))
          hexit hlt2 hst2 (by rw [hpc2]; exact hnextAdd)
        rw [hrun2] at hev3
        cases hreal : MachineState.real .f32 val with
        | ok y => exact ⟨val, y, rfl, hsw, hacc, hreal⟩
        | error err =>
          have hr1 : MachineState.real .f32 (.real .f32 x) = .ok x := rfl
          simp [MachineState.evalOpcode, MachineState.evalScalar, MachineState.operand,
            MachineState.write, MachineState.advance, put_self, put_ne, hr4_1, hr1,
            hreal, bind, Except.bind] at hev3
      · simp [MachineState.evalOpcode, MachineState.evalScalar, MachineState.readMoveOperand,
          MachineState.operand, hrdst, MachineState.requireMoveType,
          hacc, bind, Except.bind, pure, Except.pure] at hev2
    · simp [MachineState.evalOpcode, MachineState.evalShuffle, MachineState.operand,
        hin, hoff, hcl, hmem, MachineState.bits, MachineState.readOracle, hO,
        hswx, hsw, bind, Except.bind, pure, Except.pure] at hev
  | _ =>
    simp [MachineState.evalOpcode, MachineState.evalShuffle, MachineState.operand,
      hin, hoff, hcl, hmem, MachineState.bits, MachineState.readOracle, hO,
      hswx, bind, Except.bind] at hev

theorem fixed_run_forward_gen (p : Params) (profile : MachineProfile) (b : Cta) (l : Lane) (O : Oracle)
    (noWrap : ∀ buf, p.base buf + 8 ≤ 2^64)
    (strideNoWrap : 4 * (p.stride + 2) ≤ 2^64)
    (aligned : ∀ buf, p.base buf % 4 = 0)
    (disjoint : ∀ first last, first ≠ last →
      p.base first + 8 ≤ p.base last ∨ p.base last + 8 ≤ p.base first)
    (val partnerSq : ℝ) (outScalar : Scalar)
    (hsw : shuffleWord outScalar)
    (hacc : MachineState.moveTypeAccepts (.raw .w32) outScalar)
    (hreal : MachineState.real .f32 outScalar = .ok partnerSq)
    (hO0 : O 0 = .scalar (.real .f32 val))
    (hO1 : O 1 = .scalar outScalar) :
    (MachineState.run fixedProgram geometry (coord b l) profile (memory p) O 28).status = .running ∧
    (MachineState.run fixedProgram geometry (coord b l) profile (memory p) O 29).status = .exited ∧
    (MachineState.run fixedProgram geometry (coord b l) profile (memory p) O 29).events =
      fixedThreadEventsGen p noWrap b l val outScalar partnerSq := by
  let T := MachineState.tick fixedProgram geometry (coord b l) profile (memory p) O
  have haddrIn : BitVec.ofNat 64 p.xPtr +
      ((BitVec.ofNat 64 (p.rowsPerBlock.toNat * (BitVec.ofNat 32 b.val).toNat) * p.N.setWidth 64) +
        (BitVec.ofNat 32 l.val).setWidth 64) <<< 2 =
      BitVec.ofNat 64 (p.base (Buffer.inFor b) + 4 * l.val) := by
    rw [inFor_base]
    exact fixed_byte_addr_eq p b l p.xPtr strideNoWrap (by rw [← inFor_base]; exact noWrap (Buffer.inFor b))
  have haddrOut : BitVec.ofNat 64 p.outPtr +
      ((BitVec.ofNat 64 (p.rowsPerBlock.toNat * (BitVec.ofNat 32 b.val).toNat) * p.N.setWidth 64) +
        (BitVec.ofNat 32 l.val).setWidth 64) <<< 2 =
      BitVec.ofNat 64 (p.base (Buffer.outFor b) + 4 * l.val) := by
    rw [outFor_base]
    exact fixed_byte_addr_eq p b l p.outPtr strideNoWrap (by rw [← outFor_base]; exact noWrap (Buffer.outFor b))
  have h0 : MachineState.run fixedProgram geometry (coord b l) profile (memory p) O 0 =
      MachineState.initial geometry (coord b l) := rfl
  have h1 := (congrArg T h0).trans (step_param_load_xPtr fixedProgram p profile b l O _ 20 rfl rfl)
  have h2 := (congrArg T h1).trans (step_param_load_outPtr fixedProgram p profile b l O _ 21 rfl rfl)
  have h3 := (congrArg T h2).trans (step_param_load_rows fixedProgram p profile b l O _ 11 rfl rfl)
  have h4 := (congrArg T h3).trans (step_param_load_N_u64 fixedProgram p profile b l O _ 22 rfl rfl)
  have h5 := (congrArg T h4).trans (step_cvta_global fixedProgram p profile b l O _ 23 21 _ rfl rfl (by reg_step))
  have h6 := (congrArg T h5).trans (step_cvta_global fixedProgram p profile b l O _ 24 20 _ rfl rfl (by reg_step))
  have h7 := (congrArg T h6).trans (step_mov_ctaidX fixedProgram p profile b l O _ 12 rfl rfl)
  have h8 := (congrArg T h7).trans (step_mov_tidX fixedProgram p profile b l O _ 13 rfl rfl)
  have h9 := (congrArg T h8).trans (step_mul_wide_u32 fixedProgram p profile b l O _ 25 11 12 _ _ rfl rfl (by reg_step) (by reg_step))
  have h10 := (congrArg T h9).trans (step_mul_lo_s64 fixedProgram p profile b l O _ 26 25 22 _ _ rfl rfl (by reg_step) (by reg_step))
  have h11 := (congrArg T h10).trans (step_cvt_u64_u32 fixedProgram p profile b l O _ 27 13 _ rfl rfl (by reg_step))
  have h12 := (congrArg T h11).trans (step_add_s64 fixedProgram p profile b l O _ 28 26 27 _ _ rfl rfl (by reg_step) (by reg_step))
  have h13 := (congrArg T h12).trans (step_shl_b64_2 fixedProgram p profile b l O _ 29 28 _ rfl rfl (by reg_step))
  have h14 := (congrArg T h13).trans (step_add_s64 fixedProgram p profile b l O _ 30 24 29 _ _ rfl rfl (by reg_step) (by reg_step))
  have h15 := (congrArg T h14).trans (step_global_load_f32_forward fixedProgram p profile b l O _ (Buffer.inFor b) l 3 30
    noWrap aligned disjoint val rfl rfl
    (by simp only [write_registers, advance_registers, emitMemory_registers, put_self, haddrIn])
    (by simpa [write_query, advance_query, emitMemory_query, MachineState.initial] using hO0))
  have h16 := (congrArg T h15).trans (step_real_mul_f32 fixedProgram p profile b l O _ 4 3 3 _ _ rfl rfl (by reg_step) (by reg_step))
  have h17 := (congrArg T h16).trans (step_mov_raw32_f32 fixedProgram p profile b l O _ 14 4 _ rfl rfl (by reg_step))
  have h18 := (congrArg T h17).trans (step_mov_u32_imm fixedProgram p profile b l O _ 15 31 rfl rfl)
  have h19 := (congrArg T h18).trans (step_mov_u32_imm fixedProgram p profile b l O _ 16 1 rfl rfl)
  have h20 := (congrArg T h19).trans (step_mov_u32_imm fixedProgram p profile b l O _ 17 3 rfl rfl)
  have h21 := (congrArg T h20).trans (step_shfl_bfly_gen fixedProgram p profile b l O _ 18 1 14 16 15 17 _ outScalar rfl rfl
    (by reg_step) (by reg_step) (by reg_step) (by reg_step) hsw
    (by simpa [write_query, advance_query, emitMemory_query, MachineState.initial] using hO1))
  have h22 := (congrArg T h21).trans (step_mov_raw32_gen fixedProgram p profile b l O _ 5 18 outScalar rfl rfl (by reg_step) hacc)
  have h23 := (congrArg T h22).trans (step_real_add_f32_gen fixedProgram p profile b l O _ 6 4 5 _ partnerSq outScalar rfl rfl (by reg_step) (by reg_step) hreal)
  have h24 := (congrArg T h23).trans (step_real_fma_f32 fixedProgram p profile b l O _ 7 6 _ _ _ rfl rfl (by reg_step))
  have h25 := (congrArg T h24).trans (step_real_rsqrt_f32 fixedProgram p profile b l O _ 8 7 _ rfl rfl (by reg_step))
  have h26 := (congrArg T h25).trans (step_real_mul_f32 fixedProgram p profile b l O _ 9 3 8 _ _ rfl rfl (by reg_step) (by reg_step))
  have h27 := (congrArg T h26).trans (step_add_s64 fixedProgram p profile b l O _ 31 23 29 _ _ rfl rfl (by reg_step) (by reg_step))
  have h28 := (congrArg T h27).trans (step_global_store_f32 fixedProgram p profile b l O _ (Buffer.outFor b) l 9 31
    noWrap aligned disjoint _ rfl rfl (by reg_step)
    (by simp only [write_registers, advance_registers, emitMemory_registers, put_self, haddrOut]))
  have h29 := (congrArg T h28).trans (step_exit fixedProgram p profile b l O _ rfl rfl)
  refine ⟨by rw [show MachineState.run fixedProgram geometry (coord b l) profile (memory p) O 28 = _ from h28]; rfl,
    by rw [show MachineState.run fixedProgram geometry (coord b l) profile (memory p) O 29 = _ from h29], ?_⟩
  rw [show MachineState.run fixedProgram geometry (coord b l) profile (memory p) O 29 = _ from h29]
  simp only [write_events, advance_events, emitMemory_events, write_instruction, advance_instruction,
    emitMemory_instruction, MachineState.initial,
    fixedThreadEventsGen, threadOutput, startEvent, paramEvent64, paramEvent32, loadGlobalEvent,
    shflEventScalar, storeGlobalEvent, exitEvent, thread, List.cons_append, List.nil_append]

theorem fixed_run_forward (p : Params) (profile : MachineProfile) (b : Cta) (l : Lane) (O : Oracle)
    (noWrap : ∀ buf, p.base buf + 8 ≤ 2^64)
    (strideNoWrap : 4 * (p.stride + 2) ≤ 2^64)
    (aligned : ∀ buf, p.base buf % 4 = 0)
    (disjoint : ∀ first last, first ≠ last →
      p.base first + 8 ≤ p.base last ∨ p.base last + 8 ≤ p.base first)
    (val partnerSq : ℝ)
    (hO0 : O 0 = .scalar (.real .f32 val))
    (hO1 : O 1 = .scalar (.real .f32 partnerSq)) :
    (MachineState.run fixedProgram geometry (coord b l) profile (memory p) O 28).status = .running ∧
    (MachineState.run fixedProgram geometry (coord b l) profile (memory p) O 29).status = .exited ∧
    (MachineState.run fixedProgram geometry (coord b l) profile (memory p) O 29).events =
      fixedThreadEvents p noWrap b l val partnerSq :=
  fixed_run_forward_gen p profile b l O noWrap strideNoWrap aligned disjoint val partnerSq
    (.real .f32 partnerSq) (Or.inl rfl)
    (by simp [MachineState.moveTypeAccepts, IntegerWidth.bytes, IntegerWidth.bits, FloatFormat.bytes])
    rfl hO0 hO1

theorem buggy_overflow_run_forward (profile : MachineProfile) (b : Cta) (l : Lane) (O : Oracle)
    (noWrap : ∀ buf, overflowParams.base buf + 8 ≤ 2^64)
    (aligned : ∀ buf, overflowParams.base buf % 4 = 0)
    (disjoint : ∀ first last, first ≠ last →
      overflowParams.base first + 8 ≤ overflowParams.base last ∨
      overflowParams.base last + 8 ≤ overflowParams.base first)
    (val partnerSq : ℝ)
    (hO0 : O 0 = .scalar (.real .f32 val))
    (hO1 : O 1 = .scalar (.real .f32 partnerSq)) :
    (MachineState.run buggyProgram geometry (coord b l) profile (memory overflowParams) O 30).status = .exited ∧
    (MachineState.run buggyProgram geometry (coord b l) profile (memory overflowParams) O 30).events =
      buggyOverflowThreadEvents noWrap b l val partnerSq := by
  let p := overflowParams
  let T := MachineState.tick buggyProgram geometry (coord b l) profile (memory p) O
  have haddrIn := buggy_overflow_addr_eq b l p.xPtr (noWrap .in0)
  have haddrOut := buggy_overflow_addr_eq b l p.outPtr (noWrap .out0)
  have h0 : MachineState.run buggyProgram geometry (coord b l) profile (memory p) O 0 =
      MachineState.initial geometry (coord b l) := rfl
  have h1 := (congrArg T h0).trans (step_param_load_xPtr buggyProgram p profile b l O _ 23 rfl rfl)
  have h2 := (congrArg T h1).trans (step_param_load_outPtr buggyProgram p profile b l O _ 24 rfl rfl)
  have h3 := (congrArg T h2).trans (step_param_load_rows buggyProgram p profile b l O _ 11 rfl rfl)
  have h4 := (congrArg T h3).trans (step_param_load_N_u32 buggyProgram p profile b l O _ 12 rfl rfl)
  have h5 := (congrArg T h4).trans (step_cvta_global buggyProgram p profile b l O _ 25 24 _ rfl rfl (by reg_step))
  have h6 := (congrArg T h5).trans (step_cvta_global buggyProgram p profile b l O _ 26 23 _ rfl rfl (by reg_step))
  have h7 := (congrArg T h6).trans (step_mov_ctaidX buggyProgram p profile b l O _ 13 rfl rfl)
  have h8 := (congrArg T h7).trans (step_mov_tidX buggyProgram p profile b l O _ 14 rfl rfl)
  have h9 := (congrArg T h8).trans (step_mul_lo_s32 buggyProgram p profile b l O _ 15 13 11 _ _ rfl rfl (by reg_step) (by reg_step))
  have h10 := (congrArg T h9).trans (step_mul_lo_s32 buggyProgram p profile b l O _ 16 15 12 _ _ rfl rfl (by reg_step) (by reg_step))
  have h11 := (congrArg T h10).trans (step_cvt_u64_u32 buggyProgram p profile b l O _ 27 16 _ rfl rfl (by reg_step))
  have h12 := (congrArg T h11).trans (step_cvt_u64_u32 buggyProgram p profile b l O _ 28 14 _ rfl rfl (by reg_step))
  have h13 := (congrArg T h12).trans (step_add_s64 buggyProgram p profile b l O _ 29 27 28 _ _ rfl rfl (by reg_step) (by reg_step))
  have h14 := (congrArg T h13).trans (step_shl_b64_2 buggyProgram p profile b l O _ 30 29 _ rfl rfl (by reg_step))
  have h15 := (congrArg T h14).trans (step_add_s64 buggyProgram p profile b l O _ 31 26 30 _ _ rfl rfl (by reg_step) (by reg_step))
  have h16 := (congrArg T h15).trans (step_global_load_f32_forward buggyProgram p profile b l O _ .in0 l 3 31
    noWrap aligned disjoint val rfl rfl
    (by simp only [write_registers, advance_registers, emitMemory_registers, put_self, Params.base, p, haddrIn])
    (by simpa [write_query, advance_query, emitMemory_query, MachineState.initial] using hO0))
  have h17 := (congrArg T h16).trans (step_real_mul_f32 buggyProgram p profile b l O _ 4 3 3 _ _ rfl rfl (by reg_step) (by reg_step))
  have h18 := (congrArg T h17).trans (step_mov_raw32_f32 buggyProgram p profile b l O _ 17 4 _ rfl rfl (by reg_step))
  have h19 := (congrArg T h18).trans (step_mov_u32_imm buggyProgram p profile b l O _ 18 31 rfl rfl)
  have h20 := (congrArg T h19).trans (step_mov_u32_imm buggyProgram p profile b l O _ 19 1 rfl rfl)
  have h21 := (congrArg T h20).trans (step_mov_u32_imm buggyProgram p profile b l O _ 20 3 rfl rfl)
  have h22 := (congrArg T h21).trans (step_shfl_bfly_f32 buggyProgram p profile b l O _ 21 1 17 19 18 20 _ partnerSq rfl rfl
    (by reg_step) (by reg_step) (by reg_step) (by reg_step)
    (by simpa [write_query, advance_query, emitMemory_query, MachineState.initial] using hO1))
  have h23 := (congrArg T h22).trans (step_mov_raw32_f32 buggyProgram p profile b l O _ 5 21 _ rfl rfl (by reg_step))
  have h24 := (congrArg T h23).trans (step_real_add_f32 buggyProgram p profile b l O _ 6 4 5 _ _ rfl rfl (by reg_step) (by reg_step))
  have h25 := (congrArg T h24).trans (step_real_fma_f32 buggyProgram p profile b l O _ 7 6 _ _ _ rfl rfl (by reg_step))
  have h26 := (congrArg T h25).trans (step_real_rsqrt_f32 buggyProgram p profile b l O _ 8 7 _ rfl rfl (by reg_step))
  have h27 := (congrArg T h26).trans (step_real_mul_f32 buggyProgram p profile b l O _ 9 3 8 _ _ rfl rfl (by reg_step) (by reg_step))
  have h28 := (congrArg T h27).trans (step_add_s64 buggyProgram p profile b l O _ 32 25 30 _ _ rfl rfl (by reg_step) (by reg_step))
  have h29 := (congrArg T h28).trans (step_global_store_f32 buggyProgram p profile b l O _ .out0 l 9 32
    noWrap aligned disjoint _ rfl rfl (by reg_step)
    (by simp only [write_registers, advance_registers, emitMemory_registers, put_self, Params.base, p, haddrOut]))
  have h30 := (congrArg T h29).trans (step_exit buggyProgram p profile b l O _ rfl rfl)
  refine ⟨by rw [show MachineState.run buggyProgram geometry (coord b l) profile (memory p) O 30 = _ from h30], ?_⟩
  rw [show MachineState.run buggyProgram geometry (coord b l) profile (memory p) O 30 = _ from h30]
  simp only [write_events, advance_events, emitMemory_events, write_instruction, advance_instruction,
    emitMemory_instruction, MachineState.initial,
    buggyOverflowThreadEvents, threadOutput, startEvent, paramEvent64, paramEvent32, loadGlobalEvent,
    shflEvent, shflEventScalar, storeGlobalEvent, exitEvent, thread, p, List.cons_append, List.nil_append]

theorem fixed_run_backward (p : Params) (profile : MachineProfile) (b : Cta) (l : Lane)
    (O : Oracle) (steps : Nat)
    (noWrap : ∀ buf, p.base buf + 8 ≤ 2^64)
    (strideNoWrap : 4 * (p.stride + 2) ≤ 2^64)
    (aligned : ∀ buf, p.base buf % 4 = 0)
    (disjoint : ∀ first last, first ≠ last →
      p.base first + 8 ≤ p.base last ∨ p.base last + 8 ≤ p.base first)
    (hexit : (MachineState.run fixedProgram geometry (coord b l) profile (memory p) O steps).status = .exited) :
    ∃ (val partnerSq : ℝ) (outScalar : Scalar),
      MachineState.real .f32 outScalar = .ok partnerSq ∧
      (MachineState.run fixedProgram geometry (coord b l) profile (memory p) O steps).events =
        fixedThreadEventsGen p noWrap b l val outScalar partnerSq := by
  let T := MachineState.tick fixedProgram geometry (coord b l) profile (memory p) O
  have haddrIn : BitVec.ofNat 64 p.xPtr +
      ((BitVec.ofNat 64 (p.rowsPerBlock.toNat * (BitVec.ofNat 32 b.val).toNat) * p.N.setWidth 64) +
        (BitVec.ofNat 32 l.val).setWidth 64) <<< 2 =
      BitVec.ofNat 64 (p.base (Buffer.inFor b) + 4 * l.val) := by
    rw [inFor_base]
    exact fixed_byte_addr_eq p b l p.xPtr strideNoWrap (by rw [← inFor_base]; exact noWrap (Buffer.inFor b))
  have h0 : MachineState.run fixedProgram geometry (coord b l) profile (memory p) O 0 =
      MachineState.initial geometry (coord b l) := rfl
  have h1 := (congrArg T h0).trans (step_param_load_xPtr fixedProgram p profile b l O _ 20 rfl rfl)
  have h2 := (congrArg T h1).trans (step_param_load_outPtr fixedProgram p profile b l O _ 21 rfl rfl)
  have h3 := (congrArg T h2).trans (step_param_load_rows fixedProgram p profile b l O _ 11 rfl rfl)
  have h4 := (congrArg T h3).trans (step_param_load_N_u64 fixedProgram p profile b l O _ 22 rfl rfl)
  have h5 := (congrArg T h4).trans (step_cvta_global fixedProgram p profile b l O _ 23 21 _ rfl rfl (by reg_step))
  have h6 := (congrArg T h5).trans (step_cvta_global fixedProgram p profile b l O _ 24 20 _ rfl rfl (by reg_step))
  have h7 := (congrArg T h6).trans (step_mov_ctaidX fixedProgram p profile b l O _ 12 rfl rfl)
  have h8 := (congrArg T h7).trans (step_mov_tidX fixedProgram p profile b l O _ 13 rfl rfl)
  have h9 := (congrArg T h8).trans (step_mul_wide_u32 fixedProgram p profile b l O _ 25 11 12 _ _ rfl rfl (by reg_step) (by reg_step))
  have h10 := (congrArg T h9).trans (step_mul_lo_s64 fixedProgram p profile b l O _ 26 25 22 _ _ rfl rfl (by reg_step) (by reg_step))
  have h11 := (congrArg T h10).trans (step_cvt_u64_u32 fixedProgram p profile b l O _ 27 13 _ rfl rfl (by reg_step))
  have h12 := (congrArg T h11).trans (step_add_s64 fixedProgram p profile b l O _ 28 26 27 _ _ rfl rfl (by reg_step) (by reg_step))
  have h13 := (congrArg T h12).trans (step_shl_b64_2 fixedProgram p profile b l O _ 29 28 _ rfl rfl (by reg_step))
  have h14 := (congrArg T h13).trans (step_add_s64 fixedProgram p profile b l O _ 30 24 29 _ _ rfl rfl (by reg_step) (by reg_step))
  obtain ⟨val, hOa, h15⟩ := load_f32_from_exit fixedProgram p profile b l O steps 14 (Buffer.inFor b) 3 30
    noWrap aligned disjoint hexit _ h14 rfl rfl
    (by simp only [write_registers, advance_registers, emitMemory_registers, put_self, haddrIn])
  have h16 := (congrArg T h15).trans (step_real_mul_f32 fixedProgram p profile b l O _ 4 3 3 _ _ rfl rfl (by reg_step) (by reg_step))
  have h17 := (congrArg T h16).trans (step_mov_raw32_f32 fixedProgram p profile b l O _ 14 4 _ rfl rfl (by reg_step))
  have h18 := (congrArg T h17).trans (step_mov_u32_imm fixedProgram p profile b l O _ 15 31 rfl rfl)
  have h19 := (congrArg T h18).trans (step_mov_u32_imm fixedProgram p profile b l O _ 16 1 rfl rfl)
  have h20 := (congrArg T h19).trans (step_mov_u32_imm fixedProgram p profile b l O _ 17 3 rfl rfl)
  obtain ⟨outScalar, partnerSq, hOb, hsw, hacc, hreal⟩ := shfl_f32_from_exit fixedProgram p profile b l O steps 20 18 1 14 16 15 17
    (val * val) hexit _ h20 rfl rfl (by reg_step) (by reg_step) (by reg_step) (by reg_step)
    rfl rfl (by reg_step) (by decide) (by decide) (by decide)
  have hO0 : O 0 = .scalar (.real .f32 val) := by
    simpa [write_query, advance_query, emitMemory_query, MachineState.initial] using hOa
  have hO1 : O 1 = .scalar outScalar := by
    simpa [write_query, advance_query, emitMemory_query, MachineState.initial] using hOb
  have hf29 := fixed_run_forward_gen p profile b l O noWrap strideNoWrap aligned disjoint
    val partnerSq outScalar hsw hacc hreal hO0 hO1
  have hlt28 : 28 < steps :=
    MachineState.running_index_before_exit fixedProgram geometry (coord b l) profile (memory p) O steps 28 hexit hf29.1
  have hfreeze := MachineState.run_after_exit fixedProgram geometry (coord b l) profile (memory p) O 29 (steps - 29) hf29.2.1
  have hsum : 29 + (steps - 29) = steps := by omega
  rw [hsum] at hfreeze
  exact ⟨val, partnerSq, outScalar, hreal, by rw [hfreeze, hf29.2.2]⟩

theorem geometry_threadCoords :
    geometry.threadCoords =
      [coord ⟨0, by decide⟩ ⟨0, by decide⟩, coord ⟨0, by decide⟩ ⟨1, by decide⟩,
       coord ⟨1, by decide⟩ ⟨0, by decide⟩, coord ⟨1, by decide⟩ ⟨1, by decide⟩] := by
  decide

theorem threadCoord_cases (t : ThreadCoord geometry) :
    ∃ (b : Cta) (l : Lane), t = coord b l := by
  rcases t with ⟨⟨⟨bx, hbx⟩, ⟨by', hby⟩, ⟨bz, hbz⟩⟩, ⟨⟨lx, hlx⟩, ⟨ly, hly⟩, ⟨lz, hlz⟩⟩⟩
  simp only [geometry] at hbx hby hbz hlx hly hlz
  have : by' = 0 := by omega
  have : bz = 0 := by omega
  have : ly = 0 := by omega
  have : lz = 0 := by omega
  subst_vars
  exact ⟨⟨bx, hbx⟩, ⟨lx, hlx⟩, rfl⟩

end Cutlass.Bug0024RmsNormOffset
