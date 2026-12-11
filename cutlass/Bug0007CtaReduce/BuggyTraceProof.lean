import cutlass.Bug0007CtaReduce.StepRules

namespace Cutlass.Bug0007CtaReduce
open PTX.Model
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768

def defaultProfile : MachineProfile := { signedDivisionRounding := .towardZero }

def isWarpLeader (t : Tid) : Bool := decide (t.val % 32 = 0)

def buggySteps (t : Tid) : Nat := if isWarpLeader t then 106 else 96

def counterA0 : Tid → ℝ := fun _ => 0
def counterA1 : Tid → ℝ := fun _ => 1

noncomputable def counterInitial : InitialMemory :=
  initialFor demoParams counterA0 counterA1 (fun _ => .bits 0)

theorem counter_pre : Pre demoParams counterInitial counterA0 counterA1 :=
  demo_pre counterA0 counterA1 _

noncomputable def counterOracle (t : Tid) : Oracle
  | 6 => .scalar (.real .f32 (if t.val < 32 then 32 else 0))
  | 8 => .scalar (.real .f32 (if t.val < 32 then 32 else 0))
  | 9 => .scalar (.real .f32 1)
  | 10 => .scalar (.real .f32 1)
  | 11 => .scalar (.real .f32 2)
  | 12 => .scalar (.real .f32 4)
  | 13 => .scalar (.real .f32 8)
  | 14 => .scalar (.real .f32 16)
  | 15 => .scalar (.real .f32 32)
  | 16 => .scalar (.real .f32 32)
  | 17 => .scalar (.real .f32 64)
  | _ => .scalar (.real .f32 0)

noncomputable def buggyCandidate : ExecutionCandidate (buggyKernel demoParams defaultProfile counterInitial) where
  oracle th := counterOracle th.localThread.x
  steps th := buggySteps th.localThread.x

theorem demo_noWrap : ∀ buffer, demoParams.base buffer + 256 ≤ 2^64 := counter_pre.noWrap
theorem demo_aligned : ∀ buffer, demoParams.base buffer % 4 = 0 := counter_pre.aligned
theorem demo_disjoint : ∀ first last, first ≠ last →
    demoParams.base first + 256 ≤ demoParams.base last ∨
    demoParams.base last + 256 ≤ demoParams.base first := counter_pre.disjoint

theorem tid_setWidth64 (t : Tid) : (BitVec.ofNat 32 t.val).setWidth 64 = BitVec.ofNat 64 t.val := by
  have ht := t.isLt
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_ofNat]; omega

theorem tid_mul4 (t : Tid) :
    integerWideProduct false (BitVec.ofNat 32 t.val) (BitVec.ofNat 32 4) =
      BitVec.ofNat 64 (4 * t.val) := by
  have ht := t.isLt
  apply BitVec.eq_of_toNat_eq
  simp [integerWideProduct, BitVec.toNat_ofNat]; omega

theorem tid_shl2 (t : Tid) :
    integerShift true false (BitVec.ofNat 64 t.val) 2 = BitVec.ofNat 64 (4 * t.val) := by
  have ht := t.isLt
  apply BitVec.eq_of_toNat_eq
  simp [integerShift, BitVec.toNat_ofNat, Nat.shiftLeft_eq]; omega

theorem tid_ptr_add (slot : Nat) (p : Params) (b : Buffer) (hb : b.alloc = slot)
    (noWrap : p.base b + 256 ≤ 2^64) (t : Tid) :
    parameterPointer p slot + BitVec.ofNat 64 (4 * t.val) =
      BitVec.ofNat 64 (p.base b + 4 * t.val) := by
  have ht := t.isLt
  apply BitVec.eq_of_toNat_eq
  have hslot : parameterPointer p slot = BitVec.ofNat 64 (p.base b) := by
    subst hb; cases b <;> rfl
  rw [hslot]
  simp [BitVec.add_def, BitVec.toNat_ofNat]

theorem tid_and31 (t : Tid) :
    BitVec.ofNat 32 t.val &&& (31 : BitVec 32) = BitVec.ofNat 32 (t.val % 32) := by
  have ht := t.isLt
  apply BitVec.eq_of_toNat_eq
  have hmod : (31 : BitVec 32).toNat = 2^5 - 1 := by decide
  simp only [BitVec.toNat_and, BitVec.toNat_ofNat, hmod, Nat.and_two_pow_sub_one_eq_mod]
  omega

theorem tid_isNotLeader (t : Tid) :
    integerCompare .ne true (BitVec.ofNat 32 (t.val % 32)) 0 = !isWarpLeader t := by
  fin_cases t <;> decide

theorem tid_isLeader (t : Tid) :
    integerCompare .eq true (BitVec.ofNat 32 (t.val % 32)) 0 = isWarpLeader t := by
  fin_cases t <;> decide

theorem leader_shared_offset (t : Tid) (hl : isWarpLeader t = true) :
    ((BitVec.ofNat 32 0) +
      ((integerShift false false (BitVec.ofNat 32 t.val) 3) &&&
        BitVec.ofNat 32 536870908)).setWidth 64 =
      BitVec.ofNat 64 (if t.val < 32 then 0 else 4) := by
  have ht := t.isLt
  have hm : t.val % 32 = 0 := by simpa [isWarpLeader] using hl
  have hcases : t.val = 0 ∨ t.val = 32 := by omega
  rcases hcases with h0 | h32
  · rw [h0]; decide
  · rw [h32]; decide

noncomputable def buggyParamAccess (slot : Fin 4) : MemoryAccess SymbolicByte :=
  parameterAccess slot (parameterPointer demoParams slot.val)

noncomputable def buggyGlobalAccess (b : Buffer) (t : Tid) (x : ℝ) : MemoryAccess SymbolicByte :=
  ⟨⟨.global 0, BitVec.ofNat 64 (demoParams.base b + 4 * t.val), 4, by decide,
    by have ht := t.isLt; have hb := demo_noWrap b
       simp only [BitVec.toNat_ofNat]; rw [Nat.mod_eq_of_lt (by omega)]; omega⟩,
    realBytes .f32 x⟩

noncomputable def buggySharedAccess (off : Nat) (hoff : off < 8) (x : ℝ) : MemoryAccess SymbolicByte :=
  ⟨⟨.shared cta0, BitVec.ofNat 64 off, 4, by decide,
    by simp only [BitVec.toNat_ofNat]; omega⟩,
    realBytes .f32 x⟩

def memLoadEvent (t : Tid) (inst : Nat) (acc : MemoryAccess SymbolicByte) : Event SymbolicByte :=
  ⟨.program ⟨thread t, inst, 0, 0⟩, .memory ⟨.gpuThread (thread t), .load, ⟨.weak, none, .generic⟩, some acc, none⟩⟩

def memStoreEvent (t : Tid) (inst : Nat) (acc : MemoryAccess SymbolicByte) : Event SymbolicByte :=
  ⟨.program ⟨thread t, inst, 0, 0⟩, .memory ⟨.gpuThread (thread t), .store, ⟨.weak, none, .generic⟩, none, some acc⟩⟩

def shflBflyEvent (t : Tid) (inst : Nat) (offVal : BitVec 32) (x y : ℝ) : Event SymbolicByte :=
  ⟨.program ⟨thread t, inst, 0, 0⟩,
    .shuffle ⟨.butterfly, ⟨offVal, 31, BitVec.ofInt 32 (-1)⟩, .real .f32 x, .real .f32 y⟩⟩

def shflIdxEvent (t : Tid) (inst : Nat) (x y : ℝ) : Event SymbolicByte :=
  ⟨.program ⟨thread t, inst, 0, 0⟩,
    .shuffle ⟨.index, ⟨0, 31, BitVec.ofInt 32 (-1)⟩, .real .f32 x, .real .f32 y⟩⟩

def barArriveEvent (t : Tid) (inst : Nat) : Event SymbolicByte :=
  ⟨.program ⟨thread t, inst, 0, 0⟩, .barrierArrive ⟨1, some 64, true⟩⟩

def barReturnEvent (t : Tid) (inst : Nat) : Event SymbolicByte :=
  ⟨.program ⟨thread t, inst, 1, 1⟩, .barrierReturn ⟨1, some 64, true⟩⟩

def startEvent (t : Tid) : Event SymbolicByte :=
  ⟨.program ⟨thread t, 0, 0, 0⟩, .threadStart⟩

def exitEvent (t : Tid) (inst : Nat) : Event SymbolicByte :=
  ⟨.program ⟨thread t, inst, 0, 0⟩, .threadExit⟩

noncomputable def buggyRound0BflyEvents (t : Tid) : List (Event SymbolicByte) :=
  [ shflBflyEvent t 15 16 0 0
  , shflBflyEvent t 20 8 0 0
  , shflBflyEvent t 25 4 0 0
  , shflBflyEvent t 30 2 0 0
  , shflBflyEvent t 35 1 0 0 ]

noncomputable def buggyPreBar0Events (t : Tid) : List (Event SymbolicByte) :=
  [ startEvent t
  , memLoadEvent t 1 (buggyParamAccess 0)
  , memLoadEvent t 2 (buggyParamAccess 1)
  , memLoadEvent t 3 (buggyParamAccess 2)
  , memLoadEvent t 4 (buggyParamAccess 3)
  , memLoadEvent t 10 (buggyGlobalAccess .in0 t 0) ] ++
  buggyRound0BflyEvents t ++
  (if isWarpLeader t then
    [memStoreEvent t 45 (buggySharedAccess (if t.val < 32 then 0 else 4) (by split_ifs <;> omega) 0)]
   else [])

noncomputable def buggyPostBar0ToBar1Events (t : Tid) : List (Event SymbolicByte) :=
  let b0 := if isWarpLeader t then 49 else 44
  let r0Val : ℝ := if t.val < 32 then 32 else 0
  let idxIn : ℝ := if isWarpLeader t then r0Val else 0
  let s1 := if isWarpLeader t then 0 else 5
  let bfly1 :=
    [ memLoadEvent t (64 - s1) (buggyGlobalAccess .in1 t 1)
    , shflBflyEvent t (66 - s1) 16 1 1
    , shflBflyEvent t (70 - s1) 8 2 2
    , shflBflyEvent t (74 - s1) 4 4 4
    , shflBflyEvent t (78 - s1) 2 8 8
    , shflBflyEvent t (82 - s1) 1 16 16 ]
  [ barArriveEvent t b0
  , barReturnEvent t b0
  , memLoadEvent t (b0 + 1) (buggySharedAccess 4 (by decide) r0Val)
  , memLoadEvent t (b0 + 2) (buggySharedAccess 0 (by decide) 0)
  , shflIdxEvent t (b0 + 6) idxIn r0Val
  , memStoreEvent t (b0 + 12) (buggyGlobalAccess .out0 t r0Val) ] ++
  bfly1 ++
  (if isWarpLeader t then
    [memStoreEvent t 90 (buggySharedAccess (if t.val < 32 then 0 else 4) (by split_ifs <;> omega) 32)]
   else [])

noncomputable def buggyPostBar1Events (t : Tid) : List (Event SymbolicByte) :=
  let b1 := if isWarpLeader t then 92 else 82
  let idxIn1 : ℝ := if isWarpLeader t then 64 else 32
  [ barArriveEvent t b1
  , barReturnEvent t b1
  , memLoadEvent t (b1 + 1) (buggySharedAccess 4 (by decide) 32)
  , memLoadEvent t (b1 + 2) (buggySharedAccess 0 (by decide) 32)
  , shflIdxEvent t (b1 + 8) idxIn1 64
  , memStoreEvent t (b1 + 13) (buggyGlobalAccess .out1 t 64)
  , exitEvent t (b1 + 14) ]

noncomputable def buggyThreadEvents (t : Tid) : List (Event SymbolicByte) :=
  buggyPreBar0Events t ++ buggyPostBar0ToBar1Events t ++ buggyPostBar1Events t

theorem run_split (P : List Instruction) (p : Params) (profile : MachineProfile)
    (t : Tid) (O : Oracle) (n k : Nat) :
    MachineState.run P geometry (coord t) profile (memory p) O (n + k) =
      (MachineState.tick P geometry (coord t) profile (memory p) O)^[k]
        (MachineState.run P geometry (coord t) profile (memory p) O n) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [← Nat.add_assoc, Function.iterate_succ_apply']
    exact congrArg (MachineState.tick P geometry (coord t) profile (memory p) O) ih

theorem mp_reg64 (s : MachineState) (t : Tid) (r : Register) (ptr : BitVec 64)
    (hr : s.registers r = some (.bits 64 ptr)) :
    s.memoryPointer geometry (coord t) ⟨.register r, 0⟩ = .ok ptr := by
  simp [MachineState.memoryPointer, MachineState.operand, hr, MachineState.pointerBits,
    bind, Except.bind, pure, Except.pure]

theorem mp_reg32_zero (s : MachineState) (t : Tid) (r : Register) (off : BitVec 32)
    (hr : s.registers r = some (.bits 32 off)) :
    s.memoryPointer geometry (coord t) ⟨.register r, 0⟩ = .ok (off.setWidth 64) := by
  simp [MachineState.memoryPointer, MachineState.operand, hr, MachineState.pointerBits,
    bind, Except.bind, pure, Except.pure]

theorem mp_imm32_off (s : MachineState) (t : Tid) (off : BitVec 32) :
    s.memoryPointer geometry (coord t) ⟨.immediate (.bits 32 0), off⟩ =
      .ok (BitVec.ofInt 64 off.toInt) := by
  simp [MachineState.memoryPointer, MachineState.operand, MachineState.pointerBits,
    bind, Except.bind, pure, Except.pure]

theorem runB_split (p : Params) (profile : MachineProfile)
    (t : Tid) (O : Oracle) (n k : Nat) :
    runB p profile t O (n + k) =
      (MachineState.tick buggyProgram geometry (coord t) profile (memory p) O)^[k]
        (runB p profile t O n) :=
  run_split buggyProgram p profile t O n k

theorem coord_localX (th : ThreadCoord geometry) : coord th.localThread.x = th := by
  rcases th with ⟨⟨bx, by_, bz⟩, ⟨lx, ly, lz⟩⟩
  have hbx : bx = ⟨0, by decide⟩ := Fin.ext (by have := bx.isLt; simp [geometry] at this; omega)
  have hby : by_ = ⟨0, by decide⟩ := Fin.ext (by have := by_.isLt; simp [geometry] at this; omega)
  have hbz : bz = ⟨0, by decide⟩ := Fin.ext (by have := bz.isLt; simp [geometry] at this; omega)
  have hly : ly = ⟨0, by decide⟩ := Fin.ext (by have := ly.isLt; simp [geometry] at this; omega)
  have hlz : lz = ⟨0, by decide⟩ := Fin.ext (by have := lz.isLt; simp [geometry] at this; omega)
  subst hbx; subst hby; subst hbz; subst hly; subst hlz
  rfl

theorem check_entry_param_shared (p : Params) (t : Tid) (fp : Footprint)
    (hsp : fp.space = .shared cta0) :
    MachineState.checkEntryParameterWrite (memory p) (thread t) fp = .ok () := by
  simp [MachineState.checkEntryParameterWrite, hsp, pure, Except.pure]

private theorem forM_ok_none (xs : List Nat) :
    (forM xs fun _ =>
      match Except.mapError MachineFault.memory (Except.ok (none : Option SymbolicByte)) with
      | Except.error err => Except.error err
      | Except.ok v =>
        match v with
        | none => Except.ok ()
        | some _ => throw (MachineFault.memory "kernel launch parameter alias is read-only")) =
      Except.ok () := by
  induction xs with
  | nil => rfl
  | cons _ _ ih =>
    simp only [forM, List.forM_cons, Except.mapError, bind, Except.bind, pure, Except.pure]
    exact ih

theorem check_entry_param_global (p : Params) (t : Tid) (fp : Footprint)
    (hsp : fp.space = .global 0) :
    MachineState.checkEntryParameterWrite (memory p) (thread t) fp = .ok () := by
  simp only [MachineState.checkEntryParameterWrite, hsp, AddressModel.parameterAliasOfGlobal,
    AddressModel.parameterAliasWindows, memory]
  exact forM_ok_none (List.range fp.size)

-- Phase 1a: PC 0..4
private theorem buggy_phase1a (t : Tid) :
    ∃ s4 : MachineState,
      runB demoParams defaultProfile t (counterOracle t) 4 = s4 ∧
      s4.status = .running ∧
      s4.pc = 4 ∧ s4.instruction = 5 ∧ s4.query = 0 ∧
      s4.events =
        [ startEvent t
        , memLoadEvent t 1 (buggyParamAccess 0)
        , memLoadEvent t 2 (buggyParamAccess 1)
        , memLoadEvent t 3 (buggyParamAccess 2)
        , memLoadEvent t 4 (buggyParamAccess 3) ] ∧
      s4.registers 115 = some (.bits 64 (parameterPointer demoParams 0)) ∧
      s4.registers 112 = some (.bits 64 (parameterPointer demoParams 1)) ∧
      s4.registers 113 = some (.bits 64 (parameterPointer demoParams 2)) ∧
      s4.registers 114 = some (.bits 64 (parameterPointer demoParams 3)) := by
  let tick := MachineState.tick buggyProgram geometry (coord t) defaultProfile (memory demoParams) (counterOracle t)
  let s0 := MachineState.initial geometry (coord t)
  have ht0 : tick s0 = parameterResult s0 t 0 115 (parameterPointer demoParams 0) :=
    step_ld_param buggyProgram demoParams defaultProfile t (counterOracle t) s0 0 115 rfl rfl
  let s1 := parameterResult s0 t 0 115 (parameterPointer demoParams 0)
  have ht1 : tick s1 = parameterResult s1 t 1 112 (parameterPointer demoParams 1) :=
    step_ld_param buggyProgram demoParams defaultProfile t (counterOracle t) s1 1 112 rfl rfl
  let s2 := parameterResult s1 t 1 112 (parameterPointer demoParams 1)
  have ht2 : tick s2 = parameterResult s2 t 2 113 (parameterPointer demoParams 2) :=
    step_ld_param buggyProgram demoParams defaultProfile t (counterOracle t) s2 2 113 rfl rfl
  let s3 := parameterResult s2 t 2 113 (parameterPointer demoParams 2)
  have ht3 : tick s3 = parameterResult s3 t 3 114 (parameterPointer demoParams 3) :=
    step_ld_param buggyProgram demoParams defaultProfile t (counterOracle t) s3 3 114 rfl rfl
  let s4 := parameterResult s3 t 3 114 (parameterPointer demoParams 3)
  have hrun : runB demoParams defaultProfile t (counterOracle t) 4 = s4 := by
    change tick (tick (tick (tick s0))) = s4
    rw [ht0, ht1, ht2, ht3]
  refine ⟨s4, hrun, rfl, rfl, ?_, rfl, ?_, ?_, ?_, ?_, ?_⟩
  · simp [s4, s3, s2, s1, s0, parameterResult, MachineState.write, MachineState.advance,
      MachineState.emitMemory, MachineState.initial]
  · simp [s4, s3, s2, s1, s0, parameterResult, MachineState.write, MachineState.advance, MachineState.emitMemory,
      MachineState.initial, startEvent, memLoadEvent, buggyParamAccess, thread]
  all_goals simp [s4, s3, s2, s1, parameterResult, MachineState.write, MachineState.advance,
    MachineState.emitMemory, MachineState.initial, PTX.put]

-- Phase 1b: PC 4..9
private theorem buggy_phase1b (t : Tid) (s4 : MachineState)
    (hs : s4.status = .running) (hpc : s4.pc = 4)
    (hr115 : s4.registers 115 = some (.bits 64 (parameterPointer demoParams 0))) :
    ∃ s9 : MachineState,
      (MachineState.tick buggyProgram geometry (coord t) defaultProfile (memory demoParams) (counterOracle t))^[5] s4 = s9 ∧
      s9.status = .running ∧
      s9.pc = 9 ∧ s9.instruction = s4.instruction + 5 ∧
      s9.query = s4.query ∧ s9.events = s4.events ∧
      s9.registers 118 = some (.bits 64 (BitVec.ofNat 64 (demoParams.base .in0 + 4 * t.val))) ∧
      s9.registers 111 = some (.bits 64 (BitVec.ofNat 64 t.val)) ∧
      s9.registers 54 = some (.bits 32 (BitVec.ofNat 32 t.val)) ∧
      (∀ r, r ≠ 116 → r ≠ 54 → r ≠ 111 → r ≠ 117 → r ≠ 118 → s9.registers r = s4.registers r) := by
  let tick := MachineState.tick buggyProgram geometry (coord t) defaultProfile (memory demoParams) (counterOracle t)
  have ht4 := step_cvta_global buggyProgram demoParams defaultProfile t (counterOracle t) s4 116 115
    (parameterPointer demoParams 0) hs (by rw [hpc]; rfl) hr115
  let s5 := s4.advance.write 116 (.bits 64 (parameterPointer demoParams 0))
  have ht5 := step_mov_u32_tidX buggyProgram demoParams defaultProfile t (counterOracle t) s5 54
    (by simp [s5, MachineState.write, MachineState.advance, hs])
    (by simp [s5, MachineState.write, MachineState.advance, hpc]; rfl)
  let s6 := s5.advance.write 54 (.bits 32 (BitVec.ofNat 32 t.val))
  have ht6 := step_cvt_u64_u32 buggyProgram demoParams defaultProfile t (counterOracle t) s6 111 54
    (BitVec.ofNat 32 t.val)
    (by simp [s6, s5, MachineState.write, MachineState.advance, hs])
    (by simp [s6, s5, MachineState.write, MachineState.advance, hpc]; rfl)
    (by simp [s6, MachineState.write, PTX.put])
  let s7 := s6.advance.write 111 (.bits 64 ((BitVec.ofNat 32 t.val).setWidth 64))
  have ht7 := step_mul_wide_u32_imm buggyProgram demoParams defaultProfile t (counterOracle t) s7 117 54
    (BitVec.ofNat 32 t.val) 4
    (by simp [s7, s6, s5, MachineState.write, MachineState.advance, hs])
    (by simp [s7, s6, s5, MachineState.write, MachineState.advance, hpc]; rfl)
    (by simp [s7, s6, MachineState.write, MachineState.advance, PTX.put])
  let s8 := s7.advance.write 117 (.bits 64 (integerWideProduct false (BitVec.ofNat 32 t.val) 4))
  have ht8 := step_add_u64 buggyProgram demoParams defaultProfile t (counterOracle t) s8 118 116 117
    (parameterPointer demoParams 0) (BitVec.ofNat 64 (4 * t.val))
    (by simp [s8, s7, s6, s5, MachineState.write, MachineState.advance, hs])
    (by simp [s8, s7, s6, s5, MachineState.write, MachineState.advance, hpc]; rfl)
    (by simp [s8, s7, s6, s5, MachineState.write, MachineState.advance, PTX.put])
    (by simp [s8, MachineState.write, PTX.put, tid_mul4])
  rw [tid_ptr_add 0 demoParams .in0 rfl (demo_noWrap .in0) t] at ht8
  let s9 := s8.advance.write 118 (.bits 64 (BitVec.ofNat 64 (demoParams.base .in0 + 4 * t.val)))
  refine ⟨s9, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change tick (tick (tick (tick (tick s4)))) = s9
    dsimp only [tick]
    rw [ht4, ht5, ht6, ht7, ht8]
  · simp [s9, s8, s7, s6, s5, MachineState.write, MachineState.advance, hs]
  · simp [s9, s8, s7, s6, s5, MachineState.write, MachineState.advance, hpc]
  · simp [s9, s8, s7, s6, s5, MachineState.write, MachineState.advance]
  · simp [s9, s8, s7, s6, s5, MachineState.write, MachineState.advance]
  · simp [s9, s8, s7, s6, s5, MachineState.write, MachineState.advance]
  · simp [s9, MachineState.write, PTX.put]
  · simp [s9, s8, s7, MachineState.write, MachineState.advance, PTX.put, tid_setWidth64]
  · simp [s9, s8, s7, s6, MachineState.write, MachineState.advance, PTX.put]
  · intro r h116 h54 h111 h117 h118
    simp [s9, s8, s7, s6, s5, MachineState.write, MachineState.advance, PTX.put, h116, h54, h111, h117, h118]

-- Phase 1c: PC 9..14
private theorem buggy_phase1c (t : Tid) (s9 : MachineState)
    (hs : s9.status = .running) (hpc : s9.pc = 9) (hq : s9.query = 0)
    (hr118 : s9.registers 118 = some (.bits 64 (BitVec.ofNat 64 (demoParams.base .in0 + 4 * t.val)))) :
    ∃ s14 : MachineState,
      (MachineState.tick buggyProgram geometry (coord t) defaultProfile (memory demoParams) (counterOracle t))^[5] s9 = s14 ∧
      s14.status = .running ∧
      s14.pc = 14 ∧ s14.instruction = s9.instruction + 5 ∧
      s14.query = 1 ∧
      s14.events = s9.events ++ [memLoadEvent t s9.instruction (buggyGlobalAccess .in0 t 0)] ∧
      s14.registers 20 = some (.real .f32 0) ∧
      s14.registers 55 = some (.real .f32 0) ∧
      s14.registers 56 = some (.bits 32 31) ∧
      s14.registers 57 = some (.bits 32 16) ∧
      s14.registers 58 = some (.bits 32 (BitVec.ofInt 32 (-1))) ∧
      (∀ r, r ≠ 20 → r ≠ 55 → r ≠ 56 → r ≠ 57 → r ≠ 58 → s14.registers r = s9.registers r) := by
  let tick := MachineState.tick buggyProgram geometry (coord t) defaultProfile (memory demoParams) (counterOracle t)
  have hp9 := mp_reg64 s9 t 118 (BitVec.ofNat 64 (demoParams.base .in0 + 4 * t.val)) hr118
  have ha9 := global_f32_access demoParams t .in0 demo_noWrap (demo_aligned .in0) demo_disjoint t 0
  have ho9 : counterOracle t s9.query = .scalar (.real .f32 0) := by rw [hq]; rfl
  have ht9 := step_ld_f32 buggyProgram demoParams defaultProfile t .global (.inr rfl) (by decide)
    (counterOracle t) s9 20 ⟨.register 118, 0⟩ (BitVec.ofNat 64 (demoParams.base .in0 + 4 * t.val)) 0 (buggyGlobalAccess .in0 t 0)
    hs (by rw [hpc]; rfl) hp9 ho9 ha9
  let s10 := ({(s9.emitMemory geometry (coord t)
      ⟨.gpuThread (thread t), .load, ⟨.weak, none, .generic⟩, some (buggyGlobalAccess .in0 t 0), none⟩).advance
      with query := s9.query + 1}).write 20 (.real .f32 0)
  have ht10 := step_mov_b32_real buggyProgram demoParams defaultProfile t (counterOracle t) s10 55 20 0
    (by simp [s10, MachineState.write, MachineState.advance, MachineState.emitMemory, hs])
    (by simp [s10, MachineState.write, MachineState.advance, MachineState.emitMemory, hpc]; rfl)
    (by simp [s10, MachineState.write, PTX.put])
  let s11 := s10.advance.write 55 (.real .f32 0)
  have ht11 := step_mov_u32_imm buggyProgram demoParams defaultProfile t (counterOracle t) s11 56 31
    (by simp [s11, s10, MachineState.write, MachineState.advance, MachineState.emitMemory, hs])
    (by simp [s11, s10, MachineState.write, MachineState.advance, MachineState.emitMemory, hpc]; rfl)
  let s12 := s11.advance.write 56 (.bits 32 31)
  have ht12 := step_mov_u32_imm buggyProgram demoParams defaultProfile t (counterOracle t) s12 57 16
    (by simp [s12, s11, s10, MachineState.write, MachineState.advance, MachineState.emitMemory, hs])
    (by simp [s12, s11, s10, MachineState.write, MachineState.advance, MachineState.emitMemory, hpc]; rfl)
  let s13 := s12.advance.write 57 (.bits 32 16)
  have ht13 := step_mov_u32_imm buggyProgram demoParams defaultProfile t (counterOracle t) s13 58 (BitVec.ofInt 32 (-1))
    (by simp [s13, s12, s11, s10, MachineState.write, MachineState.advance, MachineState.emitMemory, hs])
    (by simp [s13, s12, s11, s10, MachineState.write, MachineState.advance, MachineState.emitMemory, hpc]; rfl)
  let s14 := s13.advance.write 58 (.bits 32 (BitVec.ofInt 32 (-1)))
  refine ⟨s14, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change tick (tick (tick (tick (tick s9)))) = s14
    dsimp only [tick]
    rw [ht9, ht10, ht11, ht12, ht13]
  · simp [s14, s13, s12, s11, s10, MachineState.write, MachineState.advance, MachineState.emitMemory, hs]
  · simp [s14, s13, s12, s11, s10, MachineState.write, MachineState.advance, MachineState.emitMemory, hpc]
  · simp [s14, s13, s12, s11, s10, MachineState.write, MachineState.advance, MachineState.emitMemory]
  · simp [s14, s13, s12, s11, s10, MachineState.write, MachineState.advance, MachineState.emitMemory, hq]
  · simp [s14, s13, s12, s11, s10, MachineState.write, MachineState.advance, MachineState.emitMemory, memLoadEvent, thread]
  · simp [s14, s13, s12, s11, s10, MachineState.write, MachineState.advance, PTX.put]
  · simp [s14, s13, s12, s11, MachineState.write, MachineState.advance, PTX.put]
  · simp [s14, s13, s12, MachineState.write, MachineState.advance, PTX.put]
  · simp [s14, s13, MachineState.write, MachineState.advance, PTX.put]
  · simp [s14, MachineState.write, PTX.put]
  · intro r h20 h55 h56 h57 h58
    simp [s14, s13, s12, s11, s10, MachineState.write, MachineState.advance, MachineState.emitMemory,
      PTX.put, h20, h55, h56, h57, h58]

-- Generic 5-step Round-0 butterfly+prep helper (`step_bfly_triple` + `mov.b32` + `mov.u32`)
private theorem bfly_stage_prep (P : List Instruction) (t : Tid) (O : Oracle) (s : MachineState)
    (rShfl pDst rIn rOff rClamp rMask rOther rAcc rCur rNextRaw rNextOff : Register)
    (x y : ℝ) (offVal nextOffVal : BitVec 32)
    (hne_cur : rCur ≠ rShfl) (hne_cur_p : rCur ≠ pDst) (hne_cur_o : rCur ≠ rOther)
    (hne_shfl_p : rShfl ≠ pDst)
    (hne_next : rNextRaw ≠ rNextOff) (hne_acc : rAcc ≠ rNextRaw) (hne_acc2 : rAcc ≠ rNextOff)
    (hs : s.status = .running)
    (hf0 : P[s.pc]? = some ⟨none, .shuffle ⟨.butterfly, rShfl, some pDst, .register rIn, .register rOff, .register rClamp, .register rMask⟩⟩)
    (hf1 : P[s.pc + 1]? = some ⟨none, .scalar (.move (.raw .w32) rOther (.register rShfl))⟩)
    (hf2 : P[s.pc + 2]? = some ⟨none, .scalar (.realBinary .add .f32 ⟨none, .precise, false, false⟩ rAcc (.register rCur) (.register rOther))⟩)
    (hf3 : P[s.pc + 3]? = some ⟨none, .scalar (.move (.raw .w32) rNextRaw (.register rAcc))⟩)
    (hf4 : P[s.pc + 4]? = some ⟨none, .scalar (.move (.unsigned .w32) rNextOff (.immediate (.bits 32 nextOffVal)))⟩)
    (hin : s.registers rIn = some (.real .f32 x))
    (hcur : s.registers rCur = some (.real .f32 x))
    (hoff : s.registers rOff = some (.bits 32 offVal))
    (hcl : s.registers rClamp = some (.bits 32 31))
    (hmem : s.registers rMask = some (.bits 32 (BitVec.ofInt 32 (-1))))
    (ho : O s.query = .scalar (.real .f32 y)) :
    ∃ s' : MachineState,
      (MachineState.tick P geometry (coord t) defaultProfile (memory demoParams) O)^[5] s = s' ∧
      s'.status = .running ∧
      s'.pc = s.pc + 5 ∧
      s'.instruction = s.instruction + 5 ∧
      s'.query = s.query + 1 ∧
      s'.events = s.events ++ [shflBflyEvent t s.instruction offVal x y] ∧
      s'.registers rAcc = some (.real .f32 (x + y)) ∧
      s'.registers rNextRaw = some (.real .f32 (x + y)) ∧
      s'.registers rNextOff = some (.bits 32 nextOffVal) ∧
      (∀ r, r ≠ rShfl → r ≠ pDst → r ≠ rOther → r ≠ rAcc → r ≠ rNextRaw → r ≠ rNextOff → s'.registers r = s.registers r) := by
  let tick := MachineState.tick P geometry (coord t) defaultProfile (memory demoParams) O
  have ht3 := step_bfly_triple P demoParams defaultProfile t O s rShfl pDst rIn rOff rClamp rMask rOther rAcc rCur
    x y offVal 31 (BitVec.ofInt 32 (-1)) hne_cur hne_cur_p hne_cur_o hne_shfl_p
    hs hf0 hf1 hf2 hin hcur hoff hcl hmem ho
  dsimp only at ht3
  let ev : Event SymbolicByte := ⟨.program ⟨thread t, s.instruction, 0, 0⟩,
    .shuffle ⟨.butterfly, ⟨offVal, 31, BitVec.ofInt 32 (-1)⟩, .real .f32 x, .real .f32 y⟩⟩
  let s1 := (({ s.advance with query := s.query + 1, events := s.events ++ [ev] }.write rShfl (.real .f32 y)).write pDst (.predicate (shufflePartner .butterfly (thread t).lane ⟨offVal, 31, BitVec.ofInt 32 (-1)⟩).2))
  let s2 := s1.advance.write rOther (.real .f32 y)
  let s3 := s2.advance.write rAcc (.real .f32 (x + y))
  have ht4 := step_mov_b32_real P demoParams defaultProfile t O s3 rNextRaw rAcc (x + y)
    (by simp [s3, s2, s1, MachineState.write, MachineState.advance, hs])
    (by simp [s3, s2, s1, MachineState.write, MachineState.advance]; exact hf3)
    (by simp [s3, MachineState.write, PTX.put])
  let s4 := s3.advance.write rNextRaw (.real .f32 (x + y))
  have ht5 := step_mov_u32_imm P demoParams defaultProfile t O s4 rNextOff nextOffVal
    (by simp [s4, s3, s2, s1, MachineState.write, MachineState.advance, hs])
    (by simp [s4, s3, s2, s1, MachineState.write, MachineState.advance, Nat.add_assoc]; exact hf4)
  let s5 := s4.advance.write rNextOff (.bits 32 nextOffVal)
  refine ⟨s5, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change tick (tick (tick (tick (tick s)))) = s5
    dsimp only [tick]
    rw [ht3, ht4, ht5]
  · simp [s5, s4, s3, s2, s1, MachineState.write, MachineState.advance, hs]
  · simp [s5, s4, s3, s2, s1, MachineState.write, MachineState.advance]
  · simp [s5, s4, s3, s2, s1, MachineState.write, MachineState.advance]
  · simp [s5, s4, s3, s2, s1, MachineState.write, MachineState.advance]
  · simp [s5, s4, s3, s2, s1, MachineState.write, MachineState.advance, ev, shflBflyEvent]
  · simp [s5, s4, s3, MachineState.write, MachineState.advance, PTX.put, hne_acc, hne_acc2]
  · simp [s5, s4, MachineState.write, MachineState.advance, PTX.put, hne_next]
  · simp [s5, MachineState.write, PTX.put]
  · intro r h1 h2 h3 h4 h5 h6
    simp [s5, s4, s3, s2, s1, MachineState.write, MachineState.advance, PTX.put, h1, h2, h3, h4, h5, h6]

-- Generic 4-step Round-1 butterfly+prep helper (`mov.b32` then `step_bfly_triple`)
private theorem bfly_r1_prep_triple (P : List Instruction) (t : Tid) (O : Oracle) (s : MachineState)
    (rIn rCur rShfl pDst rOff rClamp rMask rOther rAcc : Register)
    (x y : ℝ) (offVal : BitVec 32)
    (hne_cur : rCur ≠ rIn) (hne_cur_s : rCur ≠ rShfl) (hne_cur_p : rCur ≠ pDst) (hne_cur_o : rCur ≠ rOther)
    (hne_in_s : rIn ≠ rShfl) (hne_in_p : rIn ≠ pDst)
    (hne_shfl_p : rShfl ≠ pDst)
    (hne_off_in : rOff ≠ rIn) (hne_cl_in : rClamp ≠ rIn) (hne_mask_in : rMask ≠ rIn)
    (hs : s.status = .running)
    (hf0 : P[s.pc]? = some ⟨none, .scalar (.move (.raw .w32) rIn (.register rCur))⟩)
    (hf1 : P[s.pc + 1]? = some ⟨none, .shuffle ⟨.butterfly, rShfl, some pDst, .register rIn, .register rOff, .register rClamp, .register rMask⟩⟩)
    (hf2 : P[s.pc + 2]? = some ⟨none, .scalar (.move (.raw .w32) rOther (.register rShfl))⟩)
    (hf3 : P[s.pc + 3]? = some ⟨none, .scalar (.realBinary .add .f32 ⟨none, .precise, false, false⟩ rAcc (.register rCur) (.register rOther))⟩)
    (hcur : s.registers rCur = some (.real .f32 x))
    (hoff : s.registers rOff = some (.bits 32 offVal))
    (hcl : s.registers rClamp = some (.bits 32 31))
    (hmem : s.registers rMask = some (.bits 32 (BitVec.ofInt 32 (-1))))
    (ho : O s.query = .scalar (.real .f32 y)) :
    ∃ s' : MachineState,
      (MachineState.tick P geometry (coord t) defaultProfile (memory demoParams) O)^[4] s = s' ∧
      s'.status = .running ∧
      s'.pc = s.pc + 4 ∧
      s'.instruction = s.instruction + 4 ∧
      s'.query = s.query + 1 ∧
      s'.events = s.events ++ [shflBflyEvent t (s.instruction + 1) offVal x y] ∧
      s'.registers rAcc = some (.real .f32 (x + y)) ∧
      (∀ r, r ≠ rIn → r ≠ rShfl → r ≠ pDst → r ≠ rOther → r ≠ rAcc → s'.registers r = s.registers r) := by
  let tick := MachineState.tick P geometry (coord t) defaultProfile (memory demoParams) O
  have ht0 := step_mov_b32_real P demoParams defaultProfile t O s rIn rCur x hs hf0 hcur
  let s0' := s.advance.write rIn (.real .f32 x)
  have ht3 := step_bfly_triple P demoParams defaultProfile t O s0' rShfl pDst rIn rOff rClamp rMask rOther rAcc rCur
    x y offVal 31 (BitVec.ofInt 32 (-1)) hne_cur_s hne_cur_p hne_cur_o hne_shfl_p
    (by simp [s0', MachineState.write, MachineState.advance, hs])
    (by simp [s0', MachineState.write, MachineState.advance]; exact hf1)
    (by simp [s0', MachineState.write, MachineState.advance]; rw [Nat.add_assoc]; exact hf2)
    (by simp [s0', MachineState.write, MachineState.advance]; rw [Nat.add_assoc]; exact hf3)
    (by simp [s0', MachineState.write, PTX.put])
    (by simp [s0', MachineState.write, MachineState.advance, PTX.put, hne_cur, hcur])
    (by simp [s0', MachineState.write, MachineState.advance, PTX.put, hne_off_in, hoff])
    (by simp [s0', MachineState.write, MachineState.advance, PTX.put, hne_cl_in, hcl])
    (by simp [s0', MachineState.write, MachineState.advance, PTX.put, hne_mask_in, hmem])
    (by simp [s0', MachineState.write, MachineState.advance, ho])
  dsimp only at ht3
  let ev : Event SymbolicByte := ⟨.program ⟨thread t, s0'.instruction, 0, 0⟩,
    .shuffle ⟨.butterfly, ⟨offVal, 31, BitVec.ofInt 32 (-1)⟩, .real .f32 x, .real .f32 y⟩⟩
  let s1 := (({ s0'.advance with query := s0'.query + 1, events := s0'.events ++ [ev] }.write rShfl (.real .f32 y)).write pDst (.predicate (shufflePartner .butterfly (thread t).lane ⟨offVal, 31, BitVec.ofInt 32 (-1)⟩).2))
  let s2 := s1.advance.write rOther (.real .f32 y)
  let s3 := s2.advance.write rAcc (.real .f32 (x + y))
  refine ⟨s3, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change tick (tick (tick (tick s))) = s3
    dsimp only [tick]
    rw [ht0]
    exact ht3
  · simp [s3, s2, s1, s0', MachineState.write, MachineState.advance, hs]
  · simp [s3, s2, s1, s0', MachineState.write, MachineState.advance]
  · simp [s3, s2, s1, s0', MachineState.write, MachineState.advance]
  · simp [s3, s2, s1, s0', MachineState.write, MachineState.advance]
  · simp [s3, s2, s1, s0', MachineState.write, MachineState.advance, ev, shflBflyEvent]
  · simp [s3, MachineState.write, PTX.put]
  · intro r h1 h2 h3 h4 h5
    simp [s3, s2, s1, s0', MachineState.write, MachineState.advance, PTX.put, h1, h2, h3, h4, h5]

-- Phase 2: Round 0 warp butterfly reduction (`PC 14..37`, 23 steps)
private theorem buggy_phase2 (t : Tid) (s14 : MachineState)
    (hs : s14.status = .running) (hpc : s14.pc = 14) (hi : s14.instruction = 15) (hq : s14.query = 1)
    (h20 : s14.registers 20 = some (.real .f32 0))
    (h55 : s14.registers 55 = some (.real .f32 0))
    (h56 : s14.registers 56 = some (.bits 32 31))
    (h57 : s14.registers 57 = some (.bits 32 16))
    (h58 : s14.registers 58 = some (.bits 32 (BitVec.ofInt 32 (-1)))) :
    ∃ s37 : MachineState,
      (MachineState.tick buggyProgram geometry (coord t) defaultProfile (memory demoParams) (counterOracle t))^[23] s14 = s37 ∧
      s37.status = .running ∧
      s37.pc = 37 ∧ s37.instruction = 38 ∧ s37.query = 6 ∧
      s37.events = s14.events ++ buggyRound0BflyEvents t ∧
      s37.registers 18 = some (.real .f32 0) ∧
      s37.registers 56 = some (.bits 32 31) ∧
      s37.registers 57 = some (.bits 32 16) ∧
      s37.registers 58 = some (.bits 32 (BitVec.ofInt 32 (-1))) ∧
      s37.registers 61 = some (.bits 32 8) ∧
      s37.registers 64 = some (.bits 32 4) ∧
      s37.registers 67 = some (.bits 32 2) ∧
      s37.registers 70 = some (.bits 32 1) ∧
      (∀ r, r ∈ [112, 113, 114, 111, 54] → s37.registers r = s14.registers r) := by
  let tick := MachineState.tick buggyProgram geometry (coord t) defaultProfile (memory demoParams) (counterOracle t)
  obtain ⟨s19, h19, hs19, pc19, i19, q19, e19, r22, r60, r61, f19⟩ :=
    bfly_stage_prep buggyProgram t (counterOracle t) s14 59 1 55 57 56 58 21 22 20 60 61
      0 0 16 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      hs (by rw [hpc]; rfl) (by rw [hpc]; rfl) (by rw [hpc]; rfl) (by rw [hpc]; rfl) (by rw [hpc]; rfl)
      h55 h20 h57 h56 h58 (by rw [hq]; rfl)
  simp only [add_zero] at r22 r60
  have hpc19 : s19.pc = 19 := by omega
  have hi19 : s19.instruction = 20 := by omega
  have hq19 : s19.query = 2 := by omega
  obtain ⟨s24, h24, hs24, pc24, i24, q24, e24, r24, r63, r64, f24⟩ :=
    bfly_stage_prep buggyProgram t (counterOracle t) s19 62 2 60 61 56 58 23 24 22 63 64
      0 0 8 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      hs19 (by rw [hpc19]; rfl) (by rw [hpc19]; rfl) (by rw [hpc19]; rfl) (by rw [hpc19]; rfl) (by rw [hpc19]; rfl)
      r60 r22 r61 (by rw [f19 56 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h56)
      (by rw [f19 58 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h58)
      (by rw [hq19]; rfl)
  simp only [add_zero] at r24 r63
  have hpc24 : s24.pc = 24 := by omega
  have hi24 : s24.instruction = 25 := by omega
  have hq24 : s24.query = 3 := by omega
  obtain ⟨s29, h29, hs29, pc29, i29, q29, e29, r26, r66, r67, f29⟩ :=
    bfly_stage_prep buggyProgram t (counterOracle t) s24 65 3 63 64 56 58 25 26 24 66 67
      0 0 4 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      hs24 (by rw [hpc24]; rfl) (by rw [hpc24]; rfl) (by rw [hpc24]; rfl) (by rw [hpc24]; rfl) (by rw [hpc24]; rfl)
      r63 r24 r64 (by rw [f24 56 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        f19 56 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h56)
      (by rw [f24 58 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        f19 58 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h58)
      (by rw [hq24]; rfl)
  simp only [add_zero] at r26 r66
  have hpc29 : s29.pc = 29 := by omega
  have hi29 : s29.instruction = 30 := by omega
  have hq29 : s29.query = 4 := by omega
  obtain ⟨s34, h34, hs34, pc34, i34, q34, e34, r28, r69, r70, f34⟩ :=
    bfly_stage_prep buggyProgram t (counterOracle t) s29 68 4 66 67 56 58 27 28 26 69 70
      0 0 2 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      hs29 (by rw [hpc29]; rfl) (by rw [hpc29]; rfl) (by rw [hpc29]; rfl) (by rw [hpc29]; rfl) (by rw [hpc29]; rfl)
      r66 r26 r67 (by rw [f29 56 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        f24 56 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        f19 56 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h56)
      (by rw [f29 58 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        f24 58 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        f19 58 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h58)
      (by rw [hq29]; rfl)
  simp only [add_zero] at r28 r69
  have hpc34 : s34.pc = 34 := by omega
  have hi34 : s34.instruction = 35 := by omega
  have hq34 : s34.query = 5 := by omega
  have h56_34 : s34.registers 56 = some (.bits 32 31) := by
    rw [f34 56 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        f29 56 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        f24 56 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        f19 56 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h56
  have h58_34 : s34.registers 58 = some (.bits 32 (BitVec.ofInt 32 (-1))) := by
    rw [f34 58 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        f29 58 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        f24 58 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        f19 58 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h58
  have ht34 := step_bfly_triple buggyProgram demoParams defaultProfile t (counterOracle t) s34
    71 5 69 70 56 58 29 18 28 0 0 1 31 (BitVec.ofInt 32 (-1))
    (by decide) (by decide) (by decide) (by decide) hs34
    (by rw [hpc34]; rfl) (by rw [hpc34]; rfl) (by rw [hpc34]; rfl)
    r69 r28 r70 h56_34 h58_34 (by rw [hq34]; rfl)
  dsimp only at ht34
  let ev34 : Event SymbolicByte := ⟨.program ⟨thread t, s34.instruction, 0, 0⟩,
    .shuffle ⟨.butterfly, ⟨1, 31, BitVec.ofInt 32 (-1)⟩, .real .f32 0, .real .f32 0⟩⟩
  let s35 := (({ s34.advance with query := s34.query + 1, events := s34.events ++ [ev34] }.write 71 (.real .f32 0)).write 5 (.predicate (shufflePartner .butterfly (thread t).lane ⟨1, 31, BitVec.ofInt 32 (-1)⟩).2))
  let s36 := s35.advance.write 29 (.real .f32 0)
  let s37 := s36.advance.write 18 (.real .f32 (0 + 0))
  have hf_iter : tick^[23] s14 = s37 := by
    change tick^[3] (tick^[5] (tick^[5] (tick^[5] (tick^[5] s14)))) = s37
    dsimp only [tick]
    rw [h19, h24, h29, h34]
    exact ht34
  refine ⟨s37, hf_iter, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [s37, s36, s35, MachineState.write, MachineState.advance, hs34]
  · simp [s37, s36, s35, MachineState.write, MachineState.advance, hpc34]
  · simp [s37, s36, s35, MachineState.write, MachineState.advance, hi34]
  · simp [s37, s36, s35, MachineState.write, MachineState.advance, hq34]
  · simp [s37, s36, s35, MachineState.write, MachineState.advance, ev34, e34, e29, e24, e19,
      hi34, hi29, hi24, hi19, hi, buggyRound0BflyEvents, shflBflyEvent, List.append_assoc]
  · simp [s37, MachineState.write, PTX.put]
  · simp [s37, s36, s35, MachineState.write, MachineState.advance, PTX.put, h56_34]
  · simp [s37, s36, s35, MachineState.write, MachineState.advance, PTX.put,
      f34 57 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      f29 57 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      f24 57 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      f19 57 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), h57]
  · simp [s37, s36, s35, MachineState.write, MachineState.advance, PTX.put, h58_34]
  · simp [s37, s36, s35, MachineState.write, MachineState.advance, PTX.put,
      f34 61 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      f29 61 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      f24 61 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), r61]
  · simp [s37, s36, s35, MachineState.write, MachineState.advance, PTX.put,
      f34 64 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      f29 64 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), r64]
  · simp [s37, s36, s35, MachineState.write, MachineState.advance, PTX.put,
      f34 67 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), r67]
  · simp [s37, s36, s35, MachineState.write, MachineState.advance, PTX.put, r70]
  · intro r hr
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hr
    have hn : ∀ x ∈ ([71, 5, 29, 18, 68, 4, 27, 28, 69, 70, 65, 3, 25, 26, 66, 67,
        62, 2, 23, 24, 63, 64, 59, 1, 21, 22, 60, 61] : List Register), r ≠ x := by
      rcases hr with rfl | rfl | rfl | rfl | rfl <;> decide
    simp only [s37, s36, s35, MachineState.write, MachineState.advance, PTX.put,
      hn 18 (by decide), hn 29 (by decide), hn 5 (by decide), hn 71 (by decide), ite_false]
    rw [f34 r (hn 68 (by decide)) (hn 4 (by decide)) (hn 27 (by decide)) (hn 28 (by decide)) (hn 69 (by decide)) (hn 70 (by decide)),
        f29 r (hn 65 (by decide)) (hn 3 (by decide)) (hn 25 (by decide)) (hn 26 (by decide)) (hn 66 (by decide)) (hn 67 (by decide)),
        f24 r (hn 62 (by decide)) (hn 2 (by decide)) (hn 23 (by decide)) (hn 24 (by decide)) (hn 63 (by decide)) (hn 64 (by decide)),
        f19 r (hn 59 (by decide)) (hn 1 (by decide)) (hn 21 (by decide)) (hn 22 (by decide)) (hn 60 (by decide)) (hn 61 (by decide))]

-- Phase 3: PC 37..49 (branch + optional st.shared + bar.sync)
private theorem buggy_phase3 (t : Tid) (s37 : MachineState)
    (hs : s37.status = .running) (hpc : s37.pc = 37) (hi : s37.instruction = 38) (hq : s37.query = 6)
    (h54 : s37.registers 54 = some (.bits 32 (BitVec.ofNat 32 t.val)))
    (h18 : s37.registers 18 = some (.real .f32 0))
    (h70 : s37.registers 70 = some (.bits 32 1)) :
    ∃ s49 : MachineState,
      (MachineState.tick buggyProgram geometry (coord t) defaultProfile (memory demoParams) (counterOracle t))^[if isWarpLeader t then 12 else 7] s37 = s49 ∧
      s49.status = .running ∧
      s49.pc = 49 ∧
      s49.instruction = (if isWarpLeader t then 50 else 45) ∧
      s49.query = 6 ∧
      s49.events = s37.events ++
        (if isWarpLeader t then
          [memStoreEvent t 45 (buggySharedAccess (if t.val < 32 then 0 else 4) (by split_ifs <;> omega) 0)]
         else []) ++
        [barArriveEvent t (if isWarpLeader t then 49 else 44), barReturnEvent t (if isWarpLeader t then 49 else 44)] ∧
      s49.registers 6 = some (.predicate (!isWarpLeader t)) ∧
      s49.registers 8 = some (.predicate (isWarpLeader t)) ∧
      s49.registers 79 = some (.bits 32 0) ∧
      s49.registers 78 = some (.bits 32 64) ∧
      (∀ r, r ∈ [112, 113, 114, 111, 54, 56, 57, 58, 61, 64, 67, 70] → s49.registers r = s37.registers r) := by
  let tick := MachineState.tick buggyProgram geometry (coord t) defaultProfile (memory demoParams) (counterOracle t)
  have ht37 := step_and_b32_imm buggyProgram demoParams defaultProfile t (counterOracle t) s37 53 54
    (BitVec.ofNat 32 t.val) 31 hs (by rw [hpc]; rfl) h54
  rw [show (BitVec.ofNat 32 t.val &&& (31 : BitVec 32)) = BitVec.ofNat 32 (t.val % 32) from tid_and31 t] at ht37
  let s38 := s37.advance.write 53 (.bits 32 (BitVec.ofNat 32 (t.val % 32)))
  have ht38 := step_setp_s32_imm buggyProgram demoParams defaultProfile t (counterOracle t) s38 .ne 6 53
    (BitVec.ofNat 32 (t.val % 32)) 0
    (by simp [s38, MachineState.write, MachineState.advance, hs])
    (by simp [s38, MachineState.write, MachineState.advance, hpc]; rfl)
    (by simp [s38, MachineState.write, PTX.put])
  rw [tid_isNotLeader] at ht38
  let s39 := s38.advance.write 6 (.predicate (!isWarpLeader t))
  have ht39 := step_bra_pred buggyProgram demoParams defaultProfile t (counterOracle t) s39 6 45 (!isWarpLeader t)
    (by simp [s39, s38, MachineState.write, MachineState.advance, hs])
    (by simp [s39, s38, MachineState.write, MachineState.advance, hpc]; rfl)
    (by simp [s39, MachineState.write, PTX.put])
  by_cases hl : isWarpLeader t = true
  · simp only [hl, Bool.not_true, Bool.false_eq_true, ite_false, ite_true] at ht39 ⊢
    let s40 := s39.advance
    have ht40 := step_shr_u32_imm buggyProgram demoParams defaultProfile t (counterOracle t) s40 73 54
      (BitVec.ofNat 32 t.val) 3
      (by simp [s40, s39, s38, MachineState.write, MachineState.advance, hs])
      (by simp [s40, s39, s38, MachineState.write, MachineState.advance, hpc]; rfl)
      (by simp [s40, s39, s38, MachineState.write, MachineState.advance, PTX.put, h54])
    let s41 := s40.advance.write 73 (.bits 32 (integerShift false false (BitVec.ofNat 32 t.val) 3))
    have ht41 := step_and_b32_imm buggyProgram demoParams defaultProfile t (counterOracle t) s41 74 73
      (integerShift false false (BitVec.ofNat 32 t.val) 3) 536870908
      (by simp [s41, s40, s39, s38, MachineState.write, MachineState.advance, hs])
      (by simp [s41, s40, s39, s38, MachineState.write, MachineState.advance, hpc]; rfl)
      (by simp [s41, MachineState.write, PTX.put])
    let s42 := s41.advance.write 74 (.bits 32 ((integerShift false false (BitVec.ofNat 32 t.val) 3) &&& 536870908))
    have ht42 := step_mov_u32_imm buggyProgram demoParams defaultProfile t (counterOracle t) s42 75 0
      (by simp [s42, s41, s40, s39, s38, MachineState.write, MachineState.advance, hs])
      (by simp [s42, s41, s40, s39, s38, MachineState.write, MachineState.advance, hpc]; rfl)
    let s43 := s42.advance.write 75 (.bits 32 0)
    have ht43 := step_add_u32 buggyProgram demoParams defaultProfile t (counterOracle t) s43 76 75 74
      0 ((integerShift false false (BitVec.ofNat 32 t.val) 3) &&& 536870908)
      (by simp [s43, s42, s41, s40, s39, s38, MachineState.write, MachineState.advance, hs])
      (by simp [s43, s42, s41, s40, s39, s38, MachineState.write, MachineState.advance, hpc]; rfl)
      (by simp [s43, MachineState.write, PTX.put])
      (by simp [s43, s42, MachineState.write, MachineState.advance, PTX.put])
    let s44 := s43.advance.write 76 (.bits 32 (0 + ((integerShift false false (BitVec.ofNat 32 t.val) 3) &&& 536870908)))
    have hp44 : s44.memoryPointer geometry (coord t) ⟨.register 76, 0⟩ =
        .ok (BitVec.ofNat 64 (if t.val < 32 then 0 else 4)) := by
      rw [mp_reg32_zero s44 t 76 (0 + ((integerShift false false (BitVec.ofNat 32 t.val) 3) &&& 536870908))
        (by simp [s44, MachineState.write, PTX.put])]
      exact congrArg Except.ok (leader_shared_offset t hl)
    have ha44 := shared_store_f32_access demoParams t (if t.val < 32 then 0 else 4)
      (by split_ifs <;> omega) (by split_ifs <;> decide) 0
    let acc44 := buggySharedAccess (if t.val < 32 then 0 else 4) (by split_ifs <;> omega) 0
    have ht44 := step_st_f32 (O := counterOracle t) buggyProgram demoParams defaultProfile t .sharedCTA (.inl rfl)
      s44 (.register 18) ⟨.register 76, 0⟩ _ 0 acc44
      (by simp [s44, s43, s42, s41, s40, s39, s38, MachineState.write, MachineState.advance, hs])
      (by simp [s44, s43, s42, s41, s40, s39, s38, MachineState.write, MachineState.advance, hpc]; rfl)
      hp44
      (by simp [MachineState.operand, s44, s43, s42, s41, s40, s39, s38, MachineState.write, MachineState.advance, PTX.put, h18])
      ha44
      rfl
      (check_entry_param_shared demoParams t acc44.footprint rfl)
    let s45 := (s44.emitMemory geometry (coord t)
      ⟨.gpuThread (thread t), .store, ⟨.weak, none, .generic⟩, none, some acc44⟩).advance
    have ht45 := step_setp_s32_imm buggyProgram demoParams defaultProfile t (counterOracle t) s45 .eq 8 53
      (BitVec.ofNat 32 (t.val % 32)) 0
      (by simp [s45, s44, s43, s42, s41, s40, s39, s38, MachineState.write, MachineState.advance, MachineState.emitMemory, hs])
      (by simp [s45, s44, s43, s42, s41, s40, s39, s38, MachineState.write, MachineState.advance, MachineState.emitMemory, hpc]; rfl)
      (by simp [s45, s44, s43, s42, s41, s40, s39, s38, MachineState.write, MachineState.advance, MachineState.emitMemory, PTX.put])
    rw [tid_isLeader] at ht45
    let s46 := s45.advance.write 8 (.predicate (isWarpLeader t))
    have ht46 := step_mov_u32_imm buggyProgram demoParams defaultProfile t (counterOracle t) s46 79 0
      (by simp [s46, s45, s44, s43, s42, s41, s40, s39, s38, MachineState.write, MachineState.advance, MachineState.emitMemory, hs])
      (by simp [s46, s45, s44, s43, s42, s41, s40, s39, s38, MachineState.write, MachineState.advance, MachineState.emitMemory, hpc]; rfl)
    let s47 := s46.advance.write 79 (.bits 32 0)
    have ht47 := step_mov_u32_imm buggyProgram demoParams defaultProfile t (counterOracle t) s47 78 64
      (by simp [s47, s46, s45, s44, s43, s42, s41, s40, s39, s38, MachineState.write, MachineState.advance, MachineState.emitMemory, hs])
      (by simp [s47, s46, s45, s44, s43, s42, s41, s40, s39, s38, MachineState.write, MachineState.advance, MachineState.emitMemory, hpc]; rfl)
    let s48 := s47.advance.write 78 (.bits 32 64)
    have ht48 := step_bar_sync buggyProgram demoParams defaultProfile t (counterOracle t) s48 70 78
      (by simp [s48, s47, s46, s45, s44, s43, s42, s41, s40, s39, s38, MachineState.write, MachineState.advance, MachineState.emitMemory, hs])
      (by simp [s48, s47, s46, s45, s44, s43, s42, s41, s40, s39, s38, MachineState.write, MachineState.advance, MachineState.emitMemory, hpc]; rfl)
      (by simp [s48, s47, s46, s45, s44, s43, s42, s41, s40, s39, s38, MachineState.write, MachineState.advance, MachineState.emitMemory, PTX.put, h70])
      (by simp [s48, MachineState.write, PTX.put])
    let s49 := (s48.emitKinds geometry (coord t) [.barrierArrive ⟨1, some 64, true⟩, .barrierReturn ⟨1, some 64, true⟩]).advance
    refine ⟨s49, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · change tick (tick (tick (tick (tick (tick (tick (tick (tick (tick (tick (tick s37))))))))))) = s49
      dsimp only [tick]
      rw [ht37, ht38, ht39, ht40, ht41, ht42, ht43, ht44, ht45, ht46, ht47, ht48]
    · simp [s49, s48, s47, s46, s45, s44, s43, s42, s41, s40, s39, s38, MachineState.write, MachineState.advance, MachineState.emitMemory, MachineState.emitKinds, hs]
    · simp [s49, s48, s47, s46, s45, s44, s43, s42, s41, s40, s39, s38, MachineState.write, MachineState.advance, MachineState.emitMemory, MachineState.emitKinds, hpc]
    · simp [s49, s48, s47, s46, s45, s44, s43, s42, s41, s40, s39, s38, MachineState.write, MachineState.advance, MachineState.emitMemory, MachineState.emitKinds, hi]
    · simp [s49, s48, s47, s46, s45, s44, s43, s42, s41, s40, s39, s38, MachineState.write, MachineState.advance, MachineState.emitMemory, MachineState.emitKinds, hq]
    · simp [s49, s48, s47, s46, s45, s44, s43, s42, s41, s40, s39, s38, MachineState.write, MachineState.advance, MachineState.emitMemory, MachineState.emitKinds, hi, acc44, memStoreEvent, barArriveEvent, barReturnEvent, thread, List.zipIdx]
    · simp [s49, s48, s47, s46, s45, s44, s43, s42, s41, s40, s39, MachineState.write, MachineState.advance, MachineState.emitMemory, MachineState.emitKinds, PTX.put, hl]
    · simp [s49, s48, s47, s46, MachineState.write, MachineState.advance, MachineState.emitKinds, PTX.put, hl]
    · simp [s49, s48, s47, MachineState.write, MachineState.advance, MachineState.emitKinds, PTX.put]
    · simp [s49, s48, MachineState.write, MachineState.advance, MachineState.emitKinds, PTX.put]
    · intro r hr
      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [s49, s48, s47, s46, s45, s44, s43, s42, s41, s40, s39, s38,
          MachineState.write, MachineState.advance, MachineState.emitMemory, MachineState.emitKinds, PTX.put]
  · have hnl : isWarpLeader t = false := Bool.eq_false_iff.mpr hl
    simp only [hnl, Bool.not_false, Bool.true_eq_false, ite_true, ite_false] at ht39 ⊢
    let s45 := { s39 with pc := 45, instruction := s39.instruction + 1 }
    have ht45 := step_setp_s32_imm buggyProgram demoParams defaultProfile t (counterOracle t) s45 .eq 8 53
      (BitVec.ofNat 32 (t.val % 32)) 0
      (by simp [s45, s39, s38, MachineState.write, MachineState.advance, hs])
      (by simp [s45]; rfl)
      (by simp [s45, s39, s38, MachineState.write, MachineState.advance, PTX.put])
    rw [tid_isLeader] at ht45
    let s46 := s45.advance.write 8 (.predicate (isWarpLeader t))
    have ht46 := step_mov_u32_imm buggyProgram demoParams defaultProfile t (counterOracle t) s46 79 0
      (by simp [s46, s45, s39, s38, MachineState.write, MachineState.advance, hs])
      (by simp [s46, s45, MachineState.write, MachineState.advance]; rfl)
    let s47 := s46.advance.write 79 (.bits 32 0)
    have ht47 := step_mov_u32_imm buggyProgram demoParams defaultProfile t (counterOracle t) s47 78 64
      (by simp [s47, s46, s45, s39, s38, MachineState.write, MachineState.advance, hs])
      (by simp [s47, s46, s45, MachineState.write, MachineState.advance]; rfl)
    let s48 := s47.advance.write 78 (.bits 32 64)
    have ht48 := step_bar_sync buggyProgram demoParams defaultProfile t (counterOracle t) s48 70 78
      (by simp [s48, s47, s46, s45, s39, s38, MachineState.write, MachineState.advance, hs])
      (by simp [s48, s47, s46, s45, MachineState.write, MachineState.advance]; rfl)
      (by simp [s48, s47, s46, s45, s39, s38, MachineState.write, MachineState.advance, PTX.put, h70])
      (by simp [s48, MachineState.write, PTX.put])
    let s49 := (s48.emitKinds geometry (coord t) [.barrierArrive ⟨1, some 64, true⟩, .barrierReturn ⟨1, some 64, true⟩]).advance
    refine ⟨s49, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · change tick (tick (tick (tick (tick (tick (tick s37)))))) = s49
      dsimp only [tick]
      rw [ht37, ht38, ht39, ht45, ht46, ht47, ht48]
    · simp [s49, s48, s47, s46, s45, s39, s38, MachineState.write, MachineState.advance, MachineState.emitKinds, hs]
    · simp [s49, s48, s47, s46, s45, MachineState.write, MachineState.advance, MachineState.emitKinds]
    · simp [s49, s48, s47, s46, s45, s39, s38, MachineState.write, MachineState.advance, MachineState.emitKinds, hi]
    · simp [s49, s48, s47, s46, s45, s39, s38, MachineState.write, MachineState.advance, MachineState.emitKinds, hq]
    · simp [s49, s48, s47, s46, s45, s39, s38, MachineState.write, MachineState.advance, MachineState.emitKinds, hi, barArriveEvent, barReturnEvent, thread, List.zipIdx]
    · simp [s49, s48, s47, s46, s45, s39, MachineState.write, MachineState.advance, MachineState.emitKinds, PTX.put, hnl]
    · simp [s49, s48, s47, s46, MachineState.write, MachineState.advance, MachineState.emitKinds, PTX.put, hnl]
    · simp [s49, s48, s47, MachineState.write, MachineState.advance, MachineState.emitKinds, PTX.put]
    · simp [s49, s48, MachineState.write, MachineState.advance, MachineState.emitKinds, PTX.put]
    · intro r hr
      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [s49, s48, s47, s46, s45, s39, s38,
          MachineState.write, MachineState.advance, MachineState.emitKinds, PTX.put]

-- Phase 4a: PC 49..57
private theorem buggy_phase4a (t : Tid) (s49 : MachineState)
    (hs : s49.status = .running) (hpc : s49.pc = 49) (hq : s49.query = 6)
    (h8 : s49.registers 8 = some (.predicate (isWarpLeader t)))
    (h79 : s49.registers 79 = some (.bits 32 0))
    (h56 : s49.registers 56 = some (.bits 32 31))
    (h58 : s49.registers 58 = some (.bits 32 (BitVec.ofInt 32 (-1)))) :
    let r0Val : ℝ := if t.val < 32 then 32 else 0
    let idxIn : ℝ := if isWarpLeader t then r0Val else 0
    ∃ s57 : MachineState,
      (MachineState.tick buggyProgram geometry (coord t) defaultProfile (memory demoParams) (counterOracle t))^[8] s49 = s57 ∧
      s57.status = .running ∧
      s57.pc = 57 ∧ s57.instruction = s49.instruction + 8 ∧ s57.query = 9 ∧
      s57.events = s49.events ++
        [ memLoadEvent t s49.instruction (buggySharedAccess 4 (by decide) r0Val)
        , memLoadEvent t (s49.instruction + 1) (buggySharedAccess 0 (by decide) 0)
        , shflIdxEvent t (s49.instruction + 5) idxIn r0Val ] ∧
      s57.registers 35 = some (.real .f32 r0Val) ∧
      (∀ r, r ∈ [112, 113, 114, 111, 54, 6, 8, 56, 57, 58, 61, 64, 67, 70, 78, 79] → s57.registers r = s49.registers r) := by
  let tick := MachineState.tick buggyProgram geometry (coord t) defaultProfile (memory demoParams) (counterOracle t)
  let r0Val : ℝ := if t.val < 32 then 32 else 0
  have ha49 := shared_store_f32_access demoParams t 4 (by decide) (by decide) r0Val
  have ho49 : counterOracle t s49.query = .scalar (.real .f32 r0Val) := by rw [hq]; rfl
  have ht49 := step_ld_f32 buggyProgram demoParams defaultProfile t .sharedCTA (.inl rfl) (by decide)
    (counterOracle t) s49 30 ⟨.immediate (.bits 32 0), 4⟩ 4 r0Val (buggySharedAccess 4 (by decide) r0Val)
    hs (by rw [hpc]; rfl) (mp_imm32_off s49 t 4) ho49 ha49
  let s50 := ({(s49.emitMemory geometry (coord t)
    ⟨.gpuThread (thread t), .load, ⟨.weak, none, .generic⟩, some (buggySharedAccess 4 (by decide) r0Val), none⟩).advance
    with query := s49.query + 1}).write 30 (.real .f32 r0Val)
  have ha50 := shared_store_f32_access demoParams t 0 (by decide) (by decide) 0
  have ho50 : counterOracle t s50.query = .scalar (.real .f32 0) := by
    have hq50 : s50.query = 7 := by simp [s50, MachineState.write, MachineState.advance, MachineState.emitMemory, hq]
    rw [hq50]; rfl
  have ht50 := step_ld_f32 buggyProgram demoParams defaultProfile t .sharedCTA (.inl rfl) (by decide)
    (counterOracle t) s50 31 ⟨.immediate (.bits 32 0), 0⟩ 0 0 (buggySharedAccess 0 (by decide) 0)
    (by simp [s50, MachineState.write, MachineState.advance, MachineState.emitMemory, hs])
    (by simp [s50, MachineState.write, MachineState.advance, MachineState.emitMemory, hpc]; rfl)
    (mp_imm32_off s50 t 0) ho50 ha50
  let s51 := ({(s50.emitMemory geometry (coord t)
    ⟨.gpuThread (thread t), .load, ⟨.weak, none, .generic⟩, some (buggySharedAccess 0 (by decide) 0), none⟩).advance
    with query := s50.query + 1}).write 31 (.real .f32 0)
  have ht51 := step_add_f32 buggyProgram demoParams defaultProfile t (counterOracle t) s51 32 31 30 0 r0Val
    (by simp [s51, s50, MachineState.write, MachineState.advance, MachineState.emitMemory, hs])
    (by simp [s51, s50, MachineState.write, MachineState.advance, MachineState.emitMemory, hpc]; rfl)
    (by simp [s51, MachineState.write, PTX.put])
    (by simp [s51, s50, MachineState.write, MachineState.advance, MachineState.emitMemory, PTX.put])
  rw [zero_add] at ht51
  let s52 := s51.advance.write 32 (.real .f32 r0Val)
  have ht52 := step_selp_f32 buggyProgram demoParams defaultProfile t (counterOracle t) s52 33 32 31 8 r0Val 0 (isWarpLeader t)
    (by simp [s52, s51, s50, MachineState.write, MachineState.advance, MachineState.emitMemory, hs])
    (by simp [s52, s51, s50, MachineState.write, MachineState.advance, MachineState.emitMemory, hpc]; rfl)
    (by simp [s52, MachineState.write, PTX.put])
    (by simp [s52, s51, MachineState.write, MachineState.advance, PTX.put])
    (by simp [s52, s51, s50, MachineState.write, MachineState.advance, MachineState.emitMemory, PTX.put, h8])
  let idxIn : ℝ := if isWarpLeader t then r0Val else 0
  have ht52' := show MachineState.tick buggyProgram geometry (coord t) defaultProfile (memory demoParams) (counterOracle t) s52 =
      s52.advance.write 33 (.real .f32 idxIn) by simpa [idxIn] using ht52
  let s53 := s52.advance.write 33 (.real .f32 idxIn)
  have ht53 := step_mov_b32_real buggyProgram demoParams defaultProfile t (counterOracle t) s53 81 33 idxIn
    (by simp [s53, s52, s51, s50, MachineState.write, MachineState.advance, MachineState.emitMemory, hs])
    (by simp [s53, s52, s51, s50, MachineState.write, MachineState.advance, MachineState.emitMemory, hpc]; rfl)
    (by simp [s53, MachineState.write, PTX.put])
  let s54 := s53.advance.write 81 (.real .f32 idxIn)
  have ho54 : counterOracle t s54.query = .scalar (.real .f32 r0Val) := by
    have hq54 : s54.query = 8 := by
      simp [s54, s53, s52, s51, s50, MachineState.write, MachineState.advance, MachineState.emitMemory, hq]
    rw [hq54]; rfl
  have ht54 := step_shfl_real buggyProgram demoParams defaultProfile t (counterOracle t) s54 .index 84 9 81 79 56 58
    idxIn r0Val 0 31 (BitVec.ofInt 32 (-1))
    (by simp [s54, s53, s52, s51, s50, MachineState.write, MachineState.advance, MachineState.emitMemory, hs])
    (by simp [s54, s53, s52, s51, s50, MachineState.write, MachineState.advance, MachineState.emitMemory, hpc]; rfl)
    (by simp [s54, MachineState.write, PTX.put])
    (by simp [s54, s53, s52, s51, s50, MachineState.write, MachineState.advance, MachineState.emitMemory, PTX.put, h79])
    (by simp [s54, s53, s52, s51, s50, MachineState.write, MachineState.advance, MachineState.emitMemory, PTX.put, h56])
    (by simp [s54, s53, s52, s51, s50, MachineState.write, MachineState.advance, MachineState.emitMemory, PTX.put, h58])
    ho54
  dsimp only at ht54
  let ev54 : Event SymbolicByte := ⟨.program ⟨thread t, s54.instruction, 0, 0⟩,
    .shuffle ⟨.index, ⟨0, 31, BitVec.ofInt 32 (-1)⟩, .real .f32 idxIn, .real .f32 r0Val⟩⟩
  let s55 := (({ s54.advance with query := s54.query + 1, events := s54.events ++ [ev54] }.write 84 (.real .f32 r0Val)).write 9 (.predicate (shufflePartner .index (thread t).lane ⟨0, 31, BitVec.ofInt 32 (-1)⟩).2))
  have ht55 := step_mov_b32_real buggyProgram demoParams defaultProfile t (counterOracle t) s55 34 84 r0Val
    (by simp [s55, s54, s53, s52, s51, s50, MachineState.write, MachineState.advance, MachineState.emitMemory, hs])
    (by simp [s55, s54, s53, s52, s51, s50, MachineState.write, MachineState.advance, MachineState.emitMemory, hpc]; rfl)
    (by simp [s55, MachineState.write, PTX.put])
  let s56 := s55.advance.write 34 (.real .f32 r0Val)
  have ht56 := step_add_f32_zero buggyProgram demoParams defaultProfile t (counterOracle t) s56 35 34 r0Val
    (by simp [s56, s55, s54, s53, s52, s51, s50, MachineState.write, MachineState.advance, MachineState.emitMemory, hs])
    (by simp [s56, s55, s54, s53, s52, s51, s50, MachineState.write, MachineState.advance, MachineState.emitMemory, hpc]; rfl)
    (by simp [s56, MachineState.write, PTX.put])
  let s57 := s56.advance.write 35 (.real .f32 r0Val)
  refine ⟨s57, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change tick (tick (tick (tick (tick (tick (tick (tick s49))))))) = s57
    dsimp only [tick]
    rw [ht49, ht50, ht51, ht52', ht53, ht54, ht55, ht56]
  · simp [s57, s56, s55, s54, s53, s52, s51, s50, MachineState.write, MachineState.advance, MachineState.emitMemory, hs]
  · simp [s57, s56, s55, s54, s53, s52, s51, s50, MachineState.write, MachineState.advance, MachineState.emitMemory, hpc]
  · simp [s57, s56, s55, s54, s53, s52, s51, s50, MachineState.write, MachineState.advance, MachineState.emitMemory]
  · simp [s57, s56, s55, s54, s53, s52, s51, s50, MachineState.write, MachineState.advance, MachineState.emitMemory, hq]
  · simp [s57, s56, s55, s54, s53, s52, s51, s50, MachineState.write, MachineState.advance, MachineState.emitMemory, ev54, memLoadEvent, shflIdxEvent, thread, List.append_assoc, idxIn, r0Val]
  · simp [s57, MachineState.write, PTX.put, r0Val]
  · intro r hr
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [s57, s56, s55, s54, s53, s52, s51, s50,
        MachineState.write, MachineState.advance, MachineState.emitMemory, PTX.put]

-- Phase 4b: PC 57..64
private theorem buggy_phase4b (t : Tid) (s57 : MachineState)
    (hs : s57.status = .running) (hpc : s57.pc = 57) (hq : s57.query = 9)
    (h113 : s57.registers 113 = some (.bits 64 (parameterPointer demoParams 2)))
    (h112 : s57.registers 112 = some (.bits 64 (parameterPointer demoParams 1)))
    (h111 : s57.registers 111 = some (.bits 64 (BitVec.ofNat 64 t.val)))
    (h35 : s57.registers 35 = some (.real .f32 (if t.val < 32 then 32 else 0))) :
    let r0Val : ℝ := if t.val < 32 then 32 else 0
    ∃ s64 : MachineState,
      (MachineState.tick buggyProgram geometry (coord t) defaultProfile (memory demoParams) (counterOracle t))^[7] s57 = s64 ∧
      s64.status = .running ∧
      s64.pc = 64 ∧ s64.instruction = s57.instruction + 7 ∧ s64.query = 10 ∧
      s64.events = s57.events ++
        [ memStoreEvent t (s57.instruction + 3) (buggyGlobalAccess .out0 t r0Val)
        , memLoadEvent t (s57.instruction + 6) (buggyGlobalAccess .in1 t 1) ] ∧
      s64.registers 120 = some (.bits 64 (BitVec.ofNat 64 (4 * t.val))) ∧
      s64.registers 36 = some (.real .f32 1) ∧
      (∀ r, r ∈ [114, 54, 6, 8, 56, 57, 58, 61, 64, 67, 70, 78, 79] → s64.registers r = s57.registers r) := by
  let tick := MachineState.tick buggyProgram geometry (coord t) defaultProfile (memory demoParams) (counterOracle t)
  let r0Val : ℝ := if t.val < 32 then 32 else 0
  have ht57 := step_cvta_global buggyProgram demoParams defaultProfile t (counterOracle t) s57 119 113
    (parameterPointer demoParams 2) hs (by rw [hpc]; rfl) h113
  let s58 := s57.advance.write 119 (.bits 64 (parameterPointer demoParams 2))
  have ht58 := step_shl_b64_imm buggyProgram demoParams defaultProfile t (counterOracle t) s58 120 111
    (BitVec.ofNat 64 t.val) 2
    (by simp [s58, MachineState.write, MachineState.advance, hs])
    (by simp [s58, MachineState.write, MachineState.advance, hpc]; rfl)
    (by simp [s58, MachineState.write, MachineState.advance, PTX.put, h111])
  rw [tid_shl2] at ht58
  let s59 := s58.advance.write 120 (.bits 64 (BitVec.ofNat 64 (4 * t.val)))
  have ht59 := step_add_u64 buggyProgram demoParams defaultProfile t (counterOracle t) s59 121 119 120
    (parameterPointer demoParams 2) (BitVec.ofNat 64 (4 * t.val))
    (by simp [s59, s58, MachineState.write, MachineState.advance, hs])
    (by simp [s59, s58, MachineState.write, MachineState.advance, hpc]; rfl)
    (by simp [s59, s58, MachineState.write, MachineState.advance, PTX.put])
    (by simp [s59, MachineState.write, PTX.put])
  rw [tid_ptr_add 2 demoParams .out0 rfl (demo_noWrap .out0) t] at ht59
  let s60 := s59.advance.write 121 (.bits 64 (BitVec.ofNat 64 (demoParams.base .out0 + 4 * t.val)))
  have hp60 := mp_reg64 s60 t 121 (BitVec.ofNat 64 (demoParams.base .out0 + 4 * t.val)) (by simp [s60, MachineState.write, PTX.put])
  have ha60 := global_f32_access demoParams t .out0 demo_noWrap (demo_aligned .out0) demo_disjoint t r0Val
  have ht60 := step_st_f32 (O := counterOracle t) buggyProgram demoParams defaultProfile t .global (.inr rfl)
    s60 (.register 35) ⟨.register 121, 0⟩ (BitVec.ofNat 64 (demoParams.base .out0 + 4 * t.val)) r0Val (buggyGlobalAccess .out0 t r0Val)
    (by simp [s60, s59, s58, MachineState.write, MachineState.advance, hs])
    (by simp [s60, s59, s58, MachineState.write, MachineState.advance, hpc]; rfl)
    hp60
    (by simp [MachineState.operand, s60, s59, s58, MachineState.write, MachineState.advance, PTX.put, h35, r0Val])
    ha60 rfl (check_entry_param_global demoParams t (buggyGlobalAccess .out0 t r0Val).footprint rfl)
  let s61 := (s60.emitMemory geometry (coord t)
    ⟨.gpuThread (thread t), .store, ⟨.weak, none, .generic⟩, none, some (buggyGlobalAccess .out0 t r0Val)⟩).advance
  have ht61 := step_cvta_global buggyProgram demoParams defaultProfile t (counterOracle t) s61 122 112
    (parameterPointer demoParams 1)
    (by simp [s61, s60, s59, s58, MachineState.write, MachineState.advance, MachineState.emitMemory, hs])
    (by simp [s61, s60, s59, s58, MachineState.write, MachineState.advance, MachineState.emitMemory, hpc]; rfl)
    (by simp [s61, s60, s59, s58, MachineState.write, MachineState.advance, MachineState.emitMemory, PTX.put, h112])
  let s62 := s61.advance.write 122 (.bits 64 (parameterPointer demoParams 1))
  have ht62 := step_add_u64 buggyProgram demoParams defaultProfile t (counterOracle t) s62 123 122 120
    (parameterPointer demoParams 1) (BitVec.ofNat 64 (4 * t.val))
    (by simp [s62, s61, s60, s59, s58, MachineState.write, MachineState.advance, MachineState.emitMemory, hs])
    (by simp [s62, s61, s60, s59, s58, MachineState.write, MachineState.advance, MachineState.emitMemory, hpc]; rfl)
    (by simp [s62, MachineState.write, PTX.put])
    (by simp [s62, s61, s60, s59, MachineState.write, MachineState.advance, MachineState.emitMemory, PTX.put])
  rw [tid_ptr_add 1 demoParams .in1 rfl (demo_noWrap .in1) t] at ht62
  let s63 := s62.advance.write 123 (.bits 64 (BitVec.ofNat 64 (demoParams.base .in1 + 4 * t.val)))
  have hp63 := mp_reg64 s63 t 123 (BitVec.ofNat 64 (demoParams.base .in1 + 4 * t.val)) (by simp [s63, MachineState.write, PTX.put])
  have ha63 := global_f32_access demoParams t .in1 demo_noWrap (demo_aligned .in1) demo_disjoint t 1
  have ho63 : counterOracle t s63.query = .scalar (.real .f32 1) := by
    have hq63 : s63.query = 9 := by simp [s63, s62, s61, s60, s59, s58, MachineState.write, MachineState.advance, MachineState.emitMemory, hq]
    rw [hq63]; rfl
  have ht63 := step_ld_f32 buggyProgram demoParams defaultProfile t .global (.inr rfl) (by decide)
    (counterOracle t) s63 36 ⟨.register 123, 0⟩ (BitVec.ofNat 64 (demoParams.base .in1 + 4 * t.val)) 1 (buggyGlobalAccess .in1 t 1)
    (by simp [s63, s62, s61, s60, s59, s58, MachineState.write, MachineState.advance, MachineState.emitMemory, hs])
    (by simp [s63, s62, s61, s60, s59, s58, MachineState.write, MachineState.advance, MachineState.emitMemory, hpc]; rfl)
    hp63 ho63 ha63
  let s64 := ({(s63.emitMemory geometry (coord t)
    ⟨.gpuThread (thread t), .load, ⟨.weak, none, .generic⟩, some (buggyGlobalAccess .in1 t 1), none⟩).advance
    with query := s63.query + 1}).write 36 (.real .f32 1)
  refine ⟨s64, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change tick (tick (tick (tick (tick (tick (tick s57)))))) = s64
    dsimp only [tick]
    rw [ht57, ht58, ht59, ht60, ht61, ht62, ht63]
  · simp [s64, s63, s62, s61, s60, s59, s58, MachineState.write, MachineState.advance, MachineState.emitMemory, hs]
  · simp [s64, s63, s62, s61, s60, s59, s58, MachineState.write, MachineState.advance, MachineState.emitMemory, hpc]
  · simp [s64, s63, s62, s61, s60, s59, s58, MachineState.write, MachineState.advance, MachineState.emitMemory]; try omega
  · simp [s64, s63, s62, s61, s60, s59, s58, MachineState.write, MachineState.advance, MachineState.emitMemory, hq]
  · simp [s64, s63, s62, s61, s60, s59, s58, MachineState.write, MachineState.advance, MachineState.emitMemory, memStoreEvent, memLoadEvent, thread, List.append_assoc, r0Val]
  · simp [s64, s63, s62, s61, s60, s59, s58, MachineState.write, MachineState.advance, MachineState.emitMemory, PTX.put]
  · simp [s64, MachineState.write, PTX.put]
  · intro r hr
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [s64, s63, s62, s61, s60, s59, s58,
        MachineState.write, MachineState.advance, MachineState.emitMemory, PTX.put]

-- Phase 5: PC 64..84
private theorem buggy_phase5 (t : Tid) (s64 : MachineState)
    (hs : s64.status = .running) (hpc : s64.pc = 64) (hq : s64.query = 10)
    (h36 : s64.registers 36 = some (.real .f32 1))
    (h56 : s64.registers 56 = some (.bits 32 31))
    (h57 : s64.registers 57 = some (.bits 32 16))
    (h58 : s64.registers 58 = some (.bits 32 (BitVec.ofInt 32 (-1))))
    (h61 : s64.registers 61 = some (.bits 32 8))
    (h64 : s64.registers 64 = some (.bits 32 4))
    (h67 : s64.registers 67 = some (.bits 32 2))
    (h70 : s64.registers 70 = some (.bits 32 1)) :
    ∃ s84 : MachineState,
      (MachineState.tick buggyProgram geometry (coord t) defaultProfile (memory demoParams) (counterOracle t))^[20] s64 = s84 ∧
      s84.status = .running ∧
      s84.pc = 84 ∧ s84.instruction = s64.instruction + 20 ∧ s84.query = 15 ∧
      s84.events = s64.events ++
        [ shflBflyEvent t (s64.instruction + 1) 16 1 1
        , shflBflyEvent t (s64.instruction + 5) 8 2 2
        , shflBflyEvent t (s64.instruction + 9) 4 4 4
        , shflBflyEvent t (s64.instruction + 13) 2 8 8
        , shflBflyEvent t (s64.instruction + 17) 1 16 16 ] ∧
      s84.registers 19 = some (.real .f32 32) ∧
      (∀ r, r ∈ [114, 120, 54, 6, 8, 78, 79] → s84.registers r = s64.registers r) := by
  let tick := MachineState.tick buggyProgram geometry (coord t) defaultProfile (memory demoParams) (counterOracle t)
  obtain ⟨s68, h68, hs68, pc68, i68, q68, e68, r38, f68⟩ :=
    bfly_r1_prep_triple buggyProgram t (counterOracle t) s64 85 36 87 10 57 56 58 37 38
      1 1 16 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      hs (by rw [hpc]; rfl) (by rw [hpc]; rfl) (by rw [hpc]; rfl) (by rw [hpc]; rfl)
      h36 h57 h56 h58 (by rw [hq]; rfl)
  norm_num at r38
  have hpc68 : s68.pc = 68 := by omega
  have hq68 : s68.query = 11 := by omega
  obtain ⟨s72, h72, hs72, pc72, i72, q72, e72, r40, f72⟩ :=
    bfly_r1_prep_triple buggyProgram t (counterOracle t) s68 88 38 90 11 61 56 58 39 40
      2 2 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      hs68 (by rw [hpc68]; rfl) (by rw [hpc68]; rfl) (by rw [hpc68]; rfl) (by rw [hpc68]; rfl)
      r38 (by rw [f68 61 (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h61)
      (by rw [f68 56 (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h56)
      (by rw [f68 58 (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h58)
      (by rw [hq68]; rfl)
  norm_num at r40
  have hpc72 : s72.pc = 72 := by omega
  have hq72 : s72.query = 12 := by omega
  obtain ⟨s76, h76, hs76, pc76, i76, q76, e76, r42, f76⟩ :=
    bfly_r1_prep_triple buggyProgram t (counterOracle t) s72 91 40 92 12 64 56 58 41 42
      4 4 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      hs72 (by rw [hpc72]; rfl) (by rw [hpc72]; rfl) (by rw [hpc72]; rfl) (by rw [hpc72]; rfl)
      r40 (by rw [f72 64 (by decide) (by decide) (by decide) (by decide) (by decide),
        f68 64 (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h64)
      (by rw [f72 56 (by decide) (by decide) (by decide) (by decide) (by decide),
        f68 56 (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h56)
      (by rw [f72 58 (by decide) (by decide) (by decide) (by decide) (by decide),
        f68 58 (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h58)
      (by rw [hq72]; rfl)
  norm_num at r42
  have hpc76 : s76.pc = 76 := by omega
  have hq76 : s76.query = 13 := by omega
  obtain ⟨s80, h80, hs80, pc80, i80, q80, e80, r44, f80⟩ :=
    bfly_r1_prep_triple buggyProgram t (counterOracle t) s76 93 42 95 13 67 56 58 43 44
      8 8 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      hs76 (by rw [hpc76]; rfl) (by rw [hpc76]; rfl) (by rw [hpc76]; rfl) (by rw [hpc76]; rfl)
      r42 (by rw [f76 67 (by decide) (by decide) (by decide) (by decide) (by decide),
        f72 67 (by decide) (by decide) (by decide) (by decide) (by decide),
        f68 67 (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h67)
      (by rw [f76 56 (by decide) (by decide) (by decide) (by decide) (by decide),
        f72 56 (by decide) (by decide) (by decide) (by decide) (by decide),
        f68 56 (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h56)
      (by rw [f76 58 (by decide) (by decide) (by decide) (by decide) (by decide),
        f72 58 (by decide) (by decide) (by decide) (by decide) (by decide),
        f68 58 (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h58)
      (by rw [hq76]; rfl)
  norm_num at r44
  have hpc80 : s80.pc = 80 := by omega
  have hq80 : s80.query = 14 := by omega
  obtain ⟨s84, h84, hs84, pc84, i84, q84, e84, r19, f84⟩ :=
    bfly_r1_prep_triple buggyProgram t (counterOracle t) s80 96 44 97 14 70 56 58 45 19
      16 16 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      hs80 (by rw [hpc80]; rfl) (by rw [hpc80]; rfl) (by rw [hpc80]; rfl) (by rw [hpc80]; rfl)
      r44 (by rw [f80 70 (by decide) (by decide) (by decide) (by decide) (by decide),
        f76 70 (by decide) (by decide) (by decide) (by decide) (by decide),
        f72 70 (by decide) (by decide) (by decide) (by decide) (by decide),
        f68 70 (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h70)
      (by rw [f80 56 (by decide) (by decide) (by decide) (by decide) (by decide),
        f76 56 (by decide) (by decide) (by decide) (by decide) (by decide),
        f72 56 (by decide) (by decide) (by decide) (by decide) (by decide),
        f68 56 (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h56)
      (by rw [f80 58 (by decide) (by decide) (by decide) (by decide) (by decide),
        f76 58 (by decide) (by decide) (by decide) (by decide) (by decide),
        f72 58 (by decide) (by decide) (by decide) (by decide) (by decide),
        f68 58 (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h58)
      (by rw [hq80]; rfl)
  norm_num at r19
  refine ⟨s84, ?_, hs84, ?_, ?_, ?_, ?_, r19, ?_⟩
  · change tick^[4] (tick^[4] (tick^[4] (tick^[4] (tick^[4] s64)))) = s84
    dsimp only [tick]
    rw [h68, h72, h76, h80, h84]
  · rw [pc84, hpc80]
  · rw [i84, i80, i76, i72, i68]
  · rw [q84, hq80]
  · simp [e84, e80, e76, e72, e68, i80, i76, i72, i68, List.append_assoc]
  · intro r hr
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hr
    have hn : ∀ x ∈ ([96, 97, 14, 45, 19, 93, 95, 13, 43, 44, 91, 92, 12, 41, 42,
        88, 90, 11, 39, 40, 85, 87, 10, 37, 38] : List Register), r ≠ x := by
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    rw [f84 r (hn 96 (by decide)) (hn 97 (by decide)) (hn 14 (by decide)) (hn 45 (by decide)) (hn 19 (by decide)),
        f80 r (hn 93 (by decide)) (hn 95 (by decide)) (hn 13 (by decide)) (hn 43 (by decide)) (hn 44 (by decide)),
        f76 r (hn 91 (by decide)) (hn 92 (by decide)) (hn 12 (by decide)) (hn 41 (by decide)) (hn 42 (by decide)),
        f72 r (hn 88 (by decide)) (hn 90 (by decide)) (hn 11 (by decide)) (hn 39 (by decide)) (hn 40 (by decide)),
        f68 r (hn 85 (by decide)) (hn 87 (by decide)) (hn 10 (by decide)) (hn 37 (by decide)) (hn 38 (by decide))]

-- Phase 6a: PC 84..92
private theorem buggy_phase6a (t : Tid) (s84 : MachineState)
    (hs : s84.status = .running) (hpc : s84.pc = 84)
    (hi : s84.instruction = (if isWarpLeader t then 85 else 80)) (hq : s84.query = 15)
    (h6 : s84.registers 6 = some (.predicate (!isWarpLeader t)))
    (h54 : s84.registers 54 = some (.bits 32 (BitVec.ofNat 32 t.val)))
    (h19 : s84.registers 19 = some (.real .f32 32))
    (h78 : s84.registers 78 = some (.bits 32 64)) :
    ∃ s92 : MachineState,
      (MachineState.tick buggyProgram geometry (coord t) defaultProfile (memory demoParams) (counterOracle t))^[if isWarpLeader t then 8 else 3] s84 = s92 ∧
      s92.status = .running ∧
      s92.pc = 92 ∧
      s92.instruction = (if isWarpLeader t then 93 else 83) ∧
      s92.query = 15 ∧
      s92.events = s84.events ++
        (if isWarpLeader t then
          [memStoreEvent t 90 (buggySharedAccess (if t.val < 32 then 0 else 4) (by split_ifs <;> omega) 32)]
         else []) ++
        [barArriveEvent t (if isWarpLeader t then 92 else 82), barReturnEvent t (if isWarpLeader t then 92 else 82)] ∧
      (∀ r, r ∈ [114, 120, 8, 79] → s92.registers r = s84.registers r) := by
  let tick := MachineState.tick buggyProgram geometry (coord t) defaultProfile (memory demoParams) (counterOracle t)
  have ht84 := step_bra_pred buggyProgram demoParams defaultProfile t (counterOracle t) s84 6 90 (!isWarpLeader t)
    hs (by rw [hpc]; rfl) h6
  by_cases hl : isWarpLeader t = true
  · simp only [hl, Bool.not_true, Bool.false_eq_true, ite_false, ite_true] at ht84 hi ⊢
    let s85 := s84.advance
    have ht85 := step_shr_u32_imm buggyProgram demoParams defaultProfile t (counterOracle t) s85 99 54 (BitVec.ofNat 32 t.val) 3
      (by simp [s85, MachineState.advance, hs])
      (by simp [s85, MachineState.advance, hpc]; rfl)
      (by simp [s85, MachineState.advance, h54])
    let s86 := s85.advance.write 99 (.bits 32 (integerShift false false (BitVec.ofNat 32 t.val) 3))
    have ht86 := step_and_b32_imm buggyProgram demoParams defaultProfile t (counterOracle t) s86 100 99
      (integerShift false false (BitVec.ofNat 32 t.val) 3) 536870908
      (by simp [s86, s85, MachineState.write, MachineState.advance, hs])
      (by simp [s86, s85, MachineState.write, MachineState.advance, hpc]; rfl)
      (by simp [s86, MachineState.write, PTX.put])
    let s87 := s86.advance.write 100 (.bits 32 ((integerShift false false (BitVec.ofNat 32 t.val) 3) &&& 536870908))
    have ht87 := step_mov_u32_imm buggyProgram demoParams defaultProfile t (counterOracle t) s87 101 0
      (by simp [s87, s86, s85, MachineState.write, MachineState.advance, hs])
      (by simp [s87, s86, s85, MachineState.write, MachineState.advance, hpc]; rfl)
    let s88 := s87.advance.write 101 (.bits 32 0)
    have ht88 := step_add_u32 buggyProgram demoParams defaultProfile t (counterOracle t) s88 102 101 100
      0 ((integerShift false false (BitVec.ofNat 32 t.val) 3) &&& 536870908)
      (by simp [s88, s87, s86, s85, MachineState.write, MachineState.advance, hs])
      (by simp [s88, s87, s86, s85, MachineState.write, MachineState.advance, hpc]; rfl)
      (by simp [s88, MachineState.write, PTX.put])
      (by simp [s88, s87, MachineState.write, MachineState.advance, PTX.put])
    let s89 := s88.advance.write 102 (.bits 32 (0 + ((integerShift false false (BitVec.ofNat 32 t.val) 3) &&& 536870908)))
    have hp89 : s89.memoryPointer geometry (coord t) ⟨.register 102, 0⟩ =
        .ok (BitVec.ofNat 64 (if t.val < 32 then 0 else 4)) := by
      rw [mp_reg32_zero s89 t 102 (0 + ((integerShift false false (BitVec.ofNat 32 t.val) 3) &&& 536870908))
        (by simp [s89, MachineState.write, PTX.put])]
      exact congrArg Except.ok (leader_shared_offset t hl)
    have ha89 := shared_store_f32_access demoParams t (if t.val < 32 then 0 else 4)
      (by split_ifs <;> omega) (by split_ifs <;> decide) 32
    let acc89 := buggySharedAccess (if t.val < 32 then 0 else 4) (by split_ifs <;> omega) 32
    have ht89 := step_st_f32 (O := counterOracle t) buggyProgram demoParams defaultProfile t .sharedCTA (.inl rfl)
      s89 (.register 19) ⟨.register 102, 0⟩ _ 32 acc89
      (by simp [s89, s88, s87, s86, s85, MachineState.write, MachineState.advance, hs])
      (by simp [s89, s88, s87, s86, s85, MachineState.write, MachineState.advance, hpc]; rfl)
      hp89
      (by simp [MachineState.operand, s89, s88, s87, s86, s85, MachineState.write, MachineState.advance, PTX.put, h19])
      ha89 rfl (check_entry_param_shared demoParams t acc89.footprint rfl)
    let s90 := (s89.emitMemory geometry (coord t)
      ⟨.gpuThread (thread t), .store, ⟨.weak, none, .generic⟩, none, some acc89⟩).advance
    have ht90 := step_mov_u32_imm buggyProgram demoParams defaultProfile t (counterOracle t) s90 103 1
      (by simp [s90, s89, s88, s87, s86, s85, MachineState.write, MachineState.advance, MachineState.emitMemory, hs])
      (by simp [s90, s89, s88, s87, s86, s85, MachineState.write, MachineState.advance, MachineState.emitMemory, hpc]; rfl)
    let s91 := s90.advance.write 103 (.bits 32 1)
    have ht91 := step_bar_sync buggyProgram demoParams defaultProfile t (counterOracle t) s91 103 78
      (by simp [s91, s90, s89, s88, s87, s86, s85, MachineState.write, MachineState.advance, MachineState.emitMemory, hs])
      (by simp [s91, s90, s89, s88, s87, s86, s85, MachineState.write, MachineState.advance, MachineState.emitMemory, hpc]; rfl)
      (by simp [s91, MachineState.write, PTX.put])
      (by simp [s91, s90, s89, s88, s87, s86, s85, MachineState.write, MachineState.advance, MachineState.emitMemory, PTX.put, h78])
    let s92 := (s91.emitKinds geometry (coord t) [.barrierArrive ⟨1, some 64, true⟩, .barrierReturn ⟨1, some 64, true⟩]).advance
    refine ⟨s92, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · change tick (tick (tick (tick (tick (tick (tick (tick s84))))))) = s92
      dsimp only [tick]
      rw [ht84, ht85, ht86, ht87, ht88, ht89, ht90, ht91]
    · simp [s92, s91, s90, s89, s88, s87, s86, s85, MachineState.write, MachineState.advance, MachineState.emitMemory, MachineState.emitKinds, hs]
    · simp [s92, s91, s90, s89, s88, s87, s86, s85, MachineState.write, MachineState.advance, MachineState.emitMemory, MachineState.emitKinds, hpc]
    · simp [s92, s91, s90, s89, s88, s87, s86, s85, MachineState.write, MachineState.advance, MachineState.emitMemory, MachineState.emitKinds, hi]
    · simp [s92, s91, s90, s89, s88, s87, s86, s85, MachineState.write, MachineState.advance, MachineState.emitMemory, MachineState.emitKinds, hq]
    · simp [s92, s91, s90, s89, s88, s87, s86, s85, MachineState.write, MachineState.advance, MachineState.emitMemory, MachineState.emitKinds, hi, acc89, memStoreEvent, barArriveEvent, barReturnEvent, thread, List.zipIdx]
    · intro r hr
      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl <;>
        simp [s92, s91, s90, s89, s88, s87, s86, s85,
          MachineState.write, MachineState.advance, MachineState.emitMemory, MachineState.emitKinds, PTX.put]
  · have hnl : isWarpLeader t = false := Bool.eq_false_iff.mpr hl
    simp only [hnl, Bool.not_false, Bool.true_eq_false, ite_true, ite_false] at ht84 hi ⊢
    let s90 := { s84 with pc := 90, instruction := s84.instruction + 1 }
    have ht90 := step_mov_u32_imm buggyProgram demoParams defaultProfile t (counterOracle t) s90 103 1
      (by simp [s90, hs]) (by simp [s90]; rfl)
    let s91 := s90.advance.write 103 (.bits 32 1)
    have ht91 := step_bar_sync buggyProgram demoParams defaultProfile t (counterOracle t) s91 103 78
      (by simp [s91, s90, MachineState.write, MachineState.advance, hs])
      (by simp [s91, s90, MachineState.write, MachineState.advance]; rfl)
      (by simp [s91, MachineState.write, PTX.put])
      (by simp [s91, s90, MachineState.write, MachineState.advance, PTX.put, h78])
    let s92 := (s91.emitKinds geometry (coord t) [.barrierArrive ⟨1, some 64, true⟩, .barrierReturn ⟨1, some 64, true⟩]).advance
    refine ⟨s92, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · change tick (tick (tick s84)) = s92
      dsimp only [tick]
      rw [ht84, ht90, ht91]
    · simp [s92, s91, s90, MachineState.write, MachineState.advance, MachineState.emitKinds, hs]
    · simp [s92, s91, s90, MachineState.write, MachineState.advance, MachineState.emitKinds]
    · simp [s92, s91, s90, MachineState.write, MachineState.advance, MachineState.emitKinds, hi]
    · simp [s92, s91, s90, MachineState.write, MachineState.advance, MachineState.emitKinds, hq]
    · simp [s92, s91, s90, MachineState.write, MachineState.advance, MachineState.emitKinds, hi, barArriveEvent, barReturnEvent, thread, List.zipIdx]
    · intro r hr
      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl <;>
        simp [s92, s91, s90, MachineState.write, MachineState.advance, MachineState.emitKinds, PTX.put]

-- Phase 6b: PC 92..100
private theorem buggy_phase6b (t : Tid) (s92 : MachineState)
    (hs : s92.status = .running) (hpc : s92.pc = 92) (hq : s92.query = 15)
    (h8 : s92.registers 8 = some (.predicate (isWarpLeader t)))
    (h79 : s92.registers 79 = some (.bits 32 0)) :
    let idxIn1 : ℝ := if isWarpLeader t then 64 else 32
    ∃ s100 : MachineState,
      (MachineState.tick buggyProgram geometry (coord t) defaultProfile (memory demoParams) (counterOracle t))^[8] s92 = s100 ∧
      s100.status = .running ∧
      s100.pc = 100 ∧ s100.instruction = s92.instruction + 8 ∧ s100.query = 18 ∧
      s100.events = s92.events ++
        [ memLoadEvent t s92.instruction (buggySharedAccess 4 (by decide) 32)
        , memLoadEvent t (s92.instruction + 1) (buggySharedAccess 0 (by decide) 32)
        , shflIdxEvent t (s92.instruction + 7) idxIn1 64 ] ∧
      s100.registers 109 = some (.real .f32 64) ∧
      (∀ r, r ∈ [114, 120] → s100.registers r = s92.registers r) := by
  let tick := MachineState.tick buggyProgram geometry (coord t) defaultProfile (memory demoParams) (counterOracle t)
  have ha92 := shared_store_f32_access demoParams t 4 (by decide) (by decide) 32
  have ht92 := step_ld_f32 buggyProgram demoParams defaultProfile t .sharedCTA (.inl rfl) (by decide)
    (counterOracle t) s92 46 ⟨.immediate (.bits 32 0), 4⟩ 4 32 (buggySharedAccess 4 (by decide) 32)
    hs (by rw [hpc]; rfl) (mp_imm32_off s92 t 4) (by rw [hq]; rfl) ha92
  let s93 := ({(s92.emitMemory geometry (coord t)
    ⟨.gpuThread (thread t), .load, ⟨.weak, none, .generic⟩, some (buggySharedAccess 4 (by decide) 32), none⟩).advance
    with query := s92.query + 1}).write 46 (.real .f32 32)
  have ha93 := shared_store_f32_access demoParams t 0 (by decide) (by decide) 32
  have ht93 := step_ld_f32 buggyProgram demoParams defaultProfile t .sharedCTA (.inl rfl) (by decide)
    (counterOracle t) s93 47 ⟨.immediate (.bits 32 0), 0⟩ 0 32 (buggySharedAccess 0 (by decide) 32)
    (by simp [s93, MachineState.write, MachineState.advance, MachineState.emitMemory, hs])
    (by simp [s93, MachineState.write, MachineState.advance, MachineState.emitMemory, hpc]; rfl)
    (mp_imm32_off s93 t 0)
    (by have hq93 : s93.query = 16 := by simp [s93, MachineState.write, MachineState.advance, MachineState.emitMemory, hq]
        rw [hq93]; rfl)
    ha93
  let s94 := ({(s93.emitMemory geometry (coord t)
    ⟨.gpuThread (thread t), .load, ⟨.weak, none, .generic⟩, some (buggySharedAccess 0 (by decide) 32), none⟩).advance
    with query := s93.query + 1}).write 47 (.real .f32 32)
  have ht94 := step_add_f32 buggyProgram demoParams defaultProfile t (counterOracle t) s94 48 47 46 32 32
    (by simp [s94, s93, MachineState.write, MachineState.advance, MachineState.emitMemory, hs])
    (by simp [s94, s93, MachineState.write, MachineState.advance, MachineState.emitMemory, hpc]; rfl)
    (by simp [s94, MachineState.write, PTX.put])
    (by simp [s94, s93, MachineState.write, MachineState.advance, MachineState.emitMemory, PTX.put])
  have hsum32 : (32 + 32 : ℝ) = 64 := by norm_num
  rw [hsum32] at ht94
  let s95 := s94.advance.write 48 (.real .f32 64)
  have ht95 := step_selp_f32 buggyProgram demoParams defaultProfile t (counterOracle t) s95 49 48 47 8 64 32 (isWarpLeader t)
    (by simp [s95, s94, s93, MachineState.write, MachineState.advance, MachineState.emitMemory, hs])
    (by simp [s95, s94, s93, MachineState.write, MachineState.advance, MachineState.emitMemory, hpc]; rfl)
    (by simp [s95, MachineState.write, PTX.put])
    (by simp [s95, s94, MachineState.write, MachineState.advance, PTX.put])
    (by simp [s95, s94, s93, MachineState.write, MachineState.advance, MachineState.emitMemory, PTX.put, h8])
  let idxIn1 : ℝ := if isWarpLeader t then 64 else 32
  have ht95' := show MachineState.tick buggyProgram geometry (coord t) defaultProfile (memory demoParams) (counterOracle t) s95 =
      s95.advance.write 49 (.real .f32 idxIn1) by simpa [idxIn1] using ht95
  let s96 := s95.advance.write 49 (.real .f32 idxIn1)
  have ht96 := step_mov_b32_real buggyProgram demoParams defaultProfile t (counterOracle t) s96 106 49 idxIn1
    (by simp [s96, s95, s94, s93, MachineState.write, MachineState.advance, MachineState.emitMemory, hs])
    (by simp [s96, s95, s94, s93, MachineState.write, MachineState.advance, MachineState.emitMemory, hpc]; rfl)
    (by simp [s96, MachineState.write, PTX.put])
  let s97 := s96.advance.write 106 (.real .f32 idxIn1)
  have ht97 := step_mov_u32_imm buggyProgram demoParams defaultProfile t (counterOracle t) s97 107 31
    (by simp [s97, s96, s95, s94, s93, MachineState.write, MachineState.advance, MachineState.emitMemory, hs])
    (by simp [s97, s96, s95, s94, s93, MachineState.write, MachineState.advance, MachineState.emitMemory, hpc]; rfl)
  let s98 := s97.advance.write 107 (.bits 32 31)
  have ht98 := step_mov_u32_imm buggyProgram demoParams defaultProfile t (counterOracle t) s98 108 (BitVec.ofInt 32 (-1))
    (by simp [s98, s97, s96, s95, s94, s93, MachineState.write, MachineState.advance, MachineState.emitMemory, hs])
    (by simp [s98, s97, s96, s95, s94, s93, MachineState.write, MachineState.advance, MachineState.emitMemory, hpc]; rfl)
  let s99 := s98.advance.write 108 (.bits 32 (BitVec.ofInt 32 (-1)))
  have ht99 := step_shfl_real buggyProgram demoParams defaultProfile t (counterOracle t) s99 .index 109 16 106 79 107 108
    idxIn1 64 0 31 (BitVec.ofInt 32 (-1))
    (by simp [s99, s98, s97, s96, s95, s94, s93, MachineState.write, MachineState.advance, MachineState.emitMemory, hs])
    (by simp [s99, s98, s97, s96, s95, s94, s93, MachineState.write, MachineState.advance, MachineState.emitMemory, hpc]; rfl)
    (by simp [s99, s98, s97, MachineState.write, MachineState.advance, PTX.put])
    (by simp [s99, s98, s97, s96, s95, s94, s93, MachineState.write, MachineState.advance, MachineState.emitMemory, PTX.put, h79])
    (by simp [s99, s98, MachineState.write, MachineState.advance, PTX.put])
    (by simp [s99, MachineState.write, PTX.put])
    (by have hq99 : s99.query = 17 := by
          simp [s99, s98, s97, s96, s95, s94, s93, MachineState.write, MachineState.advance, MachineState.emitMemory, hq]
        rw [hq99]; rfl)
  dsimp only at ht99
  let ev99 : Event SymbolicByte := ⟨.program ⟨thread t, s99.instruction, 0, 0⟩,
    .shuffle ⟨.index, ⟨0, 31, BitVec.ofInt 32 (-1)⟩, .real .f32 idxIn1, .real .f32 64⟩⟩
  let s100 := (({ s99.advance with query := s99.query + 1, events := s99.events ++ [ev99] }.write 109 (.real .f32 64)).write 16 (.predicate (shufflePartner .index (thread t).lane ⟨0, 31, BitVec.ofInt 32 (-1)⟩).2))
  refine ⟨s100, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change tick (tick (tick (tick (tick (tick (tick (tick s92))))))) = s100
    dsimp only [tick]
    rw [ht92, ht93, ht94, ht95', ht96, ht97, ht98, ht99]
  · simp [s100, s99, s98, s97, s96, s95, s94, s93, MachineState.write, MachineState.advance, MachineState.emitMemory, hs]
  · simp [s100, s99, s98, s97, s96, s95, s94, s93, MachineState.write, MachineState.advance, MachineState.emitMemory, hpc]
  · simp [s100, s99, s98, s97, s96, s95, s94, s93, MachineState.write, MachineState.advance, MachineState.emitMemory]
  · simp [s100, s99, s98, s97, s96, s95, s94, s93, MachineState.write, MachineState.advance, MachineState.emitMemory, hq]
  · simp [s100, s99, s98, s97, s96, s95, s94, s93, MachineState.write, MachineState.advance, MachineState.emitMemory, ev99, memLoadEvent, shflIdxEvent, thread, List.append_assoc, idxIn1]
  · simp [s100, MachineState.write, PTX.put]
  · intro r hr
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl <;>
      simp [s100, s99, s98, s97, s96, s95, s94, s93, MachineState.write, MachineState.advance, MachineState.emitMemory, PTX.put]

-- Phase 6c: PC 100..106
private theorem buggy_phase6c (t : Tid) (s100 : MachineState)
    (hs : s100.status = .running) (hpc : s100.pc = 100)
    (h109 : s100.registers 109 = some (.real .f32 64))
    (h114 : s100.registers 114 = some (.bits 64 (parameterPointer demoParams 3)))
    (h120 : s100.registers 120 = some (.bits 64 (BitVec.ofNat 64 (4 * t.val)))) :
    ∃ sExit : MachineState,
      (MachineState.tick buggyProgram geometry (coord t) defaultProfile (memory demoParams) (counterOracle t))^[6] s100 = sExit ∧
      sExit.status = .exited ∧
      sExit.events = s100.events ++
        [ memStoreEvent t (s100.instruction + 4) (buggyGlobalAccess .out1 t 64)
        , exitEvent t (s100.instruction + 5) ] := by
  let tick := MachineState.tick buggyProgram geometry (coord t) defaultProfile (memory demoParams) (counterOracle t)
  have ht100 := step_mov_b32_real buggyProgram demoParams defaultProfile t (counterOracle t) s100 50 109 64
    hs (by rw [hpc]; rfl) h109
  let s101 := s100.advance.write 50 (.real .f32 64)
  have ht101 := step_add_f32_zero buggyProgram demoParams defaultProfile t (counterOracle t) s101 51 50 64
    (by simp [s101, MachineState.write, MachineState.advance, hs])
    (by simp [s101, MachineState.write, MachineState.advance, hpc]; rfl)
    (by simp [s101, MachineState.write, PTX.put])
  let s102 := s101.advance.write 51 (.real .f32 64)
  have ht102 := step_cvta_global buggyProgram demoParams defaultProfile t (counterOracle t) s102 124 114
    (parameterPointer demoParams 3)
    (by simp [s102, s101, MachineState.write, MachineState.advance, hs])
    (by simp [s102, s101, MachineState.write, MachineState.advance, hpc]; rfl)
    (by simp [s102, s101, MachineState.write, MachineState.advance, PTX.put, h114])
  let s103 := s102.advance.write 124 (.bits 64 (parameterPointer demoParams 3))
  have ht103 := step_add_u64 buggyProgram demoParams defaultProfile t (counterOracle t) s103 126 124 120
    (parameterPointer demoParams 3) (BitVec.ofNat 64 (4 * t.val))
    (by simp [s103, s102, s101, MachineState.write, MachineState.advance, hs])
    (by simp [s103, s102, s101, MachineState.write, MachineState.advance, hpc]; rfl)
    (by simp [s103, MachineState.write, PTX.put])
    (by simp [s103, s102, s101, MachineState.write, MachineState.advance, PTX.put, h120])
  rw [tid_ptr_add 3 demoParams .out1 rfl (demo_noWrap .out1) t] at ht103
  let s104 := s103.advance.write 126 (.bits 64 (BitVec.ofNat 64 (demoParams.base .out1 + 4 * t.val)))
  have hp104 := mp_reg64 s104 t 126 (BitVec.ofNat 64 (demoParams.base .out1 + 4 * t.val)) (by simp [s104, MachineState.write, PTX.put])
  have ha104 := global_f32_access demoParams t .out1 demo_noWrap (demo_aligned .out1) demo_disjoint t 64
  have ht104 := step_st_f32 (O := counterOracle t) buggyProgram demoParams defaultProfile t .global (.inr rfl)
    s104 (.register 51) ⟨.register 126, 0⟩ (BitVec.ofNat 64 (demoParams.base .out1 + 4 * t.val)) 64 (buggyGlobalAccess .out1 t 64)
    (by simp [s104, s103, s102, s101, MachineState.write, MachineState.advance, hs])
    (by simp [s104, s103, s102, s101, MachineState.write, MachineState.advance, hpc]; rfl)
    hp104
    (by simp [MachineState.operand, s104, s103, s102, s101, MachineState.write, MachineState.advance, PTX.put])
    ha104 rfl (check_entry_param_global demoParams t (buggyGlobalAccess .out1 t 64).footprint rfl)
  let s105 := (s104.emitMemory geometry (coord t)
    ⟨.gpuThread (thread t), .store, ⟨.weak, none, .generic⟩, none, some (buggyGlobalAccess .out1 t 64)⟩).advance
  have ht105 := step_exit buggyProgram demoParams defaultProfile t (counterOracle t) s105
    (by simp [s105, s104, s103, s102, s101, MachineState.write, MachineState.advance, MachineState.emitMemory, hs])
    (by simp [s105, s104, s103, s102, s101, MachineState.write, MachineState.advance, MachineState.emitMemory, hpc]; rfl)
  let sExit : MachineState :=
    { s105.advance with
      status := .exited
      events := s105.events ++ [exitEvent t s105.instruction] }
  refine ⟨sExit, ?_, ?_, ?_⟩
  · change tick (tick (tick (tick (tick (tick s100))))) = sExit
    dsimp only [tick]
    rw [ht100, ht101, ht102, ht103, ht104, ht105]
    simp [sExit, exitEvent, thread]
  · simp [sExit]
  · simp [sExit, s105, s104, s103, s102, s101, MachineState.write, MachineState.advance, MachineState.emitMemory, memStoreEvent, exitEvent, thread, List.append_assoc]

-- Full per-thread execution theorem
theorem buggy_thread_run (t : Tid) :
    (runB demoParams defaultProfile t (counterOracle t) (buggySteps t)).status = .exited ∧
    (runB demoParams defaultProfile t (counterOracle t) (buggySteps t)).events = buggyThreadEvents t := by
  obtain ⟨s4, r4, hs4, pc4, i4, q4, e4, r115_4, r112_4, r113_4, r114_4⟩ := buggy_phase1a t
  obtain ⟨s9, r9, hs9, pc9, i9, q9, e9, r118_9, r111_9, r54_9, f9⟩ :=
    buggy_phase1b t s4 hs4 pc4 r115_4
  have r9' : runB demoParams defaultProfile t (counterOracle t) 9 = s9 := by
    change runB demoParams defaultProfile t (counterOracle t) (4 + 5) = s9
    rw [runB_split, r4, r9]
  have q9' : s9.query = 0 := by rw [q9, q4]
  obtain ⟨s14, r14, hs14, pc14, i14, q14, e14, r20_14, r55_14, r56_14, r57_14, r58_14, f14⟩ :=
    buggy_phase1c t s9 hs9 pc9 q9' r118_9
  have r14' : runB demoParams defaultProfile t (counterOracle t) 14 = s14 := by
    change runB demoParams defaultProfile t (counterOracle t) (9 + 5) = s14
    rw [runB_split, r9', r14]
  have i14' : s14.instruction = 15 := by rw [i14, i9, i4]
  obtain ⟨s37, r37, hs37, pc37, i37, q37, e37, r18_37, r56_37, r57_37, r58_37, r61_37, r64_37, r67_37, r70_37, f37⟩ :=
    buggy_phase2 t s14 hs14 pc14 i14' q14 r20_14 r55_14 r56_14 r57_14 r58_14
  have r37' : runB demoParams defaultProfile t (counterOracle t) 37 = s37 := by
    change runB demoParams defaultProfile t (counterOracle t) (14 + 23) = s37
    rw [runB_split, r14', r37]
  have r54_37 : s37.registers 54 = some (.bits 32 (BitVec.ofNat 32 t.val)) := by
    rw [f37 54 (by simp), f14 54 (by decide) (by decide) (by decide) (by decide) (by decide)]; exact r54_9
  obtain ⟨s49, r49, hs49, pc49, i49, q49, e49, r6_49, r8_49, r79_49, r78_49, f49⟩ :=
    buggy_phase3 t s37 hs37 pc37 i37 q37 r54_37 r18_37 r70_37
  have r49' : runB demoParams defaultProfile t (counterOracle t) (37 + if isWarpLeader t then 12 else 7) = s49 := by
    rw [runB_split, r37', r49]
  have r56_49 : s49.registers 56 = some (.bits 32 31) := by rw [f49 56 (by simp)]; exact r56_37
  have r58_49 : s49.registers 58 = some (.bits 32 (BitVec.ofInt 32 (-1))) := by rw [f49 58 (by simp)]; exact r58_37
  obtain ⟨s57, r57, hs57, pc57, i57, q57, e57, r35_57, f57⟩ :=
    buggy_phase4a t s49 hs49 pc49 q49 r8_49 r79_49 r56_49 r58_49
  have r57' : runB demoParams defaultProfile t (counterOracle t) ((37 + if isWarpLeader t then 12 else 7) + 8) = s57 := by
    rw [runB_split, r49', r57]
  have r113_57 : s57.registers 113 = some (.bits 64 (parameterPointer demoParams 2)) := by
    rw [f57 113 (by simp), f49 113 (by simp), f37 113 (by simp), f14 113 (by decide) (by decide) (by decide) (by decide) (by decide), f9 113 (by decide) (by decide) (by decide) (by decide) (by decide)]; exact r113_4
  have r112_57 : s57.registers 112 = some (.bits 64 (parameterPointer demoParams 1)) := by
    rw [f57 112 (by simp), f49 112 (by simp), f37 112 (by simp), f14 112 (by decide) (by decide) (by decide) (by decide) (by decide), f9 112 (by decide) (by decide) (by decide) (by decide) (by decide)]; exact r112_4
  have r111_57 : s57.registers 111 = some (.bits 64 (BitVec.ofNat 64 t.val)) := by
    rw [f57 111 (by simp), f49 111 (by simp), f37 111 (by simp), f14 111 (by decide) (by decide) (by decide) (by decide) (by decide)]; exact r111_9
  obtain ⟨s64, r64, hs64, pc64, i64, q64, e64, r120_64, r36_64, f64⟩ :=
    buggy_phase4b t s57 hs57 pc57 q57 r113_57 r112_57 r111_57 r35_57
  have r64' : runB demoParams defaultProfile t (counterOracle t) (((37 + if isWarpLeader t then 12 else 7) + 8) + 7) = s64 := by
    rw [runB_split, r57', r64]
  have r56_64 : s64.registers 56 = some (.bits 32 31) := by rw [f64 56 (by simp), f57 56 (by simp)]; exact r56_49
  have r57_64 : s64.registers 57 = some (.bits 32 16) := by rw [f64 57 (by simp), f57 57 (by simp), f49 57 (by simp)]; exact r57_37
  have r58_64 : s64.registers 58 = some (.bits 32 (BitVec.ofInt 32 (-1))) := by rw [f64 58 (by simp), f57 58 (by simp)]; exact r58_49
  have r61_64 : s64.registers 61 = some (.bits 32 8) := by rw [f64 61 (by simp), f57 61 (by simp), f49 61 (by simp)]; exact r61_37
  have r64_64 : s64.registers 64 = some (.bits 32 4) := by rw [f64 64 (by simp), f57 64 (by simp), f49 64 (by simp)]; exact r64_37
  have r67_64 : s64.registers 67 = some (.bits 32 2) := by rw [f64 67 (by simp), f57 67 (by simp), f49 67 (by simp)]; exact r67_37
  have r70_64 : s64.registers 70 = some (.bits 32 1) := by rw [f64 70 (by simp), f57 70 (by simp), f49 70 (by simp)]; exact r70_37
  obtain ⟨s84, r84, hs84, pc84, i84, q84, e84, r19_84, f84⟩ :=
    buggy_phase5 t s64 hs64 pc64 q64 r36_64 r56_64 r57_64 r58_64 r61_64 r64_64 r67_64 r70_64
  have r84' : runB demoParams defaultProfile t (counterOracle t) ((((37 + if isWarpLeader t then 12 else 7) + 8) + 7) + 20) = s84 := by
    rw [runB_split, r64', r84]
  have i84' : s84.instruction = (if isWarpLeader t then 85 else 80) := by
    rw [i84, i64, i57, i49]; split_ifs <;> omega
  have r6_84 : s84.registers 6 = some (.predicate (!isWarpLeader t)) := by
    rw [f84 6 (by simp), f64 6 (by simp), f57 6 (by simp)]; exact r6_49
  have r54_84 : s84.registers 54 = some (.bits 32 (BitVec.ofNat 32 t.val)) := by
    rw [f84 54 (by simp), f64 54 (by simp), f57 54 (by simp), f49 54 (by simp)]; exact r54_37
  have r78_84 : s84.registers 78 = some (.bits 32 64) := by
    rw [f84 78 (by simp), f64 78 (by simp), f57 78 (by simp)]; exact r78_49
  obtain ⟨s92, r92, hs92, pc92, i92, q92, e92, f92⟩ :=
    buggy_phase6a t s84 hs84 pc84 i84' q84 r6_84 r54_84 r19_84 r78_84
  have r92' : runB demoParams defaultProfile t (counterOracle t) (((((37 + if isWarpLeader t then 12 else 7) + 8) + 7) + 20) + if isWarpLeader t then 8 else 3) = s92 := by
    rw [runB_split, r84', r92]
  have r8_92 : s92.registers 8 = some (.predicate (isWarpLeader t)) := by
    rw [f92 8 (by simp), f84 8 (by simp), f64 8 (by simp), f57 8 (by simp)]; exact r8_49
  have r79_92 : s92.registers 79 = some (.bits 32 0) := by
    rw [f92 79 (by simp), f84 79 (by simp), f64 79 (by simp), f57 79 (by simp)]; exact r79_49
  obtain ⟨s100, r100, hs100, pc100, i100, q100, e100, r109_100, f100⟩ :=
    buggy_phase6b t s92 hs92 pc92 q92 r8_92 r79_92
  have r100' : runB demoParams defaultProfile t (counterOracle t) ((((((37 + if isWarpLeader t then 12 else 7) + 8) + 7) + 20) + if isWarpLeader t then 8 else 3) + 8) = s100 := by
    rw [runB_split, r92', r100]
  have r114_100 : s100.registers 114 = some (.bits 64 (parameterPointer demoParams 3)) := by
    rw [f100 114 (by simp), f92 114 (by simp), f84 114 (by simp), f64 114 (by simp), f57 114 (by simp),
        f49 114 (by simp), f37 114 (by simp), f14 114 (by decide) (by decide) (by decide) (by decide) (by decide),
        f9 114 (by decide) (by decide) (by decide) (by decide) (by decide)]; exact r114_4
  have r120_100 : s100.registers 120 = some (.bits 64 (BitVec.ofNat 64 (4 * t.val))) := by
    rw [f100 120 (by simp), f92 120 (by simp), f84 120 (by simp)]; exact r120_64
  obtain ⟨sExit, rExit, hsExit, eExit⟩ :=
    buggy_phase6c t s100 hs100 pc100 r109_100 r114_100 r120_100
  have hsteps : buggySteps t = ((((((37 + if isWarpLeader t then 12 else 7) + 8) + 7) + 20) + if isWarpLeader t then 8 else 3) + 8) + 6 := by
    dsimp only [buggySteps]; split_ifs <;> omega
  have hfinal : runB demoParams defaultProfile t (counterOracle t) (buggySteps t) = sExit := by
    rw [hsteps, runB_split, r100', rExit]
  rw [hfinal]
  refine ⟨hsExit, ?_⟩
  rw [eExit, e100, e92, e84, e64, e57, e49, e37, e14, e9, e4, i100, i92, i64, i57, i49, i9, i4]
  by_cases hl : isWarpLeader t = true
  · simp [hl, buggyThreadEvents, buggyPreBar0Events, buggyPostBar0ToBar1Events, buggyPostBar1Events,
      buggyRound0BflyEvents]
  · have hnl : isWarpLeader t = false := Bool.eq_false_iff.mpr hl
    simp [hnl, buggyThreadEvents, buggyPreBar0Events, buggyPostBar0ToBar1Events, buggyPostBar1Events,
      buggyRound0BflyEvents]

theorem buggy_complete : buggyCandidate.Complete := by
  intro th
  dsimp only [ExecutionCandidate.Complete, ExecutionCandidate.finalState, buggyCandidate]
  rw [← coord_localX th]
  exact (buggy_thread_run th.localThread.x).1

theorem buggy_threadEvents_eq (t : Tid) :
    buggyCandidate.threadEvents (coord t) = buggyThreadEvents t := by
  change (runB demoParams defaultProfile t (counterOracle t) (buggySteps t)).events = buggyThreadEvents t
  exact (buggy_thread_run t).2

#print axioms buggy_thread_run
#print axioms buggy_complete
#print axioms buggy_threadEvents_eq

end Cutlass.Bug0007CtaReduce
