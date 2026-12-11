import Common.Proof.Execution.Trace.RunRules
import cutlass.Bug0007CtaReduce.StepRules

namespace Cutlass.Bug0007CtaReduce
open PTX.Model
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768

def isWarpLeaderF (t : Tid) : Bool := decide (t.val % 32 = 0)

theorem runF_split (p : Params) (profile : MachineProfile)
    (t : Tid) (O : Oracle) (n k : Nat) :
    runF p profile t O (n + k) =
      (MachineState.tick fixedProgram geometry (coord t) profile (memory p) O)^[k]
        (runF p profile t O n) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [← Nat.add_assoc, Function.iterate_succ_apply']
    exact congrArg (MachineState.tick fixedProgram geometry (coord t) profile (memory p) O) ih

theorem f_coord_localX (th : ThreadCoord geometry) : coord th.localThread.x = th := by
  rcases th with ⟨⟨bx, by_, bz⟩, ⟨lx, ly, lz⟩⟩
  have hbx : bx = ⟨0, by decide⟩ := Fin.ext (by have := bx.isLt; simp [geometry] at this; omega)
  have hby : by_ = ⟨0, by decide⟩ := Fin.ext (by have := by_.isLt; simp [geometry] at this; omega)
  have hbz : bz = ⟨0, by decide⟩ := Fin.ext (by have := bz.isLt; simp [geometry] at this; omega)
  have hly : ly = ⟨0, by decide⟩ := Fin.ext (by have := ly.isLt; simp [geometry] at this; omega)
  have hlz : lz = ⟨0, by decide⟩ := Fin.ext (by have := lz.isLt; simp [geometry] at this; omega)
  subst hbx; subst hby; subst hbz; subst hly; subst hlz
  rfl

theorem f_tid_setWidth64 (t : Tid) : (BitVec.ofNat 32 t.val).setWidth 64 = BitVec.ofNat 64 t.val := by
  have ht := t.isLt
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_ofNat]; omega

theorem f_tid_mul4 (t : Tid) :
    integerWideProduct false (BitVec.ofNat 32 t.val) (BitVec.ofNat 32 4) =
      BitVec.ofNat 64 (4 * t.val) := by
  have ht := t.isLt
  apply BitVec.eq_of_toNat_eq
  simp [integerWideProduct, BitVec.toNat_ofNat]; omega

theorem f_tid_shl2 (t : Tid) :
    integerShift true false (BitVec.ofNat 64 t.val) 2 = BitVec.ofNat 64 (4 * t.val) := by
  have ht := t.isLt
  apply BitVec.eq_of_toNat_eq
  simp [integerShift, BitVec.toNat_ofNat, Nat.shiftLeft_eq]; omega

theorem f_tid_ptr_add (slot : Nat) (p : Params) (b : Buffer) (hb : b.alloc = slot)
    (noWrap : p.base b + 256 ≤ 2^64) (t : Tid) :
    parameterPointer p slot + BitVec.ofNat 64 (4 * t.val) =
      BitVec.ofNat 64 (p.base b + 4 * t.val) := by
  have ht := t.isLt
  apply BitVec.eq_of_toNat_eq
  have hslot : parameterPointer p slot = BitVec.ofNat 64 (p.base b) := by
    subst hb; cases b <;> rfl
  rw [hslot]
  simp [BitVec.add_def, BitVec.toNat_ofNat]

theorem f_tid_and31 (t : Tid) :
    BitVec.ofNat 32 t.val &&& (31 : BitVec 32) = BitVec.ofNat 32 (t.val % 32) := by
  have ht := t.isLt
  apply BitVec.eq_of_toNat_eq
  have hmod : (31 : BitVec 32).toNat = 2^5 - 1 := by decide
  simp only [BitVec.toNat_and, BitVec.toNat_ofNat, hmod, Nat.and_two_pow_sub_one_eq_mod]
  omega

theorem f_tid_isNotLeader (t : Tid) :
    integerCompare .ne true (BitVec.ofNat 32 (t.val % 32)) 0 = !isWarpLeaderF t := by
  fin_cases t <;> decide

theorem f_tid_isLeader (t : Tid) :
    integerCompare .eq true (BitVec.ofNat 32 (t.val % 32)) 0 = isWarpLeaderF t := by
  fin_cases t <;> decide

theorem f_leader_shared_offset (t : Tid) (hl : isWarpLeaderF t = true) :
    ((BitVec.ofNat 32 0) +
      ((integerShift false false (BitVec.ofNat 32 t.val) 3) &&&
        BitVec.ofNat 32 536870908)).setWidth 64 =
      BitVec.ofNat 64 (if t.val < 32 then 0 else 4) := by
  have ht := t.isLt
  have hm : t.val % 32 = 0 := by simpa [isWarpLeaderF] using hl
  have hcases : t.val = 0 ∨ t.val = 32 := by omega
  rcases hcases with h0 | h32
  · rw [h0]; decide
  · rw [h32]; decide

theorem f_mp_reg64 (s : MachineState) (t : Tid) (r : Register) (ptr : BitVec 64)
    (hr : s.registers r = some (.bits 64 ptr)) :
    s.memoryPointer geometry (coord t) ⟨.register r, 0⟩ = .ok ptr := by
  simp [MachineState.memoryPointer, MachineState.operand, hr, MachineState.pointerBits,
    bind, Except.bind, pure, Except.pure]

theorem f_mp_reg32_zero (s : MachineState) (t : Tid) (r : Register) (off : BitVec 32)
    (hr : s.registers r = some (.bits 32 off)) :
    s.memoryPointer geometry (coord t) ⟨.register r, 0⟩ = .ok (off.setWidth 64) := by
  simp [MachineState.memoryPointer, MachineState.operand, hr, MachineState.pointerBits,
    bind, Except.bind, pure, Except.pure]

theorem f_mp_imm32_off (s : MachineState) (t : Tid) (off : BitVec 32) :
    s.memoryPointer geometry (coord t) ⟨.immediate (.bits 32 0), off⟩ =
      .ok (BitVec.ofInt 64 off.toInt) := by
  simp [MachineState.memoryPointer, MachineState.operand, MachineState.pointerBits,
    bind, Except.bind, pure, Except.pure]

theorem f_check_entry_param_shared (p : Params) (t : Tid) (fp : Footprint)
    (hsp : fp.space = .shared cta0) :
    MachineState.checkEntryParameterWrite (memory p) (thread t) fp = .ok () := by
  simp [MachineState.checkEntryParameterWrite, hsp, pure, Except.pure]

private theorem f_forM_ok_none (xs : List Nat) :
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

theorem f_check_entry_param_global (p : Params) (t : Tid) (fp : Footprint)
    (hsp : fp.space = .global 0) :
    MachineState.checkEntryParameterWrite (memory p) (thread t) fp = .ok () := by
  simp only [MachineState.checkEntryParameterWrite, hsp, AddressModel.parameterAliasOfGlobal,
    AddressModel.parameterAliasWindows, memory]
  exact f_forM_ok_none (List.range fp.size)

noncomputable def fixedParamAccess (p : Params) (slot : Fin 4) : MemoryAccess SymbolicByte :=
  parameterAccess slot (parameterPointer p slot.val)

noncomputable def fixedGlobalAccess (p : Params) (b : Buffer) (t : Tid)
    (noWrap : p.base b + 256 ≤ 2^64) (x : ℝ) : MemoryAccess SymbolicByte :=
  ⟨⟨.global 0, BitVec.ofNat 64 (p.base b + 4 * t.val), 4, by decide,
    by have ht := t.isLt
       simp only [BitVec.toNat_ofNat]; rw [Nat.mod_eq_of_lt (by omega)]; omega⟩,
    realBytes .f32 x⟩

noncomputable def fixedSharedAccess (off : Nat) (hoff : off < 8) (x : ℝ) : MemoryAccess SymbolicByte :=
  ⟨⟨.shared cta0, BitVec.ofNat 64 off, 4, by decide,
    by simp only [BitVec.toNat_ofNat]; omega⟩,
    realBytes .f32 x⟩

def fMemLoadEvent (t : Tid) (inst : Nat) (acc : MemoryAccess SymbolicByte) : Event SymbolicByte :=
  ⟨.program ⟨thread t, inst, 0, 0⟩, .memory ⟨.gpuThread (thread t), .load, ⟨.weak, none, .generic⟩, some acc, none⟩⟩

def fMemStoreEvent (t : Tid) (inst : Nat) (acc : MemoryAccess SymbolicByte) : Event SymbolicByte :=
  ⟨.program ⟨thread t, inst, 0, 0⟩, .memory ⟨.gpuThread (thread t), .store, ⟨.weak, none, .generic⟩, none, some acc⟩⟩

def fShflBflyEvent (t : Tid) (inst : Nat) (offVal : BitVec 32) (x : ℝ) (outVal : Scalar) : Event SymbolicByte :=
  ⟨.program ⟨thread t, inst, 0, 0⟩,
    .shuffle ⟨.butterfly, ⟨offVal, 31, BitVec.ofInt 32 (-1)⟩, .real .f32 x, outVal⟩⟩

def fShflIdxEvent (t : Tid) (inst : Nat) (x : ℝ) (outVal : Scalar) : Event SymbolicByte :=
  ⟨.program ⟨thread t, inst, 0, 0⟩,
    .shuffle ⟨.index, ⟨0, 31, BitVec.ofInt 32 (-1)⟩, .real .f32 x, outVal⟩⟩

def fBarArriveEvent (t : Tid) (inst : Nat) : Event SymbolicByte :=
  ⟨.program ⟨thread t, inst, 0, 0⟩, .barrierArrive ⟨1, some 64, true⟩⟩

def fBarReturnEvent (t : Tid) (inst : Nat) : Event SymbolicByte :=
  ⟨.program ⟨thread t, inst, 1, 1⟩, .barrierReturn ⟨1, some 64, true⟩⟩

def fStartEvent (t : Tid) : Event SymbolicByte :=
  ⟨.program ⟨thread t, 0, 0, 0⟩, .threadStart⟩

def fExitEvent (t : Tid) (inst : Nat) : Event SymbolicByte :=
  ⟨.program ⟨thread t, inst, 0, 0⟩, .threadExit⟩

-- ============================================================================
-- 1. Backward Oracle Extraction Helpers
-- ============================================================================

private theorem runF_ld_f32_backward (p : Params) (profile : MachineProfile) (t : Tid)
    (O : Oracle) (steps idx : Nat) (space : AddressSpace)
    (hspace : space = .sharedCTA ∨ space = .global) (hne : space ≠ .param)
    (dst : Register) (addr : MemoryOperand) (raw : BitVec 64)
    (mkAcc : ℝ → MemoryAccess SymbolicByte) (s : MachineState)
    (hcomp : (runF p profile t O steps).status = .exited)
    (hrun : runF p profile t O idx = s)
    (hs : s.status = .running)
    (hf : fixedProgram[s.pc]? = some ⟨none, .load ⟨.float .f32, space, ⟨.weak, none, .generic⟩, dst, addr⟩⟩)
    (hp : s.memoryPointer geometry (coord t) addr = .ok raw)
    (ha_det : ∀ x : ℝ, MachineState.makeMemoryAccess (memory p) (thread t) space raw
      ⟨4, by decide, realBytes .f32 x⟩ 4 = .ok (mkAcc x)) :
    ∃ x : ℝ, O s.query = .scalar (.real .f32 x) ∧
      runF p profile t O (idx + 1) =
        ({(s.emitMemory geometry (coord t)
          ⟨.gpuThread (thread t), .load, ⟨.weak, none, .generic⟩, some (mkAcc x), none⟩).advance
          with query := s.query + 1}).write dst (.real .f32 x) := by
  have hact : (runF p profile t O idx).status = .running := by rw [hrun]; exact hs
  have hlt : idx < steps := MachineState.running_index_before_exit fixedProgram geometry (coord t)
    profile (memory p) O steps idx hcomp hact
  obtain ⟨next, heval, hnext⟩ := MachineState.run_unconditional_load_success_of_exit
    fixedProgram geometry (coord t) profile (memory p) O steps idx
    ⟨.float .f32, space, ⟨.weak, none, .generic⟩, dst, addr⟩ hcomp hlt hact
    (by change fixedProgram[(runF p profile t O idx).pc]? = _; rw [hrun]; exact hf)
  change (runF p profile t O idx).evalLoad geometry (coord t) (memory p) O
    ⟨.float .f32, space, ⟨.weak, none, .generic⟩, dst, addr⟩ = .ok next at heval
  rw [hrun] at heval
  obtain ⟨raw', x, acc', hr', ho', ha', hn'⟩ := mem_load_f32_backward p t space hspace hne O s next dst addr heval
  have hreq : raw' = raw := Except.ok.inj (hr'.symm.trans hp)
  subst hreq
  have haeq : acc' = mkAcc x := Except.ok.inj (ha'.symm.trans (ha_det x))
  subst haeq
  exact ⟨x, ho', hnext.trans hn'⟩

private theorem evalShuffle_ok_extract (s s1 : MachineState) (t : Tid) (O : Oracle)
    (mode : ShuffleMode) (rShfl pDst rIn rOff rClamp rMask : Register)
    (x : ℝ) (offVal clVal memVal : BitVec 32)
    (hin : s.registers rIn = some (.real .f32 x))
    (hoff : s.registers rOff = some (.bits 32 offVal))
    (hcl : s.registers rClamp = some (.bits 32 clVal))
    (hmem : s.registers rMask = some (.bits 32 memVal))
    (he : s.evalShuffle geometry (coord t) O
      ⟨mode, rShfl, some pDst, .register rIn, .register rOff, .register rClamp, .register rMask⟩ = .ok s1) :
    ∃ outVal : Scalar, O s.query = .scalar outVal ∧ shuffleWord outVal ∧
      s1 = (({ (s.advance) with query := s.query + 1, events := s.events ++ [(⟨.program ⟨thread t, s.instruction, 0, 0⟩, .shuffle ⟨mode, ⟨offVal, clVal, memVal⟩, .real .f32 x, outVal⟩⟩ : Event SymbolicByte)] } : MachineState).write rShfl outVal).write pDst (.predicate (shufflePartner mode (thread t).lane ⟨offVal, clVal, memVal⟩).2) := by
  simp only [MachineState.evalShuffle, MachineState.operand, hin, hoff, hcl, hmem,
    machine_bits_self, bind, Except.bind] at he
  have hsw : decide (shuffleWord (Scalar.real FloatFormat.f32 x)) = true := by simp [shuffleWord]
  simp only [hsw, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at he
  cases hq : O s.query with
  | scalar outVal =>
    simp only [MachineState.readOracle, hq] at he
    by_cases hw : shuffleWord outVal
    · have hdw : decide (shuffleWord outVal) = true := decide_eq_true hw
      simp only [hdw, Bool.not_true, Bool.false_eq_true, ↓reduceIte, pure, Except.pure] at he
      exact ⟨outVal, rfl, hw, by simpa [thread] using he.symm⟩
    · have hdw : decide (shuffleWord outVal) = false := decide_eq_false hw
      simp [hdw] at he
  | _ => simp [MachineState.readOracle, hq] at he

private theorem evalMove_raw32_backward (s s1 : MachineState) (t : Tid) (profile : MachineProfile) (O : Oracle)
    (rDst rSrc : Register) (v : Scalar)
    (hr : s.registers rSrc = some v)
    (he : s.evalScalar geometry (coord t) profile O (.move (.raw .w32) rDst (.register rSrc)) = .ok s1) :
    s1 = s.advance.write rDst v := by
  simp only [MachineState.evalScalar, MachineState.readMoveOperand, MachineState.operand, hr,
    MachineState.requireMoveType, MachineState.moveTypeAccepts, ScalarType.accepts,
    ScalarType.acceptsRegister, IntegerWidth.bytes, IntegerWidth.bits, FloatFormat.bytes,
    FloatFormat.isHalf, MachineState.writeInputValue, MachineState.integer16Type,
    MachineState.writeMemoryValue, MachineState.canonicalInteger16Word,
    bind, Except.bind, pure, Except.pure] at he
  cases v with
  | predicate _ => simp at he
  | bits w bv =>
    by_cases hw : w = 32
    · subst hw; simp at he; exact he.symm
    · simp [hw] at he
  | real fmt x =>
    cases fmt <;> simp at he <;> exact he.symm
  | packedReal fmt lanes vals =>
    cases fmt <;> simp at he
    · by_cases hl : lanes * 2 = 4 <;> simp [hl] at he; exact he.symm
    · by_cases hl : lanes * 2 = 4 <;> simp [hl] at he; exact he.symm

private theorem evalAddF32_reg_backward (s s1 : MachineState) (t : Tid) (profile : MachineProfile) (O : Oracle)
    (rAcc rCur rOther : Register) (x : ℝ) (v : Scalar)
    (hc : s.registers rCur = some (.real .f32 x))
    (ho : s.registers rOther = some v)
    (he : s.evalScalar geometry (coord t) profile O
      (.realBinary .add .f32 ⟨none, .precise, false, false⟩ rAcc (.register rCur) (.register rOther)) = .ok s1) :
    ∃ y : ℝ, MachineState.real .f32 v = .ok y ∧
      s1 = s.advance.write rAcc (.real .f32 (x + y)) := by
  simp only [MachineState.evalScalar, MachineState.operand, hc, ho, bind, Except.bind,
    pure, Except.pure] at he
  have hx : MachineState.real .f32 (.real .f32 x) = .ok x := by simp [MachineState.real]
  rw [hx] at he
  cases hrv : MachineState.real .f32 v with
  | error e => simp [hrv] at he
  | ok y =>
    simp only [hrv, Except.ok.injEq] at he
    refine ⟨y, rfl, ?_⟩
    simpa [MachineState.saturateReal, realBinary] using he.symm

private theorem evalAddF32_zero_backward (s s1 : MachineState) (t : Tid) (profile : MachineProfile) (O : Oracle)
    (rAcc rOther : Register) (v : Scalar)
    (ho : s.registers rOther = some v)
    (he : s.evalScalar geometry (coord t) profile O
      (.realBinary .add .f32 ⟨none, .precise, false, false⟩ rAcc (.register rOther) (.immediate (.real .f32 0))) = .ok s1) :
    ∃ y : ℝ, MachineState.real .f32 v = .ok y ∧
      s1 = s.advance.write rAcc (.real .f32 y) := by
  simp only [MachineState.evalScalar, MachineState.operand, ho, bind, Except.bind,
    pure, Except.pure] at he
  have h0 : MachineState.real .f32 (.real .f32 0) = .ok 0 := by simp [MachineState.real]
  cases hrv : MachineState.real .f32 v with
  | error e => simp [hrv] at he
  | ok y =>
    simp only [hrv, h0, Except.ok.injEq] at he
    refine ⟨y, rfl, ?_⟩
    simpa [MachineState.saturateReal, realBinary, add_zero] using he.symm

private theorem runF_bfly_triple_backward (p : Params) (profile : MachineProfile) (t : Tid)
    (O : Oracle) (steps idx : Nat) (s : MachineState)
    (rShfl pDst rIn rOff rClamp rMask rOther rAcc rCur : Register)
    (x : ℝ) (offVal : BitVec 32)
    (hne_cur : rCur ≠ rShfl) (hne_cur_p : rCur ≠ pDst) (hne_cur_o : rCur ≠ rOther)
    (hne_shfl_p : rShfl ≠ pDst)
    (hs : s.status = .running) (hrun : runF p profile t O idx = s)
    (hcomp : (runF p profile t O steps).status = .exited)
    (hf0 : fixedProgram[s.pc]? = some ⟨none, .shuffle ⟨.butterfly, rShfl, some pDst, .register rIn, .register rOff, .register rClamp, .register rMask⟩⟩)
    (hf1 : fixedProgram[s.pc + 1]? = some ⟨none, .scalar (.move (.raw .w32) rOther (.register rShfl))⟩)
    (hf2 : fixedProgram[s.pc + 2]? = some ⟨none, .scalar (.realBinary .add .f32 ⟨none, .precise, false, false⟩ rAcc (.register rCur) (.register rOther))⟩)
    (hin : s.registers rIn = some (.real .f32 x))
    (hcur : s.registers rCur = some (.real .f32 x))
    (hoff : s.registers rOff = some (.bits 32 offVal))
    (hcl : s.registers rClamp = some (.bits 32 31))
    (hmem : s.registers rMask = some (.bits 32 (BitVec.ofInt 32 (-1)))) :
    ∃ (outVal : Scalar) (y : ℝ),
      O s.query = .scalar outVal ∧ MachineState.real .f32 outVal = .ok y ∧
      runF p profile t O (idx + 3) =
        ((({ (s.advance) with query := s.query + 1, events := s.events ++ [fShflBflyEvent t s.instruction offVal x outVal] }.write rShfl outVal).write pDst (.predicate (shufflePartner .butterfly (thread t).lane ⟨offVal, 31, BitVec.ofInt 32 (-1)⟩).2)).advance.write rOther outVal).advance.write rAcc (.real .f32 (x + y)) := by
  have hrun' : MachineState.run fixedProgram geometry (coord t) profile (memory p) O idx = s := hrun
  have hact0 : (runF p profile t O idx).status = .running := by rw [hrun]; exact hs
  have hlt0 : idx < steps := MachineState.running_index_before_exit fixedProgram geometry (coord t)
    profile (memory p) O steps idx hcomp hact0
  obtain ⟨s1, he0, hr1⟩ := MachineState.run_unconditional_opcode_success_of_exit
    fixedProgram geometry (coord t) profile (memory p) O steps idx _ hcomp hlt0 hact0 (by rw [hrun']; exact hf0)
  rw [hrun'] at he0
  obtain ⟨outVal, hq, _, rfl⟩ := evalShuffle_ok_extract s s1 t O .butterfly rShfl pDst rIn rOff rClamp rMask
    x offVal 31 (BitVec.ofInt 32 (-1)) hin hoff hcl hmem he0
  have hact1 : (runF p profile t O (idx + 1)).status = .running := by
    dsimp only [runF]; rw [hr1]; simp [MachineState.write, MachineState.advance, hs]
  have hlt1 : idx + 1 < steps := MachineState.running_index_before_exit fixedProgram geometry (coord t)
    profile (memory p) O steps (idx + 1) hcomp hact1
  obtain ⟨s2, he1, hr2⟩ := MachineState.run_unconditional_opcode_success_of_exit
    fixedProgram geometry (coord t) profile (memory p) O steps (idx + 1)
    (.scalar (.move (.raw .w32) rOther (.register rShfl))) hcomp hlt1 hact1
    (by rw [hr1]; simp [MachineState.write, MachineState.advance, hf1])
  rw [hr1] at he1
  simp only [MachineState.evalOpcode] at he1
  have hs2 := evalMove_raw32_backward _ s2 t profile O rOther rShfl outVal
    (by simp [MachineState.write, PTX.put, hne_shfl_p]) he1
  subst hs2
  have hact2 : (runF p profile t O (idx + 2)).status = .running := by
    dsimp only [runF]; rw [hr2]; simp [MachineState.write, MachineState.advance, hs]
  have hlt2 : idx + 2 < steps := MachineState.running_index_before_exit fixedProgram geometry (coord t)
    profile (memory p) O steps (idx + 2) hcomp hact2
  obtain ⟨s3, he2, hr3⟩ := MachineState.run_unconditional_opcode_success_of_exit
    fixedProgram geometry (coord t) profile (memory p) O steps (idx + 2)
    (.scalar (.realBinary .add .f32 ⟨none, .precise, false, false⟩ rAcc (.register rCur) (.register rOther))) hcomp hlt2 hact2
    (by rw [hr2]; simp [MachineState.write, MachineState.advance, Nat.add_assoc, hf2])
  rw [hr2] at he2
  simp only [MachineState.evalOpcode] at he2
  obtain ⟨y, hry, hs3⟩ := evalAddF32_reg_backward _ s3 t profile O rAcc rCur rOther x outVal
    (by simp [MachineState.write, MachineState.advance, PTX.put, hne_cur, hne_cur_p, hne_cur_o, hcur])
    (by simp [MachineState.write, PTX.put]) he2
  subst hs3
  exact ⟨outVal, y, hq, hry, by simpa [runF, fShflBflyEvent] using hr3⟩

private theorem runF_shfl_idx_bar_add_backward (p : Params) (profile : MachineProfile) (t : Tid)
    (O : Oracle) (steps idx : Nat) (s : MachineState)
    (rShfl pDst rIn rOff rClamp rMask rOther rBar rCap rAcc : Register)
    (x : ℝ)
    (hne_other_bar : rOther ≠ rBar)
    (hs : s.status = .running) (hrun : runF p profile t O idx = s)
    (hcomp : (runF p profile t O steps).status = .exited)
    (hf0 : fixedProgram[s.pc]? = some ⟨none, .shuffle ⟨.index, rShfl, some pDst, .register rIn, .register rOff, .register rClamp, .register rMask⟩⟩)
    (hf1 : fixedProgram[s.pc + 1]? = some ⟨none, .scalar (.move (.raw .w32) rOther (.register rShfl))⟩)
    (hf2 : fixedProgram[s.pc + 2]? = some ⟨none, .barrier ⟨.sync, .register rBar, some (.register rCap), true⟩⟩)
    (hf3 : fixedProgram[s.pc + 3]? = some ⟨none, .scalar (.realBinary .add .f32 ⟨none, .precise, false, false⟩ rAcc (.register rOther) (.immediate (.real .f32 0)))⟩)
    (hne_shfl_p : rShfl ≠ pDst)
    (hin : s.registers rIn = some (.real .f32 x))
    (hoff : s.registers rOff = some (.bits 32 0))
    (hcl : s.registers rClamp = some (.bits 32 31))
    (hmem : s.registers rMask = some (.bits 32 (BitVec.ofInt 32 (-1))))
    (hbar : s.registers rBar = some (.bits 32 1))
    (hcap : s.registers rCap = some (.bits 32 64))
    (hne_bar_s : rBar ≠ rShfl) (hne_bar_p : rBar ≠ pDst) (hne_bar_o : rBar ≠ rOther)
    (hne_cap_s : rCap ≠ rShfl) (hne_cap_p : rCap ≠ pDst) (hne_cap_o : rCap ≠ rOther) :
    ∃ (outVal : Scalar) (y : ℝ),
      O s.query = .scalar outVal ∧ MachineState.real .f32 outVal = .ok y ∧
      runF p profile t O (idx + 4) =
        ((((({ (s.advance) with query := s.query + 1, events := s.events ++ [fShflIdxEvent t s.instruction x outVal] }.write rShfl outVal).write pDst (.predicate (shufflePartner .index (thread t).lane ⟨0, 31, BitVec.ofInt 32 (-1)⟩).2)).advance.write rOther outVal).emitKinds geometry (coord t) [.barrierArrive ⟨1, some 64, true⟩, .barrierReturn ⟨1, some 64, true⟩]).advance.advance.write rAcc (.real .f32 y)) := by
  have hrun' : MachineState.run fixedProgram geometry (coord t) profile (memory p) O idx = s := hrun
  have hact0 : (runF p profile t O idx).status = .running := by rw [hrun]; exact hs
  have hlt0 : idx < steps := MachineState.running_index_before_exit fixedProgram geometry (coord t)
    profile (memory p) O steps idx hcomp hact0
  obtain ⟨s1, he0, hr1⟩ := MachineState.run_unconditional_opcode_success_of_exit
    fixedProgram geometry (coord t) profile (memory p) O steps idx _ hcomp hlt0 hact0 (by rw [hrun']; exact hf0)
  rw [hrun'] at he0
  obtain ⟨outVal, hq, _, rfl⟩ := evalShuffle_ok_extract s s1 t O .index rShfl pDst rIn rOff rClamp rMask
    x 0 31 (BitVec.ofInt 32 (-1)) hin hoff hcl hmem he0
  have hact1 : (runF p profile t O (idx + 1)).status = .running := by
    dsimp only [runF]; rw [hr1]; simp [MachineState.write, MachineState.advance, hs]
  have hlt1 : idx + 1 < steps := MachineState.running_index_before_exit fixedProgram geometry (coord t)
    profile (memory p) O steps (idx + 1) hcomp hact1
  obtain ⟨s2, he1, hr2⟩ := MachineState.run_unconditional_opcode_success_of_exit
    fixedProgram geometry (coord t) profile (memory p) O steps (idx + 1)
    (.scalar (.move (.raw .w32) rOther (.register rShfl))) hcomp hlt1 hact1
    (by rw [hr1]; simp [MachineState.write, MachineState.advance, hf1])
  rw [hr1] at he1
  simp only [MachineState.evalOpcode] at he1
  have hs2 := evalMove_raw32_backward _ s2 t profile O rOther rShfl outVal
    (by simp [MachineState.write, PTX.put, hne_shfl_p]) he1
  subst hs2
  let sa := s.advance
  let s2_shfl : MachineState :=
    ⟨sa.pc, sa.registers, s.query + 1, sa.instruction,
      s.events ++ [fShflIdxEvent t s.instruction x outVal], sa.status, sa.integer16Backing⟩
  let s2' := ((s2_shfl.write rShfl outVal).write pDst
    (.predicate (shufflePartner .index (thread t).lane ⟨0, 31, BitVec.ofInt 32 (-1)⟩).2)).advance.write rOther outVal
  have ht2 := step_bar_sync fixedProgram p profile t O s2' rBar rCap
    (by simp [s2', s2_shfl, sa, MachineState.write, MachineState.advance, hs])
    (by simp [s2', s2_shfl, sa, MachineState.write, MachineState.advance, Nat.add_assoc, hf2])
    (by simp [s2', s2_shfl, sa, MachineState.write, MachineState.advance, PTX.put, hne_bar_s, hne_bar_p, hne_bar_o, hbar])
    (by simp [s2', s2_shfl, sa, MachineState.write, MachineState.advance, PTX.put, hne_cap_s, hne_cap_p, hne_cap_o, hcap])
  have hr3 : MachineState.run fixedProgram geometry (coord t) profile (memory p) O (idx + 3) =
      (s2'.emitKinds geometry (coord t) [.barrierArrive ⟨1, some 64, true⟩, .barrierReturn ⟨1, some 64, true⟩]).advance := by
    change MachineState.tick fixedProgram geometry (coord t) profile (memory p) O
      (MachineState.run fixedProgram geometry (coord t) profile (memory p) O (idx + 2)) = _
    rw [hr2]; exact ht2
  let s3 := (s2'.emitKinds geometry (coord t) [.barrierArrive ⟨1, some 64, true⟩, .barrierReturn ⟨1, some 64, true⟩]).advance
  have hact3 : (runF p profile t O (idx + 3)).status = .running := by
    dsimp only [runF]; rw [hr3]; simp [s3, s2', s2_shfl, sa, MachineState.emitKinds, MachineState.write, MachineState.advance, hs]
  have hlt3 : idx + 3 < steps := MachineState.running_index_before_exit fixedProgram geometry (coord t)
    profile (memory p) O steps (idx + 3) hcomp hact3
  obtain ⟨s4, he3, hr4⟩ := MachineState.run_unconditional_opcode_success_of_exit
    fixedProgram geometry (coord t) profile (memory p) O steps (idx + 3)
    (.scalar (.realBinary .add .f32 ⟨none, .precise, false, false⟩ rAcc (.register rOther) (.immediate (.real .f32 0)))) hcomp hlt3 hact3
    (by rw [hr3]; simp [s3, s2', s2_shfl, sa, MachineState.emitKinds, MachineState.write, MachineState.advance, Nat.add_assoc, hf3])
  rw [hr3] at he3
  simp only [MachineState.evalOpcode] at he3
  obtain ⟨y, hry, hs4⟩ := evalAddF32_zero_backward s3 s4 t profile O rAcc rOther outVal
    (by simp [s3, s2', s2_shfl, sa, MachineState.emitKinds, MachineState.write, MachineState.advance, PTX.put]) he3
  subst hs4
  exact ⟨outVal, y, hq, hry, by simpa [runF, s3, s2', s2_shfl, sa, fShflIdxEvent, MachineState.emitKinds, MachineState.advance] using hr4⟩

-- ============================================================================
-- 2. Phased Symbolic Execution of fixedProgram
-- ============================================================================

private theorem fixed_phase1a (p : Params) (profile : MachineProfile) (t : Tid) (O : Oracle) :
    ∃ s4 : MachineState,
      runF p profile t O 4 = s4 ∧
      s4.status = .running ∧
      s4.pc = 4 ∧ s4.instruction = 5 ∧ s4.query = 0 ∧
      s4.events =
        [ fStartEvent t
        , fMemLoadEvent t 1 (fixedParamAccess p 0)
        , fMemLoadEvent t 2 (fixedParamAccess p 1)
        , fMemLoadEvent t 3 (fixedParamAccess p 2)
        , fMemLoadEvent t 4 (fixedParamAccess p 3) ] ∧
      s4.registers 119 = some (.bits 64 (parameterPointer p 0)) ∧
      s4.registers 116 = some (.bits 64 (parameterPointer p 1)) ∧
      s4.registers 117 = some (.bits 64 (parameterPointer p 2)) ∧
      s4.registers 118 = some (.bits 64 (parameterPointer p 3)) := by
  let tick := MachineState.tick fixedProgram geometry (coord t) profile (memory p) O
  let s0 := MachineState.initial geometry (coord t)
  have ht0 : tick s0 = parameterResult s0 t 0 119 (parameterPointer p 0) :=
    step_ld_param fixedProgram p profile t O s0 0 119 rfl rfl
  let s1 := parameterResult s0 t 0 119 (parameterPointer p 0)
  have ht1 : tick s1 = parameterResult s1 t 1 116 (parameterPointer p 1) :=
    step_ld_param fixedProgram p profile t O s1 1 116 rfl rfl
  let s2 := parameterResult s1 t 1 116 (parameterPointer p 1)
  have ht2 : tick s2 = parameterResult s2 t 2 117 (parameterPointer p 2) :=
    step_ld_param fixedProgram p profile t O s2 2 117 rfl rfl
  let s3 := parameterResult s2 t 2 117 (parameterPointer p 2)
  have ht3 : tick s3 = parameterResult s3 t 3 118 (parameterPointer p 3) :=
    step_ld_param fixedProgram p profile t O s3 3 118 rfl rfl
  let s4 := parameterResult s3 t 3 118 (parameterPointer p 3)
  have hrun : runF p profile t O 4 = s4 := by
    change tick (tick (tick (tick s0))) = s4
    rw [ht0, ht1, ht2, ht3]
  refine ⟨s4, hrun, rfl, rfl, ?_, rfl, ?_, ?_, ?_, ?_, ?_⟩
  · simp [s4, s3, s2, s1, s0, parameterResult, MachineState.write, MachineState.advance,
      MachineState.emitMemory, MachineState.initial]
  · simp [s4, s3, s2, s1, s0, parameterResult, MachineState.write, MachineState.advance, MachineState.emitMemory,
      MachineState.initial, fStartEvent, fMemLoadEvent, fixedParamAccess, thread]
  all_goals simp [s4, s3, s2, s1, parameterResult, MachineState.write, MachineState.advance,
    MachineState.emitMemory, MachineState.initial, PTX.put]

private theorem fixed_phase1b (p : Params) (noWrap : p.base .in0 + 256 ≤ 2^64)
    (profile : MachineProfile) (t : Tid) (O : Oracle) (s4 : MachineState)
    (hs : s4.status = .running) (hpc : s4.pc = 4)
    (hr119 : s4.registers 119 = some (.bits 64 (parameterPointer p 0))) :
    ∃ s9 : MachineState,
      (MachineState.tick fixedProgram geometry (coord t) profile (memory p) O)^[5] s4 = s9 ∧
      s9.status = .running ∧
      s9.pc = 9 ∧ s9.instruction = s4.instruction + 5 ∧
      s9.query = s4.query ∧ s9.events = s4.events ∧
      s9.registers 122 = some (.bits 64 (BitVec.ofNat 64 (p.base .in0 + 4 * t.val))) ∧
      s9.registers 115 = some (.bits 64 (BitVec.ofNat 64 t.val)) ∧
      s9.registers 54 = some (.bits 32 (BitVec.ofNat 32 t.val)) ∧
      (∀ r, r ≠ 120 → r ≠ 54 → r ≠ 115 → r ≠ 121 → r ≠ 122 → s9.registers r = s4.registers r) := by
  let tick := MachineState.tick fixedProgram geometry (coord t) profile (memory p) O
  have ht4 := step_cvta_global fixedProgram p profile t O s4 120 119 (parameterPointer p 0) hs (by rw [hpc]; rfl) hr119
  let s5 := s4.advance.write 120 (.bits 64 (parameterPointer p 0))
  have ht5 := step_mov_u32_tidX fixedProgram p profile t O s5 54
    (by simp [s5, MachineState.write, MachineState.advance, hs])
    (by simp [s5, MachineState.write, MachineState.advance, hpc]; rfl)
  let s6 := s5.advance.write 54 (.bits 32 (BitVec.ofNat 32 t.val))
  have ht6 := step_cvt_u64_u32 fixedProgram p profile t O s6 115 54 (BitVec.ofNat 32 t.val)
    (by simp [s6, s5, MachineState.write, MachineState.advance, hs])
    (by simp [s6, s5, MachineState.write, MachineState.advance, hpc]; rfl)
    (by simp [s6, MachineState.write, PTX.put])
  let s7 := s6.advance.write 115 (.bits 64 ((BitVec.ofNat 32 t.val).setWidth 64))
  have ht7 := step_mul_wide_u32_imm fixedProgram p profile t O s7 121 54 (BitVec.ofNat 32 t.val) 4
    (by simp [s7, s6, s5, MachineState.write, MachineState.advance, hs])
    (by simp [s7, s6, s5, MachineState.write, MachineState.advance, hpc]; rfl)
    (by simp [s7, s6, s5, MachineState.write, MachineState.advance, PTX.put])
  let s8 := s7.advance.write 121 (.bits 64 (integerWideProduct false (BitVec.ofNat 32 t.val) 4))
  have ht8 := step_add_u64 fixedProgram p profile t O s8 122 120 121
    (parameterPointer p 0) (BitVec.ofNat 64 (4 * t.val))
    (by simp [s8, s7, s6, s5, MachineState.write, MachineState.advance, hs])
    (by simp [s8, s7, s6, s5, MachineState.write, MachineState.advance, hpc]; rfl)
    (by simp [s8, s7, s6, s5, MachineState.write, MachineState.advance, PTX.put])
    (by simp [s8, MachineState.write, PTX.put, f_tid_mul4])
  rw [f_tid_ptr_add 0 p .in0 rfl noWrap t] at ht8
  let s9 := s8.advance.write 122 (.bits 64 (BitVec.ofNat 64 (p.base .in0 + 4 * t.val)))
  refine ⟨s9, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change tick (tick (tick (tick (tick s4)))) = s9; dsimp only [tick]; rw [ht4, ht5, ht6, ht7, ht8]
  · simp [s9, s8, s7, s6, s5, MachineState.write, MachineState.advance, hs]
  · simp [s9, s8, s7, s6, s5, MachineState.write, MachineState.advance, hpc]
  · simp [s9, s8, s7, s6, s5, MachineState.write, MachineState.advance]
  · simp [s9, s8, s7, s6, s5, MachineState.write, MachineState.advance]
  · simp [s9, s8, s7, s6, s5, MachineState.write, MachineState.advance]
  · simp [s9, MachineState.write, PTX.put]
  · simp [s9, s8, s7, MachineState.write, MachineState.advance, PTX.put, f_tid_setWidth64]
  · simp [s9, s8, s7, s6, MachineState.write, MachineState.advance, PTX.put]
  · intro r h120 h54 h115 h121 h122
    simp [s9, s8, s7, s6, s5, MachineState.write, MachineState.advance, PTX.put, h120, h54, h115, h121, h122]

private theorem fixed_phase1c (p : Params) (noWrap : ∀ b, p.base b + 256 ≤ 2^64)
    (aligned : ∀ b, p.base b % 4 = 0)
    (disjoint : ∀ a b, a ≠ b → p.base a + 256 ≤ p.base b ∨ p.base b + 256 ≤ p.base a)
    (profile : MachineProfile) (t : Tid) (O : Oracle) (steps : Nat) (s9 : MachineState)
    (hcomp : (runF p profile t O steps).status = .exited)
    (hrun : runF p profile t O 9 = s9)
    (hs : s9.status = .running) (hpc : s9.pc = 9) (hi : s9.instruction = 10) (hq : s9.query = 0)
    (hr122 : s9.registers 122 = some (.bits 64 (BitVec.ofNat 64 (p.base .in0 + 4 * t.val)))) :
    ∃ (in0Val : ℝ) (s14 : MachineState),
      runF p profile t O 14 = s14 ∧
      s14.status = .running ∧
      s14.pc = 14 ∧ s14.instruction = 15 ∧ s14.query = 1 ∧
      s14.events = s9.events ++ [fMemLoadEvent t 10 (fixedGlobalAccess p .in0 t (noWrap .in0) in0Val)] ∧
      s14.registers 20 = some (.real .f32 in0Val) ∧
      s14.registers 55 = some (.real .f32 in0Val) ∧
      s14.registers 56 = some (.bits 32 31) ∧
      s14.registers 57 = some (.bits 32 16) ∧
      s14.registers 58 = some (.bits 32 (BitVec.ofInt 32 (-1))) ∧
      (∀ r, r ≠ 20 → r ≠ 55 → r ≠ 56 → r ≠ 57 → r ≠ 58 → s14.registers r = s9.registers r) := by
  let tick := MachineState.tick fixedProgram geometry (coord t) profile (memory p) O
  have hp9 := f_mp_reg64 s9 t 122 (BitVec.ofNat 64 (p.base .in0 + 4 * t.val)) hr122
  obtain ⟨in0Val, ho9, hr10⟩ := runF_ld_f32_backward p profile t O steps 9 .global (.inr rfl) (by decide)
    20 ⟨.register 122, 0⟩ _ (fun x => fixedGlobalAccess p .in0 t (noWrap .in0) x) s9
    hcomp hrun hs (by rw [hpc]; rfl) hp9 (fun x => global_f32_access p t .in0 noWrap (aligned .in0) disjoint t x)
  let s10 := ({(s9.emitMemory geometry (coord t)
      ⟨.gpuThread (thread t), .load, ⟨.weak, none, .generic⟩, some (fixedGlobalAccess p .in0 t (noWrap .in0) in0Val), none⟩).advance
      with query := s9.query + 1}).write 20 (.real .f32 in0Val)
  have ht10 := step_mov_b32_real fixedProgram p profile t O s10 55 20 in0Val
    (by simp [s10, MachineState.write, MachineState.advance, MachineState.emitMemory, hs])
    (by simp [s10, MachineState.write, MachineState.advance, MachineState.emitMemory, hpc]; rfl)
    (by simp [s10, MachineState.write, PTX.put])
  let s11 := s10.advance.write 55 (.real .f32 in0Val)
  have ht11 := step_mov_u32_imm fixedProgram p profile t O s11 56 31
    (by simp [s11, s10, MachineState.write, MachineState.advance, MachineState.emitMemory, hs])
    (by simp [s11, s10, MachineState.write, MachineState.advance, MachineState.emitMemory, hpc]; rfl)
  let s12 := s11.advance.write 56 (.bits 32 31)
  have ht12 := step_mov_u32_imm fixedProgram p profile t O s12 57 16
    (by simp [s12, s11, s10, MachineState.write, MachineState.advance, MachineState.emitMemory, hs])
    (by simp [s12, s11, s10, MachineState.write, MachineState.advance, MachineState.emitMemory, hpc]; rfl)
  let s13 := s12.advance.write 57 (.bits 32 16)
  have ht13 := step_mov_u32_imm fixedProgram p profile t O s13 58 (BitVec.ofInt 32 (-1))
    (by simp [s13, s12, s11, s10, MachineState.write, MachineState.advance, MachineState.emitMemory, hs])
    (by simp [s13, s12, s11, s10, MachineState.write, MachineState.advance, MachineState.emitMemory, hpc]; rfl)
  let s14 := s13.advance.write 58 (.bits 32 (BitVec.ofInt 32 (-1)))
  have hr14 : runF p profile t O 14 = s14 := by
    change tick (tick (tick (tick (runF p profile t O 10)))) = s14
    dsimp only [tick]; rw [hr10, ht10, ht11, ht12, ht13]
  refine ⟨in0Val, s14, hr14, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [s14, s13, s12, s11, s10, MachineState.write, MachineState.advance, MachineState.emitMemory, hs]
  · simp [s14, s13, s12, s11, s10, MachineState.write, MachineState.advance, MachineState.emitMemory, hpc]
  · simp [s14, s13, s12, s11, s10, MachineState.write, MachineState.advance, MachineState.emitMemory, hi]
  · simp [s14, s13, s12, s11, s10, MachineState.write, MachineState.advance, MachineState.emitMemory, hq]
  · simp [s14, s13, s12, s11, s10, MachineState.write, MachineState.advance, MachineState.emitMemory, fMemLoadEvent, thread, hi]
  · simp [s14, s13, s12, s11, s10, MachineState.write, MachineState.advance, PTX.put]
  · simp [s14, s13, s12, s11, MachineState.write, MachineState.advance, PTX.put]
  · simp [s14, s13, s12, MachineState.write, MachineState.advance, PTX.put]
  · simp [s14, s13, MachineState.write, MachineState.advance, PTX.put]
  · simp [s14, MachineState.write, PTX.put]
  · intro r h20 h55 h56 h57 h58
    simp [s14, s13, s12, s11, s10, MachineState.write, MachineState.advance, MachineState.emitMemory,
      PTX.put, h20, h55, h56, h57, h58]

private theorem bfly_stage_prep_backward (p : Params) (profile : MachineProfile) (t : Tid)
    (O : Oracle) (steps idx : Nat) (s : MachineState)
    (rShfl pDst rIn rOff rClamp rMask rOther rAcc rCur rNextRaw rNextOff : Register)
    (x : ℝ) (offVal nextOffVal : BitVec 32)
    (hne_cur : rCur ≠ rShfl) (hne_cur_p : rCur ≠ pDst) (hne_cur_o : rCur ≠ rOther)
    (hne_shfl_p : rShfl ≠ pDst)
    (hne_next : rNextRaw ≠ rNextOff) (hne_acc : rAcc ≠ rNextRaw) (hne_acc2 : rAcc ≠ rNextOff)
    (hs : s.status = .running) (hrun : runF p profile t O idx = s)
    (hcomp : (runF p profile t O steps).status = .exited)
    (hf0 : fixedProgram[s.pc]? = some ⟨none, .shuffle ⟨.butterfly, rShfl, some pDst, .register rIn, .register rOff, .register rClamp, .register rMask⟩⟩)
    (hf1 : fixedProgram[s.pc + 1]? = some ⟨none, .scalar (.move (.raw .w32) rOther (.register rShfl))⟩)
    (hf2 : fixedProgram[s.pc + 2]? = some ⟨none, .scalar (.realBinary .add .f32 ⟨none, .precise, false, false⟩ rAcc (.register rCur) (.register rOther))⟩)
    (hf3 : fixedProgram[s.pc + 3]? = some ⟨none, .scalar (.move (.raw .w32) rNextRaw (.register rAcc))⟩)
    (hf4 : fixedProgram[s.pc + 4]? = some ⟨none, .scalar (.move (.unsigned .w32) rNextOff (.immediate (.bits 32 nextOffVal)))⟩)
    (hin : s.registers rIn = some (.real .f32 x))
    (hcur : s.registers rCur = some (.real .f32 x))
    (hoff : s.registers rOff = some (.bits 32 offVal))
    (hcl : s.registers rClamp = some (.bits 32 31))
    (hmem : s.registers rMask = some (.bits 32 (BitVec.ofInt 32 (-1)))) :
    ∃ (outVal : Scalar) (y : ℝ) (s' : MachineState),
      O s.query = .scalar outVal ∧ MachineState.real .f32 outVal = .ok y ∧
      runF p profile t O (idx + 5) = s' ∧
      s'.status = .running ∧
      s'.pc = s.pc + 5 ∧ s'.instruction = s.instruction + 5 ∧ s'.query = s.query + 1 ∧
      s'.events = s.events ++ [fShflBflyEvent t s.instruction offVal x outVal] ∧
      s'.registers rAcc = some (.real .f32 (x + y)) ∧
      s'.registers rNextRaw = some (.real .f32 (x + y)) ∧
      s'.registers rNextOff = some (.bits 32 nextOffVal) ∧
      (∀ r, r ≠ rShfl → r ≠ pDst → r ≠ rOther → r ≠ rAcc → r ≠ rNextRaw → r ≠ rNextOff → s'.registers r = s.registers r) := by
  let tick := MachineState.tick fixedProgram geometry (coord t) profile (memory p) O
  obtain ⟨outVal, y, hq, hry, hr3⟩ := runF_bfly_triple_backward p profile t O steps idx s
    rShfl pDst rIn rOff rClamp rMask rOther rAcc rCur x offVal
    hne_cur hne_cur_p hne_cur_o hne_shfl_p hs hrun hcomp hf0 hf1 hf2 hin hcur hoff hcl hmem
  let ev := fShflBflyEvent t s.instruction offVal x outVal
  let s1 := (({ s.advance with query := s.query + 1, events := s.events ++ [ev] }.write
    rShfl outVal).write pDst (.predicate (shufflePartner .butterfly (thread t).lane ⟨offVal, 31, BitVec.ofInt 32 (-1)⟩).2))
  let s2 := s1.advance.write rOther outVal
  let s3 := s2.advance.write rAcc (.real .f32 (x + y))
  have ht4 := step_mov_b32_real fixedProgram p profile t O s3 rNextRaw rAcc (x + y)
    (by simp [s3, s2, s1, MachineState.write, MachineState.advance, hs])
    (by simp [s3, s2, s1, MachineState.write, MachineState.advance]; exact hf3)
    (by simp [s3, MachineState.write, PTX.put])
  let s4 := s3.advance.write rNextRaw (.real .f32 (x + y))
  have ht5 := step_mov_u32_imm fixedProgram p profile t O s4 rNextOff nextOffVal
    (by simp [s4, s3, s2, s1, MachineState.write, MachineState.advance, hs])
    (by simp [s4, s3, s2, s1, MachineState.write, MachineState.advance, Nat.add_assoc]; exact hf4)
  let s5 := s4.advance.write rNextOff (.bits 32 nextOffVal)
  refine ⟨outVal, y, s5, hq, hry, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change tick (tick (runF p profile t O (idx + 3))) = s5
    dsimp only [tick]; rw [hr3, ht4, ht5]
  · simp [s5, s4, s3, s2, s1, MachineState.write, MachineState.advance, hs]
  · simp [s5, s4, s3, s2, s1, MachineState.write, MachineState.advance]
  · simp [s5, s4, s3, s2, s1, MachineState.write, MachineState.advance]
  · simp [s5, s4, s3, s2, s1, MachineState.write, MachineState.advance]
  · simp [s5, s4, s3, s2, s1, MachineState.write, MachineState.advance, ev]
  · simp [s5, s4, s3, MachineState.write, MachineState.advance, PTX.put, hne_acc, hne_acc2]
  · simp [s5, s4, MachineState.write, MachineState.advance, PTX.put, hne_next]
  · simp [s5, MachineState.write, PTX.put]
  · intro r h1 h2 h3 h4 h5 h6
    simp [s5, s4, s3, s2, s1, MachineState.write, MachineState.advance, PTX.put, h1, h2, h3, h4, h5, h6]

private theorem fixed_phase2 (p : Params) (profile : MachineProfile) (t : Tid)
    (O : Oracle) (steps : Nat) (in0Val : ℝ) (s14 : MachineState)
    (hcomp : (runF p profile t O steps).status = .exited)
    (hrun : runF p profile t O 14 = s14)
    (hs : s14.status = .running) (hpc : s14.pc = 14) (hi : s14.instruction = 15) (hq : s14.query = 1)
    (h20 : s14.registers 20 = some (.real .f32 in0Val))
    (h55 : s14.registers 55 = some (.real .f32 in0Val))
    (h56 : s14.registers 56 = some (.bits 32 31))
    (h57 : s14.registers 57 = some (.bits 32 16))
    (h58 : s14.registers 58 = some (.bits 32 (BitVec.ofInt 32 (-1)))) :
    ∃ (b0s b1s b2s b3s b4s : Scalar) (b0 b1 b2 b3 b4 : ℝ) (s37 : MachineState),
      MachineState.real .f32 b0s = .ok b0 ∧
      MachineState.real .f32 b1s = .ok b1 ∧
      MachineState.real .f32 b2s = .ok b2 ∧
      MachineState.real .f32 b3s = .ok b3 ∧
      MachineState.real .f32 b4s = .ok b4 ∧
      runF p profile t O 37 = s37 ∧
      s37.status = .running ∧
      s37.pc = 37 ∧ s37.instruction = 38 ∧ s37.query = 6 ∧
      s37.events = s14.events ++
        [ fShflBflyEvent t 15 16 in0Val b0s
        , fShflBflyEvent t 20 8 (in0Val + b0) b1s
        , fShflBflyEvent t 25 4 ((in0Val + b0) + b1) b2s
        , fShflBflyEvent t 30 2 (((in0Val + b0) + b1) + b2) b3s
        , fShflBflyEvent t 35 1 ((((in0Val + b0) + b1) + b2) + b3) b4s ] ∧
      s37.registers 18 = some (.real .f32 (((((in0Val + b0) + b1) + b2) + b3) + b4)) ∧
      s37.registers 56 = some (.bits 32 31) ∧
      s37.registers 57 = some (.bits 32 16) ∧
      s37.registers 58 = some (.bits 32 (BitVec.ofInt 32 (-1))) ∧
      s37.registers 61 = some (.bits 32 8) ∧
      s37.registers 64 = some (.bits 32 4) ∧
      s37.registers 67 = some (.bits 32 2) ∧
      s37.registers 70 = some (.bits 32 1) ∧
      (∀ r, r ∈ [116, 117, 118, 115, 54] → s37.registers r = s14.registers r) := by
  obtain ⟨b0s, b0, s19, _, hb0, hr19, hs19, pc19, i19, q19, e19, r22, r60, r61, f19⟩ :=
    bfly_stage_prep_backward p profile t O steps 14 s14 59 1 55 57 56 58 21 22 20 60 61
      in0Val 16 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      hs hrun hcomp (by rw [hpc]; rfl) (by rw [hpc]; rfl) (by rw [hpc]; rfl) (by rw [hpc]; rfl) (by rw [hpc]; rfl)
      h55 h20 h57 h56 h58
  have hpc19 : s19.pc = 19 := by omega
  have hi19 : s19.instruction = 20 := by omega
  obtain ⟨b1s, b1, s24, _, hb1, hr24, hs24, pc24, i24, q24, e24, r24, r63, r64, f24⟩ :=
    bfly_stage_prep_backward p profile t O steps 19 s19 62 2 60 61 56 58 23 24 22 63 64
      (in0Val + b0) 8 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      hs19 hr19 hcomp (by rw [hpc19]; rfl) (by rw [hpc19]; rfl) (by rw [hpc19]; rfl) (by rw [hpc19]; rfl) (by rw [hpc19]; rfl)
      r60 r22 r61 (by rw [f19 56 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h56)
      (by rw [f19 58 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h58)
  have hpc24 : s24.pc = 24 := by omega
  have hi24 : s24.instruction = 25 := by omega
  obtain ⟨b2s, b2, s29, _, hb2, hr29, hs29, pc29, i29, q29, e29, r26, r66, r67, f29⟩ :=
    bfly_stage_prep_backward p profile t O steps 24 s24 65 3 63 64 56 58 25 26 24 66 67
      ((in0Val + b0) + b1) 4 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      hs24 hr24 hcomp (by rw [hpc24]; rfl) (by rw [hpc24]; rfl) (by rw [hpc24]; rfl) (by rw [hpc24]; rfl) (by rw [hpc24]; rfl)
      r63 r24 r64 (by rw [f24 56 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        f19 56 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h56)
      (by rw [f24 58 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        f19 58 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h58)
  have hpc29 : s29.pc = 29 := by omega
  have hi29 : s29.instruction = 30 := by omega
  obtain ⟨b3s, b3, s34, _, hb3, hr34, hs34, pc34, i34, q34, e34, r28, r69, r70, f34⟩ :=
    bfly_stage_prep_backward p profile t O steps 29 s29 68 4 66 67 56 58 27 28 26 69 70
      (((in0Val + b0) + b1) + b2) 2 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      hs29 hr29 hcomp (by rw [hpc29]; rfl) (by rw [hpc29]; rfl) (by rw [hpc29]; rfl) (by rw [hpc29]; rfl) (by rw [hpc29]; rfl)
      r66 r26 r67 (by rw [f29 56 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        f24 56 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        f19 56 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h56)
      (by rw [f29 58 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        f24 58 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        f19 58 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h58)
  have hpc34 : s34.pc = 34 := by omega
  have hi34 : s34.instruction = 35 := by omega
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
  obtain ⟨b4s, b4, _, hb4, hr37⟩ := runF_bfly_triple_backward p profile t O steps 34 s34
    71 5 69 70 56 58 29 18 28 ((((in0Val + b0) + b1) + b2) + b3) 1
    (by decide) (by decide) (by decide) (by decide) hs34 hr34 hcomp
    (by rw [hpc34]; rfl) (by rw [hpc34]; rfl) (by rw [hpc34]; rfl)
    r69 r28 r70 h56_34 h58_34
  let ev34 := fShflBflyEvent t s34.instruction 1 ((((in0Val + b0) + b1) + b2) + b3) b4s
  let s35 := (({ s34.advance with query := s34.query + 1, events := s34.events ++ [ev34] }.write
    71 b4s).write 5 (.predicate (shufflePartner .butterfly (thread t).lane ⟨1, 31, BitVec.ofInt 32 (-1)⟩).2))
  let s36 := s35.advance.write 29 b4s
  let s37 := s36.advance.write 18 (.real .f32 (((((in0Val + b0) + b1) + b2) + b3) + b4))
  refine ⟨b0s, b1s, b2s, b3s, b4s, b0, b1, b2, b3, b4, s37, hb0, hb1, hb2, hb3, hb4, hr37,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [s37, s36, s35, MachineState.write, MachineState.advance, hs34]
  · simp [s37, s36, s35, MachineState.write, MachineState.advance, hpc34]
  · simp [s37, s36, s35, MachineState.write, MachineState.advance, hi34]
  · simp [s37, s36, s35, MachineState.write, MachineState.advance, q34, q29, q24, q19, hq]
  · simp [s37, s36, s35, MachineState.write, MachineState.advance, ev34, e34, e29, e24, e19,
      hi34, hi29, hi24, hi19, hi, List.append_assoc]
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

private theorem fixed_phase3 (p : Params) (profile : MachineProfile) (t : Tid)
    (O : Oracle) (warpSum0 : ℝ) (s37 : MachineState)
    (hs : s37.status = .running) (hpc : s37.pc = 37) (hi : s37.instruction = 38) (hq : s37.query = 6)
    (h54 : s37.registers 54 = some (.bits 32 (BitVec.ofNat 32 t.val)))
    (h18 : s37.registers 18 = some (.real .f32 warpSum0))
    (h70 : s37.registers 70 = some (.bits 32 1)) :
    let d0 := if isWarpLeaderF t then 0 else 5
    ∃ s49 : MachineState,
      (MachineState.tick fixedProgram geometry (coord t) profile (memory p) O)^[if isWarpLeaderF t then 12 else 7] s37 = s49 ∧
      s49.status = .running ∧
      s49.pc = 49 ∧
      s49.instruction = 50 - d0 ∧
      s49.query = 6 ∧
      s49.events = s37.events ++
        (if isWarpLeaderF t then
          [fMemStoreEvent t 45 (fixedSharedAccess (if t.val < 32 then 0 else 4) (by split_ifs <;> omega) warpSum0)]
         else []) ++
        [fBarArriveEvent t (49 - d0), fBarReturnEvent t (49 - d0)] ∧
      s49.registers 6 = some (.predicate (!isWarpLeaderF t)) ∧
      s49.registers 8 = some (.predicate (isWarpLeaderF t)) ∧
      s49.registers 81 = some (.bits 32 0) ∧
      s49.registers 80 = some (.bits 32 64) ∧
      (∀ r, r ∈ [116, 117, 118, 115, 54, 56, 57, 58, 61, 64, 67, 70] → s49.registers r = s37.registers r) := by
  let tick := MachineState.tick fixedProgram geometry (coord t) profile (memory p) O
  have ht37 := step_and_b32_imm fixedProgram p profile t O s37 53 54 (BitVec.ofNat 32 t.val) 31 hs (by rw [hpc]; rfl) h54
  rw [f_tid_and31 t] at ht37
  let s38 := s37.advance.write 53 (.bits 32 (BitVec.ofNat 32 (t.val % 32)))
  have ht38 := step_setp_s32_imm fixedProgram p profile t O s38 .ne 6 53 (BitVec.ofNat 32 (t.val % 32)) 0
    (by simp [s38, MachineState.write, MachineState.advance, hs])
    (by simp [s38, MachineState.write, MachineState.advance, hpc]; rfl)
    (by simp [s38, MachineState.write, PTX.put])
  rw [f_tid_isNotLeader] at ht38
  let s39 := s38.advance.write 6 (.predicate (!isWarpLeaderF t))
  have ht39 := step_bra_pred fixedProgram p profile t O s39 6 45 (!isWarpLeaderF t)
    (by simp [s39, s38, MachineState.write, MachineState.advance, hs])
    (by simp [s39, s38, MachineState.write, MachineState.advance, hpc]; rfl)
    (by simp [s39, MachineState.write, PTX.put])
  by_cases hl : isWarpLeaderF t = true
  · simp only [hl, Bool.not_true, Bool.false_eq_true, ite_false, ite_true, Nat.sub_zero] at ht39 ⊢
    let s40 := s39.advance
    have ht40 := step_shr_u32_imm fixedProgram p profile t O s40 73 54 (BitVec.ofNat 32 t.val) 3
      (by simp [s40, s39, s38, MachineState.write, MachineState.advance, hs])
      (by simp [s40, s39, s38, MachineState.write, MachineState.advance, hpc]; rfl)
      (by simp [s40, s39, s38, MachineState.write, MachineState.advance, PTX.put, h54])
    let s41 := s40.advance.write 73 (.bits 32 (integerShift false false (BitVec.ofNat 32 t.val) 3))
    have ht41 := step_and_b32_imm fixedProgram p profile t O s41 74 73
      (integerShift false false (BitVec.ofNat 32 t.val) 3) 536870908
      (by simp [s41, s40, s39, s38, MachineState.write, MachineState.advance, hs])
      (by simp [s41, s40, s39, s38, MachineState.write, MachineState.advance, hpc]; rfl)
      (by simp [s41, MachineState.write, PTX.put])
    let s42 := s41.advance.write 74 (.bits 32 ((integerShift false false (BitVec.ofNat 32 t.val) 3) &&& 536870908))
    have ht42 := step_mov_u32_imm fixedProgram p profile t O s42 75 0
      (by simp [s42, s41, s40, s39, s38, MachineState.write, MachineState.advance, hs])
      (by simp [s42, s41, s40, s39, s38, MachineState.write, MachineState.advance, hpc]; rfl)
    let s43 := s42.advance.write 75 (.bits 32 0)
    have ht43 := step_add_u32 fixedProgram p profile t O s43 76 75 74
      0 ((integerShift false false (BitVec.ofNat 32 t.val) 3) &&& 536870908)
      (by simp [s43, s42, s41, s40, s39, s38, MachineState.write, MachineState.advance, hs])
      (by simp [s43, s42, s41, s40, s39, s38, MachineState.write, MachineState.advance, hpc]; rfl)
      (by simp [s43, MachineState.write, PTX.put])
      (by simp [s43, s42, MachineState.write, MachineState.advance, PTX.put])
    let s44 := s43.advance.write 76 (.bits 32 (0 + ((integerShift false false (BitVec.ofNat 32 t.val) 3) &&& 536870908)))
    have hp44 : s44.memoryPointer geometry (coord t) ⟨.register 76, 0⟩ =
        .ok (BitVec.ofNat 64 (if t.val < 32 then 0 else 4)) := by
      rw [f_mp_reg32_zero s44 t 76 (0 + ((integerShift false false (BitVec.ofNat 32 t.val) 3) &&& 536870908))
        (by simp [s44, MachineState.write, PTX.put])]
      exact congrArg Except.ok (f_leader_shared_offset t hl)
    have ha44 := shared_store_f32_access p t (if t.val < 32 then 0 else 4)
      (by split_ifs <;> omega) (by split_ifs <;> decide) warpSum0
    let acc44 := fixedSharedAccess (if t.val < 32 then 0 else 4) (by split_ifs <;> omega) warpSum0
    have ht44 := step_st_f32 (O := O) fixedProgram p profile t .sharedCTA (.inl rfl)
      s44 (.register 18) ⟨.register 76, 0⟩ _ warpSum0 acc44
      (by simp [s44, s43, s42, s41, s40, s39, s38, MachineState.write, MachineState.advance, hs])
      (by simp [s44, s43, s42, s41, s40, s39, s38, MachineState.write, MachineState.advance, hpc]; rfl)
      hp44
      (by simp [MachineState.operand, s44, s43, s42, s41, s40, s39, s38, MachineState.write, MachineState.advance, PTX.put, h18])
      ha44 rfl (f_check_entry_param_shared p t acc44.footprint rfl)
    let s45 := (s44.emitMemory geometry (coord t)
      ⟨.gpuThread (thread t), .store, ⟨.weak, none, .generic⟩, none, some acc44⟩).advance
    have ht45 := step_setp_s32_imm fixedProgram p profile t O s45 .eq 8 53 (BitVec.ofNat 32 (t.val % 32)) 0
      (by simp [s45, s44, s43, s42, s41, s40, s39, s38, MachineState.write, MachineState.advance, MachineState.emitMemory, hs])
      (by simp [s45, s44, s43, s42, s41, s40, s39, s38, MachineState.write, MachineState.advance, MachineState.emitMemory, hpc]; rfl)
      (by simp [s45, s44, s43, s42, s41, s40, s39, s38, MachineState.write, MachineState.advance, MachineState.emitMemory, PTX.put])
    rw [f_tid_isLeader, hl] at ht45
    let s46 := s45.advance.write 8 (.predicate true)
    have ht46 := step_mov_u32_imm fixedProgram p profile t O s46 81 0
      (by simp [s46, s45, s44, s43, s42, s41, s40, s39, s38, MachineState.write, MachineState.advance, MachineState.emitMemory, hs])
      (by simp [s46, s45, s44, s43, s42, s41, s40, s39, s38, MachineState.write, MachineState.advance, MachineState.emitMemory, hpc]; rfl)
    let s47 := s46.advance.write 81 (.bits 32 0)
    have ht47 := step_mov_u32_imm fixedProgram p profile t O s47 80 64
      (by simp [s47, s46, s45, s44, s43, s42, s41, s40, s39, s38, MachineState.write, MachineState.advance, MachineState.emitMemory, hs])
      (by simp [s47, s46, s45, s44, s43, s42, s41, s40, s39, s38, MachineState.write, MachineState.advance, MachineState.emitMemory, hpc]; rfl)
    let s48 := s47.advance.write 80 (.bits 32 64)
    have ht48 := step_bar_sync fixedProgram p profile t O s48 70 80
      (by simp [s48, s47, s46, s45, s44, s43, s42, s41, s40, s39, s38, MachineState.write, MachineState.advance, MachineState.emitMemory, hs])
      (by simp [s48, s47, s46, s45, s44, s43, s42, s41, s40, s39, s38, MachineState.write, MachineState.advance, MachineState.emitMemory, hpc]; rfl)
      (by simp [s48, s47, s46, s45, s44, s43, s42, s41, s40, s39, s38, MachineState.write, MachineState.advance, MachineState.emitMemory, PTX.put, h70])
      (by simp [s48, MachineState.write, PTX.put])
    let s49 := (s48.emitKinds geometry (coord t) [.barrierArrive ⟨1, some 64, true⟩, .barrierReturn ⟨1, some 64, true⟩]).advance
    refine ⟨s49, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · change tick (tick (tick (tick (tick (tick (tick (tick (tick (tick (tick (tick s37))))))))))) = s49
      dsimp only [tick]; rw [ht37, ht38, ht39, ht40, ht41, ht42, ht43, ht44, ht45, ht46, ht47, ht48]
    · simp [s49, s48, s47, s46, s45, s44, s43, s42, s41, s40, s39, s38, MachineState.emitKinds, MachineState.emitMemory, MachineState.write, MachineState.advance, hs]
    · simp [s49, s48, s47, s46, s45, s44, s43, s42, s41, s40, s39, s38, MachineState.emitKinds, MachineState.emitMemory, MachineState.write, MachineState.advance, hpc]
    · simp [s49, s48, s47, s46, s45, s44, s43, s42, s41, s40, s39, s38, MachineState.emitKinds, MachineState.emitMemory, MachineState.write, MachineState.advance, hi]
    · simp [s49, s48, s47, s46, s45, s44, s43, s42, s41, s40, s39, s38, MachineState.emitKinds, MachineState.emitMemory, MachineState.write, MachineState.advance, hq]
    · simp [s49, s48, s47, s46, s45, s44, s43, s42, s41, s40, s39, s38, MachineState.emitKinds, MachineState.emitMemory, MachineState.write, MachineState.advance, hi,
        fMemStoreEvent, acc44, fBarArriveEvent, fBarReturnEvent, thread, List.append_assoc]
    · simp [s49, s48, s47, s46, s45, s44, s43, s42, s41, s40, s39, s38, MachineState.emitKinds, MachineState.emitMemory, MachineState.write, MachineState.advance, PTX.put, hl]
    · simp [s49, s48, s47, s46, s45, MachineState.emitKinds, MachineState.write, MachineState.advance, PTX.put]
    · simp [s49, s48, s47, MachineState.emitKinds, MachineState.write, MachineState.advance, PTX.put]
    · simp [s49, s48, MachineState.emitKinds, MachineState.write, MachineState.advance, PTX.put]
    · intro r hr
      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hr
      have hn : ∀ x ∈ ([80, 81, 8, 76, 75, 74, 73, 6, 53] : List Register), r ≠ x := by
        rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      simp [s49, s48, s47, s46, s45, s44, s43, s42, s41, s40, s39, s38, MachineState.emitKinds,
        MachineState.emitMemory, MachineState.write, MachineState.advance, PTX.put,
        hn 80 (by decide), hn 81 (by decide), hn 8 (by decide), hn 76 (by decide),
        hn 75 (by decide), hn 74 (by decide), hn 73 (by decide), hn 6 (by decide), hn 53 (by decide)]
  · have hfl : isWarpLeaderF t = false := Bool.eq_false_iff.mpr hl
    simp only [hfl, Bool.not_false, Bool.false_eq_true, ite_false, ite_true] at ht39 ⊢
    let s45 := { s39 with pc := 45, instruction := s39.instruction + 1 }
    have ht45 := step_setp_s32_imm fixedProgram p profile t O s45 .eq 8 53 (BitVec.ofNat 32 (t.val % 32)) 0
      (by simp [s45, s39, s38, MachineState.write, MachineState.advance, hs])
      (by simp [s45, s39, s38, MachineState.write, MachineState.advance]; rfl)
      (by simp [s45, s39, s38, MachineState.write, MachineState.advance, PTX.put])
    rw [f_tid_isLeader, hfl] at ht45
    let s46 := s45.advance.write 8 (.predicate false)
    have ht46 := step_mov_u32_imm fixedProgram p profile t O s46 81 0
      (by simp [s46, s45, s39, s38, MachineState.write, MachineState.advance, hs])
      (by simp [s46, s45, s39, s38, MachineState.write, MachineState.advance]; rfl)
    let s47 := s46.advance.write 81 (.bits 32 0)
    have ht47 := step_mov_u32_imm fixedProgram p profile t O s47 80 64
      (by simp [s47, s46, s45, s39, s38, MachineState.write, MachineState.advance, hs])
      (by simp [s47, s46, s45, s39, s38, MachineState.write, MachineState.advance]; rfl)
    let s48 := s47.advance.write 80 (.bits 32 64)
    have ht48 := step_bar_sync fixedProgram p profile t O s48 70 80
      (by simp [s48, s47, s46, s45, s39, s38, MachineState.write, MachineState.advance, hs])
      (by simp [s48, s47, s46, s45, s39, s38, MachineState.write, MachineState.advance]; rfl)
      (by simp [s48, s47, s46, s45, s39, s38, MachineState.write, MachineState.advance, PTX.put, h70])
      (by simp [s48, MachineState.write, PTX.put])
    let s49 := (s48.emitKinds geometry (coord t) [.barrierArrive ⟨1, some 64, true⟩, .barrierReturn ⟨1, some 64, true⟩]).advance
    refine ⟨s49, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · change tick (tick (tick (tick (tick (tick (tick s37)))))) = s49
      dsimp only [tick]; rw [ht37, ht38, ht39, ht45, ht46, ht47, ht48]
    · simp [s49, s48, s47, s46, s45, s39, s38, MachineState.emitKinds, MachineState.write, MachineState.advance, hs]
    · simp [s49, s48, s47, s46, s45, s39, s38, MachineState.emitKinds, MachineState.write, MachineState.advance]
    · simp [s49, s48, s47, s46, s45, s39, s38, MachineState.emitKinds, MachineState.write, MachineState.advance, hi]
    · simp [s49, s48, s47, s46, s45, s39, s38, MachineState.emitKinds, MachineState.write, MachineState.advance, hq]
    · simp [s49, s48, s47, s46, s45, s39, s38, MachineState.emitKinds, MachineState.write, MachineState.advance, hi,
        fBarArriveEvent, fBarReturnEvent, thread, List.append_assoc]
    · simp [s49, s48, s47, s46, s45, s39, s38, MachineState.emitKinds, MachineState.write, MachineState.advance, PTX.put, hfl]
    · simp [s49, s48, s47, s46, MachineState.emitKinds, MachineState.write, MachineState.advance, PTX.put]
    · simp [s49, s48, s47, MachineState.emitKinds, MachineState.write, MachineState.advance, PTX.put]
    · simp [s49, s48, MachineState.emitKinds, MachineState.write, MachineState.advance, PTX.put]
    · intro r hr
      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hr
      have hn : ∀ x ∈ ([80, 81, 8, 6, 53] : List Register), r ≠ x := by
        rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      simp [s49, s48, s47, s46, s45, s39, s38, MachineState.emitKinds,
        MachineState.write, MachineState.advance, PTX.put,
        hn 80 (by decide), hn 81 (by decide), hn 8 (by decide), hn 6 (by decide), hn 53 (by decide)]

private theorem fixed_phase4 (p : Params) (noWrap : ∀ b, p.base b + 256 ≤ 2^64)
    (aligned : ∀ b, p.base b % 4 = 0)
    (disjoint : ∀ a b, a ≠ b → p.base a + 256 ≤ p.base b ∨ p.base b + 256 ≤ p.base a)
    (profile : MachineProfile) (t : Tid) (O : Oracle) (steps idx : Nat) (s49 : MachineState)
    (hcomp : (runF p profile t O steps).status = .exited)
    (hrun : runF p profile t O idx = s49)
    (hs : s49.status = .running) (hpc : s49.pc = 49) (hq : s49.query = 6)
    (h8 : s49.registers 8 = some (.predicate (isWarpLeaderF t)))
    (h81 : s49.registers 81 = some (.bits 32 0))
    (h80 : s49.registers 80 = some (.bits 32 64))
    (h56 : s49.registers 56 = some (.bits 32 31))
    (h58 : s49.registers 58 = some (.bits 32 (BitVec.ofInt 32 (-1))))
    (h70 : s49.registers 70 = some (.bits 32 1))
    (h115 : s49.registers 115 = some (.bits 64 (BitVec.ofNat 64 t.val)))
    (h116 : s49.registers 116 = some (.bits 64 (parameterPointer p 1)))
    (h117 : s49.registers 117 = some (.bits 64 (parameterPointer p 2))) :
    ∃ (s0_1 s0_0 sh0_out : ℝ) (sh0_outS : Scalar) (s64 : MachineState),
      MachineState.real .f32 sh0_outS = .ok sh0_out ∧
      runF p profile t O (idx + 15) = s64 ∧
      s64.status = .running ∧
      s64.pc = 64 ∧ s64.instruction = s49.instruction + 15 ∧ s64.query = 9 ∧
      s64.events = s49.events ++
        [ fMemLoadEvent t s49.instruction (fixedSharedAccess 4 (by decide) s0_1)
        , fMemLoadEvent t (s49.instruction + 1) (fixedSharedAccess 0 (by decide) s0_0)
        , fShflIdxEvent t (s49.instruction + 5) (if isWarpLeaderF t then s0_0 + s0_1 else s0_0) sh0_outS
        , fBarArriveEvent t (s49.instruction + 7)
        , fBarReturnEvent t (s49.instruction + 7)
        , fMemStoreEvent t (s49.instruction + 12) (fixedGlobalAccess p .out0 t (noWrap .out0) sh0_out) ] ∧
      s64.registers 127 = some (.bits 64 (BitVec.ofNat 64 (p.base .in1 + 4 * t.val))) ∧
      s64.registers 124 = some (.bits 64 (BitVec.ofNat 64 (4 * t.val))) ∧
      (∀ r, r ∈ [6, 8, 54, 56, 57, 58, 61, 64, 67, 70, 80, 81, 118] → s64.registers r = s49.registers r) := by
  let tick := MachineState.tick fixedProgram geometry (coord t) profile (memory p) O
  obtain ⟨s0_1, _, hr50⟩ := runF_ld_f32_backward p profile t O steps idx .sharedCTA (.inl rfl) (by decide)
    30 ⟨.immediate (.bits 32 0), 4⟩ 4 (fun x => fixedSharedAccess 4 (by decide) x) s49
    hcomp hrun hs (by rw [hpc]; rfl) (f_mp_imm32_off s49 t 4)
    (fun x => shared_store_f32_access p t 4 (by decide) (by decide) x)
  let s50 := ({(s49.emitMemory geometry (coord t)
      ⟨.gpuThread (thread t), .load, ⟨.weak, none, .generic⟩, some (fixedSharedAccess 4 (by decide) s0_1), none⟩).advance
      with query := s49.query + 1}).write 30 (.real .f32 s0_1)
  obtain ⟨s0_0, _, hr51⟩ := runF_ld_f32_backward p profile t O steps (idx + 1) .sharedCTA (.inl rfl) (by decide)
    31 ⟨.immediate (.bits 32 0), 0⟩ 0 (fun x => fixedSharedAccess 0 (by decide) x) s50
    hcomp hr50 (by simp [s50, MachineState.write, MachineState.advance, MachineState.emitMemory, hs])
    (by simp [s50, MachineState.write, MachineState.advance, MachineState.emitMemory, hpc]; rfl)
    (f_mp_imm32_off s50 t 0)
    (fun x => shared_store_f32_access p t 0 (by decide) (by decide) x)
  let s51 := ({(s50.emitMemory geometry (coord t)
      ⟨.gpuThread (thread t), .load, ⟨.weak, none, .generic⟩, some (fixedSharedAccess 0 (by decide) s0_0), none⟩).advance
      with query := s50.query + 1}).write 31 (.real .f32 s0_0)
  have ht51 := step_add_f32 fixedProgram p profile t O s51 32 31 30 s0_0 s0_1
    (by simp [s51, s50, MachineState.write, MachineState.advance, MachineState.emitMemory, hs])
    (by simp [s51, s50, MachineState.write, MachineState.advance, MachineState.emitMemory, hpc]; rfl)
    (by simp [s51, MachineState.write, PTX.put])
    (by simp [s51, s50, MachineState.write, MachineState.advance, MachineState.emitMemory, PTX.put])
  let s52 := s51.advance.write 32 (.real .f32 (s0_0 + s0_1))
  have ht52 := step_selp_f32 fixedProgram p profile t O s52 33 32 31 8 (s0_0 + s0_1) s0_0 (isWarpLeaderF t)
    (by simp [s52, s51, s50, MachineState.write, MachineState.advance, MachineState.emitMemory, hs])
    (by simp [s52, s51, s50, MachineState.write, MachineState.advance, MachineState.emitMemory, hpc]; rfl)
    (by simp [s52, MachineState.write, PTX.put])
    (by simp [s52, s51, MachineState.write, MachineState.advance, PTX.put])
    (by simp [s52, s51, s50, MachineState.write, MachineState.advance, MachineState.emitMemory, PTX.put, h8])
  let sh0_in := if isWarpLeaderF t then s0_0 + s0_1 else s0_0
  let s53 := s52.advance.write 33 (.real .f32 sh0_in)
  have ht53 := step_mov_b32_real fixedProgram p profile t O s53 83 33 sh0_in
    (by simp [s53, s52, s51, s50, MachineState.write, MachineState.advance, MachineState.emitMemory, hs])
    (by simp [s53, s52, s51, s50, MachineState.write, MachineState.advance, MachineState.emitMemory, hpc]; rfl)
    (by simp [s53, MachineState.write, PTX.put])
  let s54 := s53.advance.write 83 (.real .f32 sh0_in)
  have hr54 : runF p profile t O (idx + 5) = s54 := by
    change tick (tick (tick (runF p profile t O (idx + 2)))) = s54
    dsimp only [tick]; rw [hr51, ht51, ht52, ht53]
  obtain ⟨sh0_outS, sh0_out, _, hsh0_ok, hr58⟩ := runF_shfl_idx_bar_add_backward p profile t O steps (idx + 5) s54
    86 9 83 81 56 58 34 70 80 35 sh0_in (by decide)
    (by simp [s54, s53, s52, s51, s50, MachineState.write, MachineState.advance, MachineState.emitMemory, hs])
    hr54 hcomp
    (by simp [s54, s53, s52, s51, s50, MachineState.write, MachineState.advance, MachineState.emitMemory, hpc]; rfl)
    (by simp [s54, s53, s52, s51, s50, MachineState.write, MachineState.advance, MachineState.emitMemory, hpc]; rfl)
    (by simp [s54, s53, s52, s51, s50, MachineState.write, MachineState.advance, MachineState.emitMemory, hpc]; rfl)
    (by simp [s54, s53, s52, s51, s50, MachineState.write, MachineState.advance, MachineState.emitMemory, hpc]; rfl)
    (by decide)
    (by simp [s54, MachineState.write, PTX.put])
    (by simp [s54, s53, s52, s51, s50, MachineState.write, MachineState.advance, MachineState.emitMemory, PTX.put, h81])
    (by simp [s54, s53, s52, s51, s50, MachineState.write, MachineState.advance, MachineState.emitMemory, PTX.put, h56])
    (by simp [s54, s53, s52, s51, s50, MachineState.write, MachineState.advance, MachineState.emitMemory, PTX.put, h58])
    (by simp [s54, s53, s52, s51, s50, MachineState.write, MachineState.advance, MachineState.emitMemory, PTX.put, h70])
    (by simp [s54, s53, s52, s51, s50, MachineState.write, MachineState.advance, MachineState.emitMemory, PTX.put, h80])
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  let s58 := ((((({ (s54.advance) with query := s54.query + 1, events := s54.events ++ [fShflIdxEvent t s54.instruction sh0_in sh0_outS] }.write 86 sh0_outS).write 9 (.predicate (shufflePartner .index (thread t).lane ⟨0, 31, BitVec.ofInt 32 (-1)⟩).2)).advance.write 34 sh0_outS).emitKinds geometry (coord t) [.barrierArrive ⟨1, some 64, true⟩, .barrierReturn ⟨1, some 64, true⟩]).advance.advance.write 35 (.real .f32 sh0_out))
  have ht58 := step_cvta_global fixedProgram p profile t O s58 123 117 (parameterPointer p 2)
    (by simp [s58, s54, s53, s52, s51, s50, MachineState.emitKinds, MachineState.write, MachineState.advance, MachineState.emitMemory, hs])
    (by simp [s58, s54, s53, s52, s51, s50, MachineState.emitKinds, MachineState.write, MachineState.advance, MachineState.emitMemory, hpc]; rfl)
    (by simp [s58, s54, s53, s52, s51, s50, MachineState.emitKinds, MachineState.write, MachineState.advance, MachineState.emitMemory, PTX.put, h117])
  let s59 := s58.advance.write 123 (.bits 64 (parameterPointer p 2))
  have ht59 := step_shl_b64_imm fixedProgram p profile t O s59 124 115 (BitVec.ofNat 64 t.val) 2
    (by simp [s59, s58, s54, s53, s52, s51, s50, MachineState.emitKinds, MachineState.write, MachineState.advance, MachineState.emitMemory, hs])
    (by simp [s59, s58, s54, s53, s52, s51, s50, MachineState.emitKinds, MachineState.write, MachineState.advance, MachineState.emitMemory, hpc]; rfl)
    (by simp [s59, s58, s54, s53, s52, s51, s50, MachineState.emitKinds, MachineState.write, MachineState.advance, MachineState.emitMemory, PTX.put, h115])
  rw [f_tid_shl2] at ht59
  let s60 := s59.advance.write 124 (.bits 64 (BitVec.ofNat 64 (4 * t.val)))
  have ht60 := step_add_u64 fixedProgram p profile t O s60 125 123 124
    (parameterPointer p 2) (BitVec.ofNat 64 (4 * t.val))
    (by simp [s60, s59, s58, s54, s53, s52, s51, s50, MachineState.emitKinds, MachineState.write, MachineState.advance, MachineState.emitMemory, hs])
    (by simp [s60, s59, s58, s54, s53, s52, s51, s50, MachineState.emitKinds, MachineState.write, MachineState.advance, MachineState.emitMemory, hpc]; rfl)
    (by simp [s60, s59, MachineState.write, MachineState.advance, PTX.put])
    (by simp [s60, MachineState.write, PTX.put])
  rw [f_tid_ptr_add 2 p .out0 rfl (noWrap .out0) t] at ht60
  let s61 := s60.advance.write 125 (.bits 64 (BitVec.ofNat 64 (p.base .out0 + 4 * t.val)))
  have hp61 := f_mp_reg64 s61 t 125 (BitVec.ofNat 64 (p.base .out0 + 4 * t.val)) (by simp [s61, MachineState.write, PTX.put])
  have ha61 := global_f32_access p t .out0 noWrap (aligned .out0) disjoint t sh0_out
  let acc61 := fixedGlobalAccess p .out0 t (noWrap .out0) sh0_out
  have ht61 := step_st_f32 (O := O) fixedProgram p profile t .global (.inr rfl) s61 (.register 35) ⟨.register 125, 0⟩ _ sh0_out acc61
    (by simp [s61, s60, s59, s58, s54, s53, s52, s51, s50, MachineState.emitKinds, MachineState.write, MachineState.advance, MachineState.emitMemory, hs])
    (by simp [s61, s60, s59, s58, s54, s53, s52, s51, s50, MachineState.emitKinds, MachineState.write, MachineState.advance, MachineState.emitMemory, hpc]; rfl)
    hp61
    (by simp [MachineState.operand, s61, s60, s59, s58, MachineState.write, MachineState.advance, PTX.put])
    ha61 rfl (f_check_entry_param_global p t acc61.footprint rfl)
  let s62 := (s61.emitMemory geometry (coord t)
      ⟨.gpuThread (thread t), .store, ⟨.weak, none, .generic⟩, none, some acc61⟩).advance
  have ht62 := step_cvta_global fixedProgram p profile t O s62 126 116 (parameterPointer p 1)
    (by simp [s62, s61, s60, s59, s58, s54, s53, s52, s51, s50, MachineState.emitKinds, MachineState.write, MachineState.advance, MachineState.emitMemory, hs])
    (by simp [s62, s61, s60, s59, s58, s54, s53, s52, s51, s50, MachineState.emitKinds, MachineState.write, MachineState.advance, MachineState.emitMemory, hpc]; rfl)
    (by simp [s62, s61, s60, s59, s58, s54, s53, s52, s51, s50, MachineState.emitKinds, MachineState.write, MachineState.advance, MachineState.emitMemory, PTX.put, h116])
  let s63 := s62.advance.write 126 (.bits 64 (parameterPointer p 1))
  have ht63 := step_add_u64 fixedProgram p profile t O s63 127 126 124
    (parameterPointer p 1) (BitVec.ofNat 64 (4 * t.val))
    (by simp [s63, s62, s61, s60, s59, s58, s54, s53, s52, s51, s50, MachineState.emitKinds, MachineState.write, MachineState.advance, MachineState.emitMemory, hs])
    (by simp [s63, s62, s61, s60, s59, s58, s54, s53, s52, s51, s50, MachineState.emitKinds, MachineState.write, MachineState.advance, MachineState.emitMemory, hpc]; rfl)
    (by simp [s63, MachineState.write, PTX.put])
    (by simp [s63, s62, s61, s60, MachineState.write, MachineState.advance, MachineState.emitMemory, PTX.put])
  rw [f_tid_ptr_add 1 p .in1 rfl (noWrap .in1) t] at ht63
  let s64 := s63.advance.write 127 (.bits 64 (BitVec.ofNat 64 (p.base .in1 + 4 * t.val)))
  have hr64 : runF p profile t O (idx + 15) = s64 := by
    have hstep : idx + 15 = (idx + 5 + 4) + 6 := by omega
    rw [hstep, runF_split, hr58]
    change tick (tick (tick (tick (tick (tick s58))))) = s64
    dsimp only [tick]; rw [ht58, ht59, ht60, ht61, ht62, ht63]
  refine ⟨s0_1, s0_0, sh0_out, sh0_outS, s64, hsh0_ok, hr64, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [s64, s63, s62, s61, s60, s59, s58, s54, s53, s52, s51, s50, MachineState.emitKinds, MachineState.write, MachineState.advance, MachineState.emitMemory, hs]
  · simp [s64, s63, s62, s61, s60, s59, s58, s54, s53, s52, s51, s50, MachineState.emitKinds, MachineState.write, MachineState.advance, MachineState.emitMemory, hpc]
  · simp [s64, s63, s62, s61, s60, s59, s58, s54, s53, s52, s51, s50, MachineState.emitKinds, MachineState.write, MachineState.advance, MachineState.emitMemory]
  · simp [s64, s63, s62, s61, s60, s59, s58, s54, s53, s52, s51, s50, MachineState.emitKinds, MachineState.write, MachineState.advance, MachineState.emitMemory, hq]
  · simp [s64, s63, s62, s61, s60, s59, s58, s54, s53, s52, s51, s50, MachineState.emitKinds, MachineState.write, MachineState.advance, MachineState.emitMemory,
      fMemLoadEvent, fShflIdxEvent, fBarArriveEvent, fBarReturnEvent, fMemStoreEvent, sh0_in, acc61, thread, List.append_assoc]
  · simp [s64, MachineState.write, PTX.put]
  · simp [s64, s63, s62, s61, s60, MachineState.write, MachineState.advance, MachineState.emitMemory, PTX.put]
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    have hn : ∀ x ∈ ([127, 126, 125, 124, 123, 35, 34, 9, 86, 83, 33, 32, 31, 30] : List Register), r ≠ x := by
      rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    simp [s64, s63, s62, s61, s60, s59, s58, s54, s53, s52, s51, s50, MachineState.emitKinds, MachineState.write, MachineState.advance, MachineState.emitMemory, PTX.put,
      hn 127 (by decide), hn 126 (by decide), hn 125 (by decide), hn 124 (by decide), hn 123 (by decide), hn 35 (by decide),
      hn 34 (by decide), hn 9 (by decide), hn 86 (by decide), hn 83 (by decide), hn 33 (by decide), hn 32 (by decide), hn 31 (by decide), hn 30 (by decide)]

private theorem bfly_r1_prep_triple_backward (p : Params) (profile : MachineProfile) (t : Tid)
    (O : Oracle) (steps idx : Nat) (s : MachineState)
    (rIn rCur rShfl pDst rOff rClamp rMask rOther rAcc : Register)
    (x : ℝ) (offVal : BitVec 32)
    (hne_cur : rCur ≠ rIn) (hne_cur_s : rCur ≠ rShfl) (hne_cur_p : rCur ≠ pDst) (hne_cur_o : rCur ≠ rOther)
    (hne_in_s : rIn ≠ rShfl) (hne_in_p : rIn ≠ pDst)
    (hne_shfl_p : rShfl ≠ pDst)
    (hne_off_in : rOff ≠ rIn) (hne_cl_in : rClamp ≠ rIn) (hne_mask_in : rMask ≠ rIn)
    (hs : s.status = .running) (hrun : runF p profile t O idx = s)
    (hcomp : (runF p profile t O steps).status = .exited)
    (hf0 : fixedProgram[s.pc]? = some ⟨none, .scalar (.move (.raw .w32) rIn (.register rCur))⟩)
    (hf1 : fixedProgram[s.pc + 1]? = some ⟨none, .shuffle ⟨.butterfly, rShfl, some pDst, .register rIn, .register rOff, .register rClamp, .register rMask⟩⟩)
    (hf2 : fixedProgram[s.pc + 2]? = some ⟨none, .scalar (.move (.raw .w32) rOther (.register rShfl))⟩)
    (hf3 : fixedProgram[s.pc + 3]? = some ⟨none, .scalar (.realBinary .add .f32 ⟨none, .precise, false, false⟩ rAcc (.register rCur) (.register rOther))⟩)
    (hcur : s.registers rCur = some (.real .f32 x))
    (hoff : s.registers rOff = some (.bits 32 offVal))
    (hcl : s.registers rClamp = some (.bits 32 31))
    (hmem : s.registers rMask = some (.bits 32 (BitVec.ofInt 32 (-1)))) :
    ∃ (outVal : Scalar) (y : ℝ) (s' : MachineState),
      MachineState.real .f32 outVal = .ok y ∧
      runF p profile t O (idx + 4) = s' ∧
      s'.status = .running ∧
      s'.pc = s.pc + 4 ∧ s'.instruction = s.instruction + 4 ∧ s'.query = s.query + 1 ∧
      s'.events = s.events ++ [fShflBflyEvent t (s.instruction + 1) offVal x outVal] ∧
      s'.registers rAcc = some (.real .f32 (x + y)) ∧
      (∀ r, r ≠ rIn → r ≠ rShfl → r ≠ pDst → r ≠ rOther → r ≠ rAcc → s'.registers r = s.registers r) := by
  let tick := MachineState.tick fixedProgram geometry (coord t) profile (memory p) O
  have ht0 := step_mov_b32_real fixedProgram p profile t O s rIn rCur x hs hf0 hcur
  let s0' := s.advance.write rIn (.real .f32 x)
  have hr1 : runF p profile t O (idx + 1) = s0' := by
    change tick (runF p profile t O idx) = s0'; rw [hrun]; exact ht0
  obtain ⟨outVal, y, _, hry, hr4⟩ := runF_bfly_triple_backward p profile t O steps (idx + 1) s0'
    rShfl pDst rIn rOff rClamp rMask rOther rAcc rCur x offVal
    hne_cur_s hne_cur_p hne_cur_o hne_shfl_p
    (by simp [s0', MachineState.write, MachineState.advance, hs])
    hr1 hcomp
    (by simp [s0', MachineState.write, MachineState.advance]; exact hf1)
    (by simp [s0', MachineState.write, MachineState.advance, Nat.add_assoc]; exact hf2)
    (by simp [s0', MachineState.write, MachineState.advance, Nat.add_assoc]; exact hf3)
    (by simp [s0', MachineState.write, PTX.put])
    (by simp [s0', MachineState.write, MachineState.advance, PTX.put, hne_cur, hcur])
    (by simp [s0', MachineState.write, MachineState.advance, PTX.put, hne_off_in, hoff])
    (by simp [s0', MachineState.write, MachineState.advance, PTX.put, hne_cl_in, hcl])
    (by simp [s0', MachineState.write, MachineState.advance, PTX.put, hne_mask_in, hmem])
  let ev := fShflBflyEvent t s0'.instruction offVal x outVal
  let s1 := (({ s0'.advance with query := s0'.query + 1, events := s0'.events ++ [ev] }.write
    rShfl outVal).write pDst (.predicate (shufflePartner .butterfly (thread t).lane ⟨offVal, 31, BitVec.ofInt 32 (-1)⟩).2))
  let s2 := s1.advance.write rOther outVal
  let s3 := s2.advance.write rAcc (.real .f32 (x + y))
  have _ := hne_in_s; have _ := hne_in_p
  refine ⟨outVal, y, s3, hry, hr4, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [s3, s2, s1, s0', MachineState.write, MachineState.advance, hs]
  · simp [s3, s2, s1, s0', MachineState.write, MachineState.advance]
  · simp [s3, s2, s1, s0', MachineState.write, MachineState.advance]
  · simp [s3, s2, s1, s0', MachineState.write, MachineState.advance]
  · simp [s3, s2, s1, s0', MachineState.write, MachineState.advance, ev]
  · simp [s3, MachineState.write, PTX.put]
  · intro r h1 h2 h3 h4 h5
    simp [s3, s2, s1, s0', MachineState.write, MachineState.advance, PTX.put, h1, h2, h3, h4, h5]

private theorem fixed_phase5 (p : Params) (noWrap : ∀ b, p.base b + 256 ≤ 2^64)
    (aligned : ∀ b, p.base b % 4 = 0)
    (disjoint : ∀ a b, a ≠ b → p.base a + 256 ≤ p.base b ∨ p.base b + 256 ≤ p.base a)
    (profile : MachineProfile) (t : Tid) (O : Oracle) (steps idx : Nat) (s64 : MachineState)
    (hcomp : (runF p profile t O steps).status = .exited)
    (hrun : runF p profile t O idx = s64)
    (hs : s64.status = .running) (hpc : s64.pc = 64) (hq : s64.query = 9)
    (h127 : s64.registers 127 = some (.bits 64 (BitVec.ofNat 64 (p.base .in1 + 4 * t.val))))
    (h56 : s64.registers 56 = some (.bits 32 31))
    (h57 : s64.registers 57 = some (.bits 32 16))
    (h58 : s64.registers 58 = some (.bits 32 (BitVec.ofInt 32 (-1))))
    (h61 : s64.registers 61 = some (.bits 32 8))
    (h64r : s64.registers 64 = some (.bits 32 4))
    (h67 : s64.registers 67 = some (.bits 32 2))
    (h70 : s64.registers 70 = some (.bits 32 1)) :
    ∃ (in1Val c0 c1 c2 c3 c4 : ℝ) (c0s c1s c2s c3s c4s : Scalar) (s85 : MachineState),
      MachineState.real .f32 c0s = .ok c0 ∧
      MachineState.real .f32 c1s = .ok c1 ∧
      MachineState.real .f32 c2s = .ok c2 ∧
      MachineState.real .f32 c3s = .ok c3 ∧
      MachineState.real .f32 c4s = .ok c4 ∧
      runF p profile t O (idx + 21) = s85 ∧
      s85.status = .running ∧
      s85.pc = 85 ∧ s85.instruction = s64.instruction + 21 ∧ s85.query = 15 ∧
      s85.events = s64.events ++
        [ fMemLoadEvent t s64.instruction (fixedGlobalAccess p .in1 t (noWrap .in1) in1Val)
        , fShflBflyEvent t (s64.instruction + 2) 16 in1Val c0s
        , fShflBflyEvent t (s64.instruction + 6) 8 (in1Val + c0) c1s
        , fShflBflyEvent t (s64.instruction + 10) 4 ((in1Val + c0) + c1) c2s
        , fShflBflyEvent t (s64.instruction + 14) 2 (((in1Val + c0) + c1) + c2) c3s
        , fShflBflyEvent t (s64.instruction + 18) 1 ((((in1Val + c0) + c1) + c2) + c3) c4s ] ∧
      s85.registers 19 = some (.real .f32 (((((in1Val + c0) + c1) + c2) + c3) + c4)) ∧
      (∀ r, r ∈ [6, 8, 54, 80, 81, 118, 124] → s85.registers r = s64.registers r) := by
  have hp64 := f_mp_reg64 s64 t 127 (BitVec.ofNat 64 (p.base .in1 + 4 * t.val)) h127
  obtain ⟨in1Val, _, hr65⟩ := runF_ld_f32_backward p profile t O steps idx .global (.inr rfl) (by decide)
    36 ⟨.register 127, 0⟩ _ (fun x => fixedGlobalAccess p .in1 t (noWrap .in1) x) s64
    hcomp hrun hs (by rw [hpc]; rfl) hp64 (fun x => global_f32_access p t .in1 noWrap (aligned .in1) disjoint t x)
  let s65 := ({(s64.emitMemory geometry (coord t)
      ⟨.gpuThread (thread t), .load, ⟨.weak, none, .generic⟩, some (fixedGlobalAccess p .in1 t (noWrap .in1) in1Val), none⟩).advance
      with query := s64.query + 1}).write 36 (.real .f32 in1Val)
  obtain ⟨c0s, c0, s69, hc0, hr69, hs69, pc69, i69, q69, e69, r38, f69⟩ :=
    bfly_r1_prep_triple_backward p profile t O steps (idx + 1) s65 87 36 89 10 57 56 58 37 38 in1Val 16
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
      (by simp [s65, MachineState.write, MachineState.advance, MachineState.emitMemory, hs])
      hr65 hcomp
      (by simp [s65, MachineState.write, MachineState.advance, MachineState.emitMemory, hpc]; rfl)
      (by simp [s65, MachineState.write, MachineState.advance, MachineState.emitMemory, hpc]; rfl)
      (by simp [s65, MachineState.write, MachineState.advance, MachineState.emitMemory, hpc]; rfl)
      (by simp [s65, MachineState.write, MachineState.advance, MachineState.emitMemory, hpc]; rfl)
      (by simp [s65, MachineState.write, PTX.put])
      (by simp [s65, MachineState.write, MachineState.advance, MachineState.emitMemory, PTX.put, h57])
      (by simp [s65, MachineState.write, MachineState.advance, MachineState.emitMemory, PTX.put, h56])
      (by simp [s65, MachineState.write, MachineState.advance, MachineState.emitMemory, PTX.put, h58])
  have hpc69 : s69.pc = 69 := by simp [pc69, s65, MachineState.write, MachineState.advance, MachineState.emitMemory, hpc]
  obtain ⟨c1s, c1, s73, hc1, hr73, hs73, pc73, i73, q73, e73, r40, f73⟩ :=
    bfly_r1_prep_triple_backward p profile t O steps (idx + 5) s69 90 38 92 11 61 56 58 39 40 (in1Val + c0) 8
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
      hs69 hr69 hcomp
      (by rw [hpc69]; rfl) (by rw [hpc69]; rfl) (by rw [hpc69]; rfl) (by rw [hpc69]; rfl) r38
      (by rw [f69 61 (by decide) (by decide) (by decide) (by decide) (by decide)]; simp [s65, MachineState.write, MachineState.advance, MachineState.emitMemory, PTX.put, h61])
      (by rw [f69 56 (by decide) (by decide) (by decide) (by decide) (by decide)]; simp [s65, MachineState.write, MachineState.advance, MachineState.emitMemory, PTX.put, h56])
      (by rw [f69 58 (by decide) (by decide) (by decide) (by decide) (by decide)]; simp [s65, MachineState.write, MachineState.advance, MachineState.emitMemory, PTX.put, h58])
  have hpc73 : s73.pc = 73 := by omega
  obtain ⟨c2s, c2, s77, hc2, hr77, hs77, pc77, i77, q77, e77, r42, f77⟩ :=
    bfly_r1_prep_triple_backward p profile t O steps (idx + 9) s73 93 40 94 12 64 56 58 41 42 ((in1Val + c0) + c1) 4
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
      hs73 hr73 hcomp
      (by rw [hpc73]; rfl) (by rw [hpc73]; rfl) (by rw [hpc73]; rfl) (by rw [hpc73]; rfl) r40
      (by rw [f73 64 (by decide) (by decide) (by decide) (by decide) (by decide),
              f69 64 (by decide) (by decide) (by decide) (by decide) (by decide)]; simp [s65, MachineState.write, MachineState.advance, MachineState.emitMemory, PTX.put, h64r])
      (by rw [f73 56 (by decide) (by decide) (by decide) (by decide) (by decide),
              f69 56 (by decide) (by decide) (by decide) (by decide) (by decide)]; simp [s65, MachineState.write, MachineState.advance, MachineState.emitMemory, PTX.put, h56])
      (by rw [f73 58 (by decide) (by decide) (by decide) (by decide) (by decide),
              f69 58 (by decide) (by decide) (by decide) (by decide) (by decide)]; simp [s65, MachineState.write, MachineState.advance, MachineState.emitMemory, PTX.put, h58])
  have hpc77 : s77.pc = 77 := by omega
  obtain ⟨c3s, c3, s81, hc3, hr81, hs81, pc81, i81, q81, e81, r44, f81⟩ :=
    bfly_r1_prep_triple_backward p profile t O steps (idx + 13) s77 95 42 97 13 67 56 58 43 44 (((in1Val + c0) + c1) + c2) 2
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
      hs77 hr77 hcomp
      (by rw [hpc77]; rfl) (by rw [hpc77]; rfl) (by rw [hpc77]; rfl) (by rw [hpc77]; rfl) r42
      (by rw [f77 67 (by decide) (by decide) (by decide) (by decide) (by decide),
              f73 67 (by decide) (by decide) (by decide) (by decide) (by decide),
              f69 67 (by decide) (by decide) (by decide) (by decide) (by decide)]; simp [s65, MachineState.write, MachineState.advance, MachineState.emitMemory, PTX.put, h67])
      (by rw [f77 56 (by decide) (by decide) (by decide) (by decide) (by decide),
              f73 56 (by decide) (by decide) (by decide) (by decide) (by decide),
              f69 56 (by decide) (by decide) (by decide) (by decide) (by decide)]; simp [s65, MachineState.write, MachineState.advance, MachineState.emitMemory, PTX.put, h56])
      (by rw [f77 58 (by decide) (by decide) (by decide) (by decide) (by decide),
              f73 58 (by decide) (by decide) (by decide) (by decide) (by decide),
              f69 58 (by decide) (by decide) (by decide) (by decide) (by decide)]; simp [s65, MachineState.write, MachineState.advance, MachineState.emitMemory, PTX.put, h58])
  have hpc81 : s81.pc = 81 := by omega
  obtain ⟨c4s, c4, s85, hc4, hr85, hs85, pc85, i85, q85, e85, r19, f85⟩ :=
    bfly_r1_prep_triple_backward p profile t O steps (idx + 17) s81 98 44 99 14 70 56 58 45 19 ((((in1Val + c0) + c1) + c2) + c3) 1
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
      hs81 hr81 hcomp
      (by rw [hpc81]; rfl) (by rw [hpc81]; rfl) (by rw [hpc81]; rfl) (by rw [hpc81]; rfl) r44
      (by rw [f81 70 (by decide) (by decide) (by decide) (by decide) (by decide),
              f77 70 (by decide) (by decide) (by decide) (by decide) (by decide),
              f73 70 (by decide) (by decide) (by decide) (by decide) (by decide),
              f69 70 (by decide) (by decide) (by decide) (by decide) (by decide)]; simp [s65, MachineState.write, MachineState.advance, MachineState.emitMemory, PTX.put, h70])
      (by rw [f81 56 (by decide) (by decide) (by decide) (by decide) (by decide),
              f77 56 (by decide) (by decide) (by decide) (by decide) (by decide),
              f73 56 (by decide) (by decide) (by decide) (by decide) (by decide),
              f69 56 (by decide) (by decide) (by decide) (by decide) (by decide)]; simp [s65, MachineState.write, MachineState.advance, MachineState.emitMemory, PTX.put, h56])
      (by rw [f81 58 (by decide) (by decide) (by decide) (by decide) (by decide),
              f77 58 (by decide) (by decide) (by decide) (by decide) (by decide),
              f73 58 (by decide) (by decide) (by decide) (by decide) (by decide),
              f69 58 (by decide) (by decide) (by decide) (by decide) (by decide)]; simp [s65, MachineState.write, MachineState.advance, MachineState.emitMemory, PTX.put, h58])
  refine ⟨in1Val, c0, c1, c2, c3, c4, c0s, c1s, c2s, c3s, c4s, s85, hc0, hc1, hc2, hc3, hc4, hr85, hs85,
    by omega, ?_, ?_, ?_, r19, ?_⟩
  · simp [i85, i81, i77, i73, i69, s65, MachineState.write, MachineState.advance, MachineState.emitMemory]
  · simp [q85, q81, q77, q73, q69, s65, MachineState.write, MachineState.advance, MachineState.emitMemory, hq]
  · simp [e85, e81, e77, e73, e69, i81, i77, i73, i69, s65, MachineState.write, MachineState.advance, MachineState.emitMemory,
      fMemLoadEvent, thread, List.append_assoc]
  · intro r hr
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hr
    have hn : ∀ x ∈ ([98, 99, 14, 45, 19, 95, 97, 13, 43, 44, 93, 94, 12, 41, 42,
        90, 92, 11, 39, 40, 87, 89, 10, 37, 38, 36] : List Register), r ≠ x := by
      rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    rw [f85 r (hn 98 (by decide)) (hn 99 (by decide)) (hn 14 (by decide)) (hn 45 (by decide)) (hn 19 (by decide)),
        f81 r (hn 95 (by decide)) (hn 97 (by decide)) (hn 13 (by decide)) (hn 43 (by decide)) (hn 44 (by decide)),
        f77 r (hn 93 (by decide)) (hn 94 (by decide)) (hn 12 (by decide)) (hn 41 (by decide)) (hn 42 (by decide)),
        f73 r (hn 90 (by decide)) (hn 92 (by decide)) (hn 11 (by decide)) (hn 39 (by decide)) (hn 40 (by decide)),
        f69 r (hn 87 (by decide)) (hn 89 (by decide)) (hn 10 (by decide)) (hn 37 (by decide)) (hn 38 (by decide))]
    simp [s65, MachineState.write, MachineState.advance, MachineState.emitMemory, PTX.put, hn 36 (by decide)]

private theorem fixed_phase6 (p : Params) (noWrap : ∀ b, p.base b + 256 ≤ 2^64)
    (aligned : ∀ b, p.base b % 4 = 0)
    (disjoint : ∀ a b, a ≠ b → p.base a + 256 ≤ p.base b ∨ p.base b + 256 ≤ p.base a)
    (profile : MachineProfile) (t : Tid) (O : Oracle) (steps idx : Nat) (warpSum1 : ℝ)
    (s85 : MachineState)
    (hcomp : (runF p profile t O steps).status = .exited)
    (hrun : runF p profile t O idx = s85)
    (hs : s85.status = .running) (hpc : s85.pc = 85) (hq : s85.query = 15)
    (h6 : s85.registers 6 = some (.predicate (!isWarpLeaderF t)))
    (h8 : s85.registers 8 = some (.predicate (isWarpLeaderF t)))
    (h54 : s85.registers 54 = some (.bits 32 (BitVec.ofNat 32 t.val)))
    (h80 : s85.registers 80 = some (.bits 32 64))
    (h81 : s85.registers 81 = some (.bits 32 0))
    (h19 : s85.registers 19 = some (.real .f32 warpSum1))
    (h118 : s85.registers 118 = some (.bits 64 (parameterPointer p 3)))
    (h124 : s85.registers 124 = some (.bits 64 (BitVec.ofNat 64 (4 * t.val)))) :
    let d := if isWarpLeaderF t then 5 else 0
    ∃ (s1_1 s1_0 sh1_out : ℝ) (sh1_outS : Scalar) (sEnd : MachineState),
      MachineState.real .f32 sh1_outS = .ok sh1_out ∧
      runF p profile t O (idx + 18 + d) = sEnd ∧
      (runF p profile t O (idx + 17 + d)).status = .running ∧
      sEnd.status = .exited ∧
      sEnd.events = s85.events ++
        (if isWarpLeaderF t then
          [fMemStoreEvent t (s85.instruction + 5) (fixedSharedAccess (if t.val < 32 then 0 else 4) (by split_ifs <;> omega) warpSum1)]
         else []) ++
        [ fBarArriveEvent t (s85.instruction + 2 + d)
        , fBarReturnEvent t (s85.instruction + 2 + d)
        , fMemLoadEvent t (s85.instruction + 3 + d) (fixedSharedAccess 4 (by decide) s1_1)
        , fMemLoadEvent t (s85.instruction + 4 + d) (fixedSharedAccess 0 (by decide) s1_0)
        , fShflIdxEvent t (s85.instruction + 10 + d) (if isWarpLeaderF t then s1_0 + s1_1 else s1_0) sh1_outS
        , fBarArriveEvent t (s85.instruction + 12 + d)
        , fBarReturnEvent t (s85.instruction + 12 + d)
        , fMemStoreEvent t (s85.instruction + 16 + d) (fixedGlobalAccess p .out1 t (noWrap .out1) sh1_out)
        , fExitEvent t (s85.instruction + 17 + d) ] := by
  let tick := MachineState.tick fixedProgram geometry (coord t) profile (memory p) O
  have ht85 := step_bra_pred fixedProgram p profile t O s85 6 91 (!isWarpLeaderF t) hs (by rw [hpc]; rfl) h6
  have postStep : ∀ (idxMid : Nat) (sMid : MachineState),
      runF p profile t O idxMid = sMid →
      sMid.status = .running → sMid.pc = 91 → sMid.query = 15 →
      sMid.registers 8 = some (.predicate (isWarpLeaderF t)) →
      sMid.registers 80 = some (.bits 32 64) →
      sMid.registers 81 = some (.bits 32 0) →
      sMid.registers 118 = some (.bits 64 (parameterPointer p 3)) →
      sMid.registers 124 = some (.bits 64 (BitVec.ofNat 64 (4 * t.val))) →
      ∃ (s1_1 s1_0 sh1_out : ℝ) (sh1_outS : Scalar) (sEnd : MachineState),
        MachineState.real .f32 sh1_outS = .ok sh1_out ∧
        runF p profile t O (idxMid + 17) = sEnd ∧
        (runF p profile t O (idxMid + 16)).status = .running ∧
        sEnd.status = .exited ∧
        sEnd.events = sMid.events ++
          [ fBarArriveEvent t (sMid.instruction + 1)
          , fBarReturnEvent t (sMid.instruction + 1)
          , fMemLoadEvent t (sMid.instruction + 2) (fixedSharedAccess 4 (by decide) s1_1)
          , fMemLoadEvent t (sMid.instruction + 3) (fixedSharedAccess 0 (by decide) s1_0)
          , fShflIdxEvent t (sMid.instruction + 9) (if isWarpLeaderF t then s1_0 + s1_1 else s1_0) sh1_outS
          , fBarArriveEvent t (sMid.instruction + 11)
          , fBarReturnEvent t (sMid.instruction + 11)
          , fMemStoreEvent t (sMid.instruction + 15) (fixedGlobalAccess p .out1 t (noWrap .out1) sh1_out)
          , fExitEvent t (sMid.instruction + 16) ] := by
    intro idxMid sMid hrMid hsMid pcMid qMid m8 m80 m81 m118 m124
    have ht91 := step_mov_u32_imm fixedProgram p profile t O sMid 107 1 hsMid (by rw [pcMid]; rfl)
    let s92 := sMid.advance.write 107 (.bits 32 1)
    have ht92 := step_bar_sync fixedProgram p profile t O s92 107 80
      (by simp [s92, MachineState.write, MachineState.advance, hsMid])
      (by simp [s92, MachineState.write, MachineState.advance, pcMid]; rfl)
      (by simp [s92, MachineState.write, PTX.put])
      (by simp [s92, MachineState.write, MachineState.advance, PTX.put, m80])
    let s93 := (s92.emitKinds geometry (coord t) [.barrierArrive ⟨1, some 64, true⟩, .barrierReturn ⟨1, some 64, true⟩]).advance
    have hr93 : runF p profile t O (idxMid + 2) = s93 := by
      change tick (tick (runF p profile t O idxMid)) = s93; dsimp only [tick]; rw [hrMid, ht91, ht92]
    obtain ⟨s1_1, _, hr94⟩ := runF_ld_f32_backward p profile t O steps (idxMid + 2) .sharedCTA (.inl rfl) (by decide)
      46 ⟨.immediate (.bits 32 0), 4⟩ 4 (fun x => fixedSharedAccess 4 (by decide) x) s93
      hcomp hr93
      (by simp [s93, s92, MachineState.emitKinds, MachineState.write, MachineState.advance, hsMid])
      (by simp [s93, s92, MachineState.emitKinds, MachineState.write, MachineState.advance, pcMid]; rfl)
      (f_mp_imm32_off s93 t 4)
      (fun x => shared_store_f32_access p t 4 (by decide) (by decide) x)
    let s94 := ({(s93.emitMemory geometry (coord t)
        ⟨.gpuThread (thread t), .load, ⟨.weak, none, .generic⟩, some (fixedSharedAccess 4 (by decide) s1_1), none⟩).advance
        with query := s93.query + 1}).write 46 (.real .f32 s1_1)
    obtain ⟨s1_0, _, hr95⟩ := runF_ld_f32_backward p profile t O steps (idxMid + 3) .sharedCTA (.inl rfl) (by decide)
      47 ⟨.immediate (.bits 32 0), 0⟩ 0 (fun x => fixedSharedAccess 0 (by decide) x) s94
      hcomp hr94
      (by simp [s94, s93, s92, MachineState.emitKinds, MachineState.write, MachineState.advance, MachineState.emitMemory, hsMid])
      (by simp [s94, s93, s92, MachineState.emitKinds, MachineState.write, MachineState.advance, MachineState.emitMemory, pcMid]; rfl)
      (f_mp_imm32_off s94 t 0)
      (fun x => shared_store_f32_access p t 0 (by decide) (by decide) x)
    let s95 := ({(s94.emitMemory geometry (coord t)
        ⟨.gpuThread (thread t), .load, ⟨.weak, none, .generic⟩, some (fixedSharedAccess 0 (by decide) s1_0), none⟩).advance
        with query := s94.query + 1}).write 47 (.real .f32 s1_0)
    have ht95 := step_add_f32 fixedProgram p profile t O s95 48 47 46 s1_0 s1_1
      (by simp [s95, s94, s93, s92, MachineState.emitKinds, MachineState.write, MachineState.advance, MachineState.emitMemory, hsMid])
      (by simp [s95, s94, s93, s92, MachineState.emitKinds, MachineState.write, MachineState.advance, MachineState.emitMemory, pcMid]; rfl)
      (by simp [s95, MachineState.write, PTX.put])
      (by simp [s95, s94, MachineState.write, MachineState.advance, MachineState.emitMemory, PTX.put])
    let s96 := s95.advance.write 48 (.real .f32 (s1_0 + s1_1))
    have ht96 := step_selp_f32 fixedProgram p profile t O s96 49 48 47 8 (s1_0 + s1_1) s1_0 (isWarpLeaderF t)
      (by simp [s96, s95, s94, s93, s92, MachineState.emitKinds, MachineState.write, MachineState.advance, MachineState.emitMemory, hsMid])
      (by simp [s96, s95, s94, s93, s92, MachineState.emitKinds, MachineState.write, MachineState.advance, MachineState.emitMemory, pcMid]; rfl)
      (by simp [s96, MachineState.write, PTX.put])
      (by simp [s96, s95, MachineState.write, MachineState.advance, PTX.put])
      (by simp [s96, s95, s94, s93, s92, MachineState.emitKinds, MachineState.write, MachineState.advance, MachineState.emitMemory, PTX.put, m8])
    let sh1_in := if isWarpLeaderF t then s1_0 + s1_1 else s1_0
    let s97 := s96.advance.write 49 (.real .f32 sh1_in)
    have ht97 := step_mov_b32_real fixedProgram p profile t O s97 110 49 sh1_in
      (by simp [s97, s96, s95, s94, s93, s92, MachineState.emitKinds, MachineState.write, MachineState.advance, MachineState.emitMemory, hsMid])
      (by simp [s97, s96, s95, s94, s93, s92, MachineState.emitKinds, MachineState.write, MachineState.advance, MachineState.emitMemory, pcMid]; rfl)
      (by simp [s97, MachineState.write, PTX.put])
    let s98 := s97.advance.write 110 (.real .f32 sh1_in)
    have ht98 := step_mov_u32_imm fixedProgram p profile t O s98 111 31
      (by simp [s98, s97, s96, s95, s94, s93, s92, MachineState.emitKinds, MachineState.write, MachineState.advance, MachineState.emitMemory, hsMid])
      (by simp [s98, s97, s96, s95, s94, s93, s92, MachineState.emitKinds, MachineState.write, MachineState.advance, MachineState.emitMemory, pcMid]; rfl)
    let s99 := s98.advance.write 111 (.bits 32 31)
    have ht99 := step_mov_u32_imm fixedProgram p profile t O s99 112 (BitVec.ofInt 32 (-1))
      (by simp [s99, s98, s97, s96, s95, s94, s93, s92, MachineState.emitKinds, MachineState.write, MachineState.advance, MachineState.emitMemory, hsMid])
      (by simp [s99, s98, s97, s96, s95, s94, s93, s92, MachineState.emitKinds, MachineState.write, MachineState.advance, MachineState.emitMemory, pcMid]; rfl)
    let s100 := s99.advance.write 112 (.bits 32 (BitVec.ofInt 32 (-1)))
    have hr100 : runF p profile t O (idxMid + 9) = s100 := by
      have h9 : idxMid + 9 = (idxMid + 4) + 5 := by omega
      rw [h9, runF_split, hr95]
      change tick (tick (tick (tick (tick s95)))) = s100; dsimp only [tick]; rw [ht95, ht96, ht97, ht98, ht99]
    obtain ⟨sh1_outS, sh1_out, _, hsh1_ok, hr104⟩ := runF_shfl_idx_bar_add_backward p profile t O steps (idxMid + 9) s100
      113 16 110 81 111 112 50 107 80 51 sh1_in (by decide)
      (by simp [s100, s99, s98, s97, s96, s95, s94, s93, s92, MachineState.emitKinds, MachineState.write, MachineState.advance, MachineState.emitMemory, hsMid])
      hr100 hcomp
      (by simp [s100, s99, s98, s97, s96, s95, s94, s93, s92, MachineState.emitKinds, MachineState.write, MachineState.advance, MachineState.emitMemory, pcMid]; rfl)
      (by simp [s100, s99, s98, s97, s96, s95, s94, s93, s92, MachineState.emitKinds, MachineState.write, MachineState.advance, MachineState.emitMemory, pcMid]; rfl)
      (by simp [s100, s99, s98, s97, s96, s95, s94, s93, s92, MachineState.emitKinds, MachineState.write, MachineState.advance, MachineState.emitMemory, pcMid]; rfl)
      (by simp [s100, s99, s98, s97, s96, s95, s94, s93, s92, MachineState.emitKinds, MachineState.write, MachineState.advance, MachineState.emitMemory, pcMid]; rfl)
      (by decide)
      (by simp [s100, s99, s98, MachineState.write, MachineState.advance, PTX.put])
      (by simp [s100, s99, s98, s97, s96, s95, s94, s93, s92, MachineState.emitKinds, MachineState.write, MachineState.advance, MachineState.emitMemory, PTX.put, m81])
      (by simp [s100, s99, MachineState.write, MachineState.advance, PTX.put])
      (by simp [s100, MachineState.write, PTX.put])
      (by simp [s100, s99, s98, s97, s96, s95, s94, s93, s92, MachineState.emitKinds, MachineState.write, MachineState.advance, MachineState.emitMemory, PTX.put])
      (by simp [s100, s99, s98, s97, s96, s95, s94, s93, s92, MachineState.emitKinds, MachineState.write, MachineState.advance, MachineState.emitMemory, PTX.put, m80])
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    let s104 := ((((({ (s100.advance) with query := s100.query + 1, events := s100.events ++ [fShflIdxEvent t s100.instruction sh1_in sh1_outS] }.write 113 sh1_outS).write 16 (.predicate (shufflePartner .index (thread t).lane ⟨0, 31, BitVec.ofInt 32 (-1)⟩).2)).advance.write 50 sh1_outS).emitKinds geometry (coord t) [.barrierArrive ⟨1, some 64, true⟩, .barrierReturn ⟨1, some 64, true⟩]).advance.advance.write 51 (.real .f32 sh1_out))
    have ht104 := step_cvta_global fixedProgram p profile t O s104 128 118 (parameterPointer p 3)
      (by simp [s104, s100, s99, s98, s97, s96, s95, s94, s93, s92, MachineState.emitKinds, MachineState.write, MachineState.advance, MachineState.emitMemory, hsMid])
      (by simp [s104, s100, s99, s98, s97, s96, s95, s94, s93, s92, MachineState.emitKinds, MachineState.write, MachineState.advance, MachineState.emitMemory, pcMid]; rfl)
      (by simp [s104, s100, s99, s98, s97, s96, s95, s94, s93, s92, MachineState.emitKinds, MachineState.write, MachineState.advance, MachineState.emitMemory, PTX.put, m118])
    let s105 := s104.advance.write 128 (.bits 64 (parameterPointer p 3))
    have ht105 := step_add_u64 fixedProgram p profile t O s105 130 128 124 (parameterPointer p 3) (BitVec.ofNat 64 (4 * t.val))
      (by simp [s105, s104, s100, s99, s98, s97, s96, s95, s94, s93, s92, MachineState.emitKinds, MachineState.write, MachineState.advance, MachineState.emitMemory, hsMid])
      (by simp [s105, s104, s100, s99, s98, s97, s96, s95, s94, s93, s92, MachineState.emitKinds, MachineState.write, MachineState.advance, MachineState.emitMemory, pcMid]; rfl)
      (by simp [s105, MachineState.write, PTX.put])
      (by simp [s105, s104, s100, s99, s98, s97, s96, s95, s94, s93, s92, MachineState.emitKinds, MachineState.write, MachineState.advance, MachineState.emitMemory, PTX.put, m124])
    rw [f_tid_ptr_add 3 p .out1 rfl (noWrap .out1) t] at ht105
    let s106 := s105.advance.write 130 (.bits 64 (BitVec.ofNat 64 (p.base .out1 + 4 * t.val)))
    have hp106 := f_mp_reg64 s106 t 130 (BitVec.ofNat 64 (p.base .out1 + 4 * t.val)) (by simp [s106, MachineState.write, PTX.put])
    have ha106 := global_f32_access p t .out1 noWrap (aligned .out1) disjoint t sh1_out
    let acc106 := fixedGlobalAccess p .out1 t (noWrap .out1) sh1_out
    have ht106 := step_st_f32 (O := O) fixedProgram p profile t .global (.inr rfl) s106 (.register 51) ⟨.register 130, 0⟩ _ sh1_out acc106
      (by simp [s106, s105, s104, s100, s99, s98, s97, s96, s95, s94, s93, s92, MachineState.emitKinds, MachineState.write, MachineState.advance, MachineState.emitMemory, hsMid])
      (by simp [s106, s105, s104, s100, s99, s98, s97, s96, s95, s94, s93, s92, MachineState.emitKinds, MachineState.write, MachineState.advance, MachineState.emitMemory, pcMid]; rfl)
      hp106
      (by simp [MachineState.operand, s106, s105, s104, MachineState.write, MachineState.advance, PTX.put])
      ha106 rfl (f_check_entry_param_global p t acc106.footprint rfl)
    let s107 := (s106.emitMemory geometry (coord t)
        ⟨.gpuThread (thread t), .store, ⟨.weak, none, .generic⟩, none, some acc106⟩).advance
    have ht107 := step_exit fixedProgram p profile t O s107
      (by simp [s107, s106, s105, s104, s100, s99, s98, s97, s96, s95, s94, s93, s92, MachineState.emitKinds, MachineState.write, MachineState.advance, MachineState.emitMemory, hsMid])
      (by simp [s107, s106, s105, s104, s100, s99, s98, s97, s96, s95, s94, s93, s92, MachineState.emitKinds, MachineState.write, MachineState.advance, MachineState.emitMemory, pcMid]; rfl)
    let sEnd := { s107.advance with status := .exited, events := s107.events ++ [fExitEvent t s107.instruction] }
    have hr107 : runF p profile t O (idxMid + 16) = s107 := by
      have h16 : idxMid + 16 = (idxMid + 9 + 4) + 3 := by omega
      rw [h16, runF_split, show idxMid + 9 + 4 = idxMid + 13 from by omega,
        show idxMid + 13 = (idxMid + 9) + 4 from by omega, hr104]
      change tick (tick (tick s104)) = s107; dsimp only [tick]; rw [ht104, ht105, ht106]
    have hs107 : (runF p profile t O (idxMid + 16)).status = .running := by
      rw [hr107]; simp [s107, s106, s105, s104, s100, s99, s98, s97, s96, s95, s94, s93, s92,
        MachineState.emitKinds, MachineState.write, MachineState.advance, MachineState.emitMemory, hsMid]
    refine ⟨s1_1, s1_0, sh1_out, sh1_outS, sEnd, hsh1_ok, ?_, hs107, rfl, ?_⟩
    · have h17 : idxMid + 17 = (idxMid + 16) + 1 := by omega
      rw [h17, runF_split, hr107]; exact ht107
    · simp [sEnd, s107, s106, s105, s104, s100, s99, s98, s97, s96, s95, s94, s93, s92,
        MachineState.emitKinds, MachineState.write, MachineState.advance, MachineState.emitMemory,
        fBarArriveEvent, fBarReturnEvent, fMemLoadEvent, fShflIdxEvent, fMemStoreEvent, fExitEvent,
        sh1_in, acc106, thread, List.append_assoc]
  by_cases hl : isWarpLeaderF t = true
  · simp only [hl, Bool.not_true, Bool.false_eq_true, ite_false, ite_true] at ht85 ⊢
    let s86 := s85.advance
    have ht86 := step_shr_u32_imm fixedProgram p profile t O s86 101 54 (BitVec.ofNat 32 t.val) 3
      (by simp [s86, MachineState.advance, hs])
      (by simp [s86, MachineState.advance, hpc]; rfl)
      (by simp [s86, MachineState.advance, h54])
    let s87 := s86.advance.write 101 (.bits 32 (integerShift false false (BitVec.ofNat 32 t.val) 3))
    have ht87 := step_and_b32_imm fixedProgram p profile t O s87 102 101
      (integerShift false false (BitVec.ofNat 32 t.val) 3) 536870908
      (by simp [s87, s86, MachineState.write, MachineState.advance, hs])
      (by simp [s87, s86, MachineState.write, MachineState.advance, hpc]; rfl)
      (by simp [s87, MachineState.write, PTX.put])
    let s88 := s87.advance.write 102 (.bits 32 ((integerShift false false (BitVec.ofNat 32 t.val) 3) &&& 536870908))
    have ht88 := step_mov_u32_imm fixedProgram p profile t O s88 103 0
      (by simp [s88, s87, s86, MachineState.write, MachineState.advance, hs])
      (by simp [s88, s87, s86, MachineState.write, MachineState.advance, hpc]; rfl)
    let s89 := s88.advance.write 103 (.bits 32 0)
    have ht89 := step_add_u32 fixedProgram p profile t O s89 104 103 102
      0 ((integerShift false false (BitVec.ofNat 32 t.val) 3) &&& 536870908)
      (by simp [s89, s88, s87, s86, MachineState.write, MachineState.advance, hs])
      (by simp [s89, s88, s87, s86, MachineState.write, MachineState.advance, hpc]; rfl)
      (by simp [s89, MachineState.write, PTX.put])
      (by simp [s89, s88, MachineState.write, MachineState.advance, PTX.put])
    let s90 := s89.advance.write 104 (.bits 32 (0 + ((integerShift false false (BitVec.ofNat 32 t.val) 3) &&& 536870908)))
    have hp90 : s90.memoryPointer geometry (coord t) ⟨.register 104, 0⟩ =
        .ok (BitVec.ofNat 64 (if t.val < 32 then 0 else 4)) := by
      rw [f_mp_reg32_zero s90 t 104 (0 + ((integerShift false false (BitVec.ofNat 32 t.val) 3) &&& 536870908))
        (by simp [s90, MachineState.write, PTX.put])]
      exact congrArg Except.ok (f_leader_shared_offset t hl)
    have ha90 := shared_store_f32_access p t (if t.val < 32 then 0 else 4) (by split_ifs <;> omega) (by split_ifs <;> decide) warpSum1
    let acc90 := fixedSharedAccess (if t.val < 32 then 0 else 4) (by split_ifs <;> omega) warpSum1
    have ht90 := step_st_f32 (O := O) fixedProgram p profile t .sharedCTA (.inl rfl) s90 (.register 19) ⟨.register 104, 0⟩ _ warpSum1 acc90
      (by simp [s90, s89, s88, s87, s86, MachineState.write, MachineState.advance, hs])
      (by simp [s90, s89, s88, s87, s86, MachineState.write, MachineState.advance, hpc]; rfl) hp90
      (by simp [MachineState.operand, s90, s89, s88, s87, s86, MachineState.write, MachineState.advance, PTX.put, h19])
      ha90 rfl (f_check_entry_param_shared p t acc90.footprint rfl)
    let s91 := (s90.emitMemory geometry (coord t)
        ⟨.gpuThread (thread t), .store, ⟨.weak, none, .generic⟩, none, some acc90⟩).advance
    have hr91 : runF p profile t O (idx + 6) = s91 := by
      change tick (tick (tick (tick (tick (tick (runF p profile t O idx)))))) = s91
      dsimp only [tick]; rw [hrun, ht85, ht86, ht87, ht88, ht89, ht90]
    obtain ⟨s1_1, s1_0, sh1_out, sh1_outS, sEnd, hsh1, hrEnd, hs107, hsEnd, heEnd⟩ :=
      postStep (idx + 6) s91 hr91
        (by simp [s91, s90, s89, s88, s87, s86, MachineState.write, MachineState.advance, MachineState.emitMemory, hs])
        (by simp [s91, s90, s89, s88, s87, s86, MachineState.write, MachineState.advance, MachineState.emitMemory, hpc])
        (by simp [s91, s90, s89, s88, s87, s86, MachineState.write, MachineState.advance, MachineState.emitMemory, hq])
        (by simp [s91, s90, s89, s88, s87, s86, MachineState.write, MachineState.advance, MachineState.emitMemory, PTX.put, h8])
        (by simp [s91, s90, s89, s88, s87, s86, MachineState.write, MachineState.advance, MachineState.emitMemory, PTX.put, h80])
        (by simp [s91, s90, s89, s88, s87, s86, MachineState.write, MachineState.advance, MachineState.emitMemory, PTX.put, h81])
        (by simp [s91, s90, s89, s88, s87, s86, MachineState.write, MachineState.advance, MachineState.emitMemory, PTX.put, h118])
        (by simp [s91, s90, s89, s88, s87, s86, MachineState.write, MachineState.advance, MachineState.emitMemory, PTX.put, h124])
    refine ⟨s1_1, s1_0, sh1_out, sh1_outS, sEnd, hsh1, by simpa [Nat.add_assoc] using hrEnd,
      by simpa [Nat.add_assoc] using hs107, hsEnd, ?_⟩
    simp [heEnd, s91, s90, s89, s88, s87, s86, MachineState.write, MachineState.advance, MachineState.emitMemory,
      hl, fMemStoreEvent, acc90, thread, List.append_assoc, Nat.add_assoc]
  · have hfl : isWarpLeaderF t = false := Bool.eq_false_iff.mpr hl
    simp only [hfl, Bool.not_false, Bool.false_eq_true, ite_false, ite_true, Nat.add_zero] at ht85 ⊢
    let s91 := { s85 with pc := 91, instruction := s85.instruction + 1 }
    have hr91 : runF p profile t O (idx + 1) = s91 := by
      change tick (runF p profile t O idx) = s91; rw [hrun]; exact ht85
    obtain ⟨s1_1, s1_0, sh1_out, sh1_outS, sEnd, hsh1, hrEnd, hs107, hsEnd, heEnd⟩ :=
      postStep (idx + 1) s91 hr91
        (by simp [s91, hs])
        (by simp [s91])
        (by simp [s91, hq])
        (by simp [s91, h8])
        (by simp [s91, h80])
        (by simp [s91, h81])
        (by simp [s91, h118])
        (by simp [s91, h124])
    refine ⟨s1_1, s1_0, sh1_out, sh1_outS, sEnd, hsh1, by simpa [Nat.add_assoc] using hrEnd,
      by simpa [Nat.add_assoc] using hs107, hsEnd, ?_⟩
    simp [heEnd, s91, hfl, List.append_assoc, Nat.add_assoc]

-- ============================================================================
-- 3. Complete Per-Thread Trace Structure
-- ============================================================================

structure FixedThreadData (p : Params) (noWrap : ∀ b, p.base b + 256 ≤ 2^64) (t : Tid) where
  in0Val : ℝ
  in1Val : ℝ
  b0s : Scalar
  b1s : Scalar
  b2s : Scalar
  b3s : Scalar
  b4s : Scalar
  b0 : ℝ
  b1 : ℝ
  b2 : ℝ
  b3 : ℝ
  b4 : ℝ
  hb0 : MachineState.real .f32 b0s = .ok b0
  hb1 : MachineState.real .f32 b1s = .ok b1
  hb2 : MachineState.real .f32 b2s = .ok b2
  hb3 : MachineState.real .f32 b3s = .ok b3
  hb4 : MachineState.real .f32 b4s = .ok b4
  s0_1 : ℝ
  s0_0 : ℝ
  sh0_out : ℝ
  sh0_outS : Scalar
  hsh0 : MachineState.real .f32 sh0_outS = .ok sh0_out
  c0s : Scalar
  c1s : Scalar
  c2s : Scalar
  c3s : Scalar
  c4s : Scalar
  c0 : ℝ
  c1 : ℝ
  c2 : ℝ
  c3 : ℝ
  c4 : ℝ
  hc0 : MachineState.real .f32 c0s = .ok c0
  hc1 : MachineState.real .f32 c1s = .ok c1
  hc2 : MachineState.real .f32 c2s = .ok c2
  hc3 : MachineState.real .f32 c3s = .ok c3
  hc4 : MachineState.real .f32 c4s = .ok c4
  s1_1 : ℝ
  s1_0 : ℝ
  sh1_out : ℝ
  sh1_outS : Scalar
  hsh1 : MachineState.real .f32 sh1_outS = .ok sh1_out

def FixedThreadData.warpSum0 {p : Params} {noWrap : ∀ b, p.base b + 256 ≤ 2^64} {t : Tid}
    (d : FixedThreadData p noWrap t) : ℝ :=
  ((((d.in0Val + d.b0) + d.b1) + d.b2) + d.b3) + d.b4

def FixedThreadData.warpSum1 {p : Params} {noWrap : ∀ b, p.base b + 256 ≤ 2^64} {t : Tid}
    (d : FixedThreadData p noWrap t) : ℝ :=
  ((((d.in1Val + d.c0) + d.c1) + d.c2) + d.c3) + d.c4

noncomputable def FixedThreadData.threadEvents {p : Params} {noWrap : ∀ b, p.base b + 256 ≤ 2^64} {t : Tid}
    (d : FixedThreadData p noWrap t) : List (Event SymbolicByte) :=
  let d0 := if isWarpLeaderF t then 0 else 5
  let d1 := if isWarpLeaderF t then 0 else 10
  [ fStartEvent t
  , fMemLoadEvent t 1 (fixedParamAccess p 0)
  , fMemLoadEvent t 2 (fixedParamAccess p 1)
  , fMemLoadEvent t 3 (fixedParamAccess p 2)
  , fMemLoadEvent t 4 (fixedParamAccess p 3)
  , fMemLoadEvent t 10 (fixedGlobalAccess p .in0 t (noWrap .in0) d.in0Val)
  , fShflBflyEvent t 15 16 d.in0Val d.b0s
  , fShflBflyEvent t 20 8 (d.in0Val + d.b0) d.b1s
  , fShflBflyEvent t 25 4 ((d.in0Val + d.b0) + d.b1) d.b2s
  , fShflBflyEvent t 30 2 (((d.in0Val + d.b0) + d.b1) + d.b2) d.b3s
  , fShflBflyEvent t 35 1 ((((d.in0Val + d.b0) + d.b1) + d.b2) + d.b3) d.b4s ] ++
  (if isWarpLeaderF t then
    [fMemStoreEvent t 45 (fixedSharedAccess (if t.val < 32 then 0 else 4) (by split_ifs <;> omega) d.warpSum0)]
   else []) ++
  [ fBarArriveEvent t (49 - d0)
  , fBarReturnEvent t (49 - d0)
  , fMemLoadEvent t (50 - d0) (fixedSharedAccess 4 (by decide) d.s0_1)
  , fMemLoadEvent t (51 - d0) (fixedSharedAccess 0 (by decide) d.s0_0)
  , fShflIdxEvent t (55 - d0) (if isWarpLeaderF t then d.s0_0 + d.s0_1 else d.s0_0) d.sh0_outS
  , fBarArriveEvent t (57 - d0)
  , fBarReturnEvent t (57 - d0)
  , fMemStoreEvent t (62 - d0) (fixedGlobalAccess p .out0 t (noWrap .out0) d.sh0_out)
  , fMemLoadEvent t (65 - d0) (fixedGlobalAccess p .in1 t (noWrap .in1) d.in1Val)
  , fShflBflyEvent t (67 - d0) 16 d.in1Val d.c0s
  , fShflBflyEvent t (71 - d0) 8 (d.in1Val + d.c0) d.c1s
  , fShflBflyEvent t (75 - d0) 4 ((d.in1Val + d.c0) + d.c1) d.c2s
  , fShflBflyEvent t (79 - d0) 2 (((d.in1Val + d.c0) + d.c1) + d.c2) d.c3s
  , fShflBflyEvent t (83 - d0) 1 ((((d.in1Val + d.c0) + d.c1) + d.c2) + d.c3) d.c4s ] ++
  (if isWarpLeaderF t then
    [fMemStoreEvent t 91 (fixedSharedAccess (if t.val < 32 then 0 else 4) (by split_ifs <;> omega) d.warpSum1)]
   else []) ++
  [ fBarArriveEvent t (93 - d1)
  , fBarReturnEvent t (93 - d1)
  , fMemLoadEvent t (94 - d1) (fixedSharedAccess 4 (by decide) d.s1_1)
  , fMemLoadEvent t (95 - d1) (fixedSharedAccess 0 (by decide) d.s1_0)
  , fShflIdxEvent t (101 - d1) (if isWarpLeaderF t then d.s1_0 + d.s1_1 else d.s1_0) d.sh1_outS
  , fBarArriveEvent t (103 - d1)
  , fBarReturnEvent t (103 - d1)
  , fMemStoreEvent t (107 - d1) (fixedGlobalAccess p .out1 t (noWrap .out1) d.sh1_out)
  , fExitEvent t (108 - d1) ]

theorem fixed_thread_trace (p : Params) (initial : InitialMemory) (a0 a1 : Tid → ℝ)
    (hpre : Pre p initial a0 a1) (profile : MachineProfile) (O : Oracle) (steps : Nat) (t : Tid)
    (hcomp : (runF p profile t O steps).status = .exited) :
    ∃ d : FixedThreadData p hpre.noWrap t,
      (runF p profile t O steps).events = d.threadEvents := by
  obtain ⟨s4, hr4, hs4, pc4, hi4, hq4, ev4, r119, r116, r117, r118⟩ := fixed_phase1a p profile t O
  obtain ⟨s9, hstep9, hs9, pc9, hi9, hq9, ev9, r122, r115, r54, f9⟩ :=
    fixed_phase1b p (hpre.noWrap .in0) profile t O s4 hs4 pc4 r119
  have hr9 : runF p profile t O 9 = s9 := by rw [show (9 : Nat) = 4 + 5 from rfl, runF_split, hr4]; exact hstep9
  obtain ⟨in0Val, s14, hr14, hs14, pc14, hi14, hq14, ev14, r20, r55, r56, r57, r58, f14⟩ :=
    fixed_phase1c p hpre.noWrap hpre.aligned hpre.disjoint profile t O steps s9 hcomp hr9 hs9 pc9 (by omega) (hq9.trans hq4) r122
  obtain ⟨b0s, b1s, b2s, b3s, b4s, b0, b1, b2, b3, b4, s37, hb0, hb1, hb2, hb3, hb4, hr37,
    hs37, pc37, hi37, hq37, ev37, r18, r56_37, r57_37, r58_37, r61_37, r64_37, r67_37, r70_37, f37⟩ :=
    fixed_phase2 p profile t O steps in0Val s14 hcomp hr14 hs14 pc14 hi14 hq14 r20 r55 r56 r57 r58
  have h54_37 : s37.registers 54 = some (.bits 32 (BitVec.ofNat 32 t.val)) := by
    rw [f37 54 (by decide), f14 54 (by decide) (by decide) (by decide) (by decide) (by decide)]; exact r54
  have h115_37 : s37.registers 115 = some (.bits 64 (BitVec.ofNat 64 t.val)) := by
    rw [f37 115 (by decide), f14 115 (by decide) (by decide) (by decide) (by decide) (by decide)]; exact r115
  have h116_37 : s37.registers 116 = some (.bits 64 (parameterPointer p 1)) := by
    rw [f37 116 (by decide), f14 116 (by decide) (by decide) (by decide) (by decide) (by decide),
      f9 116 (by decide) (by decide) (by decide) (by decide) (by decide)]; exact r116
  have h117_37 : s37.registers 117 = some (.bits 64 (parameterPointer p 2)) := by
    rw [f37 117 (by decide), f14 117 (by decide) (by decide) (by decide) (by decide) (by decide),
      f9 117 (by decide) (by decide) (by decide) (by decide) (by decide)]; exact r117
  have h118_37 : s37.registers 118 = some (.bits 64 (parameterPointer p 3)) := by
    rw [f37 118 (by decide), f14 118 (by decide) (by decide) (by decide) (by decide) (by decide),
      f9 118 (by decide) (by decide) (by decide) (by decide) (by decide)]; exact r118
  obtain ⟨s49, hstep49, hs49, pc49, hi49, hq49, ev49, r6_49, r8_49, r81_49, r80_49, f49⟩ :=
    fixed_phase3 p profile t O _ s37 hs37 pc37 hi37 hq37 h54_37 r18 r70_37
  let idx49 := 37 + if isWarpLeaderF t then 12 else 7
  have hr49 : runF p profile t O idx49 = s49 := by rw [runF_split, hr37]; exact hstep49
  obtain ⟨s0_1, s0_0, sh0_out, sh0_outS, s64, hsh0, hr64, hs64, pc64, hi64, hq64, ev64, r127, r124, f64⟩ :=
    fixed_phase4 p hpre.noWrap hpre.aligned hpre.disjoint profile t O steps idx49 s49 hcomp hr49 hs49 pc49 hq49
      r8_49 r81_49 r80_49
      (by rw [f49 56 (by decide)]; exact r56_37)
      (by rw [f49 58 (by decide)]; exact r58_37)
      (by rw [f49 70 (by decide)]; exact r70_37)
      (by rw [f49 115 (by decide)]; exact h115_37)
      (by rw [f49 116 (by decide)]; exact h116_37)
      (by rw [f49 117 (by decide)]; exact h117_37)
  obtain ⟨in1Val, c0, c1, c2, c3, c4, c0s, c1s, c2s, c3s, c4s, s85, hc0, hc1, hc2, hc3, hc4,
    hr85, hs85, pc85, hi85, hq85, ev85, r19, f85⟩ :=
    fixed_phase5 p hpre.noWrap hpre.aligned hpre.disjoint profile t O steps (idx49 + 15) s64 hcomp hr64 hs64 pc64 hq64
      r127
      (by rw [f64 56 (by decide), f49 56 (by decide)]; exact r56_37)
      (by rw [f64 57 (by decide), f49 57 (by decide)]; exact r57_37)
      (by rw [f64 58 (by decide), f49 58 (by decide)]; exact r58_37)
      (by rw [f64 61 (by decide), f49 61 (by decide)]; exact r61_37)
      (by rw [f64 64 (by decide), f49 64 (by decide)]; exact r64_37)
      (by rw [f64 67 (by decide), f49 67 (by decide)]; exact r67_37)
      (by rw [f64 70 (by decide), f49 70 (by decide)]; exact r70_37)
  obtain ⟨s1_1, s1_0, sh1_out, sh1_outS, sEnd, hsh1, hrEnd, hsPre, hsEnd, evEnd⟩ :=
    fixed_phase6 p hpre.noWrap hpre.aligned hpre.disjoint profile t O steps (idx49 + 15 + 21) _ s85 hcomp hr85 hs85 pc85 hq85
      (by rw [f85 6 (by decide), f64 6 (by decide)]; exact r6_49)
      (by rw [f85 8 (by decide), f64 8 (by decide)]; exact r8_49)
      (by rw [f85 54 (by decide), f64 54 (by decide), f49 54 (by decide)]; exact h54_37)
      (by rw [f85 80 (by decide), f64 80 (by decide)]; exact r80_49)
      (by rw [f85 81 (by decide), f64 81 (by decide)]; exact r81_49)
      r19
      (by rw [f85 118 (by decide), f64 118 (by decide), f49 118 (by decide)]; exact h118_37)
      (by rw [f85 124 (by decide)]; exact r124)
  let d : FixedThreadData p hpre.noWrap t :=
    ⟨in0Val, in1Val, b0s, b1s, b2s, b3s, b4s, b0, b1, b2, b3, b4, hb0, hb1, hb2, hb3, hb4,
     s0_1, s0_0, sh0_out, sh0_outS, hsh0, c0s, c1s, c2s, c3s, c4s, c0, c1, c2, c3, c4, hc0, hc1, hc2, hc3, hc4,
     s1_1, s1_0, sh1_out, sh1_outS, hsh1⟩
  let idxPre := (idx49 + 15 + 21) + 17 + (if isWarpLeaderF t then 5 else 0)
  let idxEnd := (idx49 + 15 + 21) + 18 + (if isWarpLeaderF t then 5 else 0)
  have hlt : idxPre < steps := MachineState.running_index_before_exit fixedProgram geometry (coord t)
    profile (memory p) O steps idxPre hcomp (by dsimp [idxPre]; exact hsPre)
  have hle : idxEnd ≤ steps := by dsimp [idxEnd, idxPre] at *; omega
  have hfreeze : runF p profile t O steps = sEnd := by
    have hsum : idxEnd + (steps - idxEnd) = steps := by omega
    dsimp only [runF] at hrEnd ⊢
    rw [← hsum, MachineState.run_after_exit fixedProgram geometry (coord t) profile (memory p) O idxEnd (steps - idxEnd)
      (by dsimp only [idxEnd]; rw [hrEnd]; exact hsEnd)]
    exact hrEnd
  refine ⟨d, ?_⟩
  rw [hfreeze, evEnd, ev85, ev64, ev49, ev37, ev14, ev9, ev4]
  by_cases hl : isWarpLeaderF t = true
  all_goals
    simp [d, FixedThreadData.threadEvents, FixedThreadData.warpSum0, FixedThreadData.warpSum1,
      hl, hi64, hi85, hi49]

end Cutlass.Bug0007CtaReduce
