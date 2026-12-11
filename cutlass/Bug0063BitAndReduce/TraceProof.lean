import cutlass.Bug0063BitAndReduce.StepRules

namespace Cutlass.Bug0063BitAndReduce
open PTX.Model
set_option maxHeartbeats 400000

/-! ### Fixed-Program Symbolic Event Trace (Parametric in Runtime `p.nBits`) -/

/-- Full-byte loop load events for `b = 0, ..., full - 1` (each 7 instructions apart starting at `inst = 13`). -/
def fixedLoopEvents (p : Params) (ptrNoWrap : p.ptrPtr + nBytes p.nBits ≤ 2^64)
    (readByte : Nat → Byte8) : Nat → List (Event SymbolicByte)
  | 0 => []
  | k + 1 =>
    if hk : k < nBytes p.nBits then
      fixedLoopEvents p ptrNoWrap readByte k ++
        [loadInByteEvent p ptrNoWrap k hk (13 + 7 * k) (readByte k)]
    else fixedLoopEvents p ptrNoWrap readByte k

def fixedLoopExitInst (nBits : Nat) : Nat :=
  if nBits / 8 = 0 then 10 else 13 + 7 * (nBits / 8)

def fixedTailLoadInst (nBits : Nat) : Nat :=
  fixedLoopExitInst nBits + 7

def fixedStoreInst (nBits : Nat) : Nat :=
  if nBits % 8 = 0 then fixedLoopExitInst nBits + 3
  else fixedLoopExitInst nBits + 12

def fixedExitInst (nBits : Nat) : Nat :=
  fixedStoreInst nBits + 1

def fixedResultBool (nBits : Nat) (readByte : Nat → Byte8) : Bool :=
  fullBytesAllOnes readByte (nBits / 8) &&
    (if nBits % 8 = 0 then true
     else ((readByte (nBits / 8)).setWidth 32 &&& tailMask32 (nBits % 8) == tailMask32 (nBits % 8)))

def fixedEvents (p : Params) (ptrNoWrap : p.ptrPtr + nBytes p.nBits ≤ 2^64)
    (outNoWrap : p.outPtr + 1 ≤ 2^64) (readByte : Nat → Byte8) : List (Event SymbolicByte) :=
  [startEvent, paramPtrEvent p, paramNEvent p, paramOutEvent p] ++
  fixedLoopEvents p ptrNoWrap readByte (p.nBits / 8) ++
  (if hrem : p.nBits % 8 = 0 then []
   else [loadInByteEvent p ptrNoWrap (p.nBits / 8)
     (by unfold nBytes; omega) (fixedTailLoadInst p.nBits) (readByte (p.nBits / 8))]) ++
  [storeOutByteEvent p outNoWrap (fixedStoreInst p.nBits)
     (if fixedResultBool p.nBits readByte then 1#8 else 0#8),
   exitEvent (fixedExitInst p.nBits)]

def fixedFuel (nBits : Nat) : Nat :=
  (if nBits / 8 = 0 then 9 else 12 + 7 * (nBits / 8)) +
  (if nBits % 8 = 0 then 5 else 14)

/-! ### Helper Arithmetic Lemmas for State Machine Steps -/

private theorem ofNat64_add (a b : Nat) :
    BitVec.ofNat 64 a + BitVec.ofNat 64 b = BitVec.ofNat 64 (a + b) := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.add_mod]

private theorem ofNat32_add (a b : Nat) :
    BitVec.ofNat 32 a + BitVec.ofNat 32 b = BitVec.ofNat 32 (a + b) := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.add_mod]

private theorem ofNat32_setWidth64 (a : Nat) (ha : a < 2^32) :
    (BitVec.ofNat 32 a).setWidth 64 = BitVec.ofNat 64 a := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  omega

private theorem ofNat32_eq_zero_iff (a : Nat) (ha : a < 2^32) :
    (BitVec.ofNat 32 a == 0#32) = decide (a = 0) := by
  by_cases h : a = 0
  · subst h; decide
  · have hne : BitVec.ofNat 32 a ≠ 0#32 := by
      intro heq
      have h1 := congrArg BitVec.toNat heq
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha] at h1
      exact h h1
    simp [h, hne]

private theorem ofNat32_lt_iff (a b : Nat) (ha : a < 2^32) (hb : b < 2^32) :
    integerCompare .lt false (BitVec.ofNat 32 a) (BitVec.ofNat 32 b) = decide (a < b) := by
  have ha' : a % 4294967296 = a := Nat.mod_eq_of_lt (by omega)
  have hb' : b % 4294967296 = b := Nat.mod_eq_of_lt (by omega)
  simp only [integerCompare, BitVec.ult, BitVec.toNat_ofNat, ha', hb']
  rfl

private theorem bool32_setWidth8 (b : Bool) :
    (if b then 1#32 else 0#32).setWidth 8 = (if b then 1#8 else 0#8) := by
  cases b <;> decide

private theorem integerShift_tailMask (r : Nat) (hr : r < 8) :
    ~~~(integerShift true false (BitVec.ofNat 32 4294967295) (BitVec.ofNat 32 r)) = tailMask32 r := by
  unfold integerShift tailMask32
  have h1 : (BitVec.ofNat 32 r).toNat = r := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  simp only [h1, Nat.min_eq_left (by omega : r ≤ 32)]
  rfl

private noncomputable def runFrom (P : List Instruction) (p : Params) (profile : MachineProfile) (O : Oracle) :
    Nat → MachineState → MachineState
  | 0, s => s
  | n + 1, s => MachineState.tick P geometry coord0 profile (memory p) O (runFrom P p profile O n s)

private theorem runFrom_add (P : List Instruction) (p : Params) (profile : MachineProfile) (O : Oracle)
    (a b : Nat) (s : MachineState) :
    runFrom P p profile O (a + b) s = runFrom P p profile O b (runFrom P p profile O a s) := by
  induction b with
  | zero => rfl
  | succ b ih =>
    rw [← Nat.add_assoc]; simp only [runFrom, ih]

private theorem run_eq_runFrom (P : List Instruction) (p : Params) (profile : MachineProfile) (O : Oracle)
    (n : Nat) :
    MachineState.run P geometry coord0 profile (memory p) O n =
      runFrom P p profile O n (MachineState.initial geometry coord0) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change MachineState.tick P geometry coord0 profile (memory p) O
      (MachineState.run P geometry coord0 profile (memory p) O n) = _
    rw [ih]; rfl

private theorem run_add_eq (P : List Instruction) (p : Params) (profile : MachineProfile) (O : Oracle)
    (a b : Nat) :
    MachineState.run P geometry coord0 profile (memory p) O (a + b) =
      runFrom P p profile O b (MachineState.run P geometry coord0 profile (memory p) O a) := by
  rw [run_eq_runFrom, run_eq_runFrom, runFrom_add]

private theorem runFrom_after_exited (P : List Instruction) (p : Params) (profile : MachineProfile)
    (O : Oracle) (n : Nat) (s : MachineState) (hx : s.status = .exited) :
    runFrom P p profile O n s = s := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [runFrom, ih, MachineState.tick, hx]

private theorem runFrom_after_fault (P : List Instruction) (p : Params) (profile : MachineProfile)
    (O : Oracle) (n : Nat) (s : MachineState) (e : MachineFault) (hf : s.status = .fault e) :
    runFrom P p profile O n s = s := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [runFrom, ih, MachineState.tick, hf]

/-! ### Fixed-Program Loop Invariant & Step Theorems -/

/-- State predicate at loop head (`pc = 12`) after `b` completed full-byte iterations. -/
private structure FixedLoopState (p : Params) (ptrNoWrap : p.ptrPtr + nBytes p.nBits ≤ 2^64)
    (readByte : Nat → Byte8) (s : MachineState) (b : Nat) : Prop where
  running : s.status = .running
  pc_eq : s.pc = 12
  inst_eq : s.instruction = 13 + 7 * b
  query_eq : s.query = b
  ev_eq : s.events = [startEvent, paramPtrEvent p, paramNEvent p, paramOutEvent p] ++
    fixedLoopEvents p ptrNoWrap readByte b
  r32 : s.registers 32 = some (.bits 64 (BitVec.ofNat 64 p.ptrPtr))
  r35 : s.registers 35 = some (.bits 64 (BitVec.ofNat 64 p.outPtr))
  r9 : s.registers 9 = some (.bits 32 (BitVec.ofNat 32 (p.nBits % 8)))
  r10 : s.registers 10 = some (.bits 32 (BitVec.ofNat 32 (p.nBits / 8)))
  r27 : s.registers 27 = some (.bits 32 (BitVec.ofNat 32 b))
  r40 : s.registers 40 = some (.bits 64 (BitVec.ofNat 64 (p.ptrPtr + b)))
  r29 : s.registers 29 = some (.bits 32 (if fullBytesAllOnes readByte b then 1#32 else 0#32))

/-- State predicate at post-loop join (`pc = 19`). -/
private structure FixedPostLoopState (p : Params) (ptrNoWrap : p.ptrPtr + nBytes p.nBits ≤ 2^64)
    (readByte : Nat → Byte8) (s : MachineState) : Prop where
  running : s.status = .running
  pc_eq : s.pc = 19
  inst_eq : s.instruction = fixedLoopExitInst p.nBits
  query_eq : s.query = p.nBits / 8
  ev_eq : s.events = [startEvent, paramPtrEvent p, paramNEvent p, paramOutEvent p] ++
    fixedLoopEvents p ptrNoWrap readByte (p.nBits / 8)
  r32 : s.registers 32 = some (.bits 64 (BitVec.ofNat 64 p.ptrPtr))
  r35 : s.registers 35 = some (.bits 64 (BitVec.ofNat 64 p.outPtr))
  r9 : s.registers 9 = some (.bits 32 (BitVec.ofNat 32 (p.nBits % 8)))
  r10 : s.registers 10 = some (.bits 32 (BitVec.ofNat 32 (p.nBits / 8)))
  r29 : s.registers 29 = some (.bits 32 (if fullBytesAllOnes readByte (p.nBits / 8) then 1#32 else 0#32))

/-- One iteration (`7` ticks, `pc 12..18`) of `fixedProgram`'s full-byte loop. -/
private theorem fixed_loop_one_iter (p : Params) (hBound : p.nBits + 7 < 2^32)
    (ptrNoWrap : p.ptrPtr + nBytes p.nBits ≤ 2^64) (profile : MachineProfile) (O : Oracle)
    (readByte : Nat → Byte8) (s : MachineState) (b : Nat) (hb : b < p.nBits / 8)
    (hinv : FixedLoopState p ptrNoWrap readByte s b)
    (hO : O b = .scalar (.bits 8 (readByte b))) :
    let s' := runFrom fixedProgram p profile O 7 s
    if b + 1 < p.nBits / 8 then
      FixedLoopState p ptrNoWrap readByte s' (b + 1)
    else
      FixedPostLoopState p ptrNoWrap readByte s' := by
  have hbk : b < nBytes p.nBits := by unfold nBytes; omega
  have h12 : MachineState.tick fixedProgram geometry coord0 profile (memory p) O s =
      ({ (s.emitMemory geometry coord0
          ⟨.gpuThread thread0, .load, ⟨.weak, none, .generic⟩,
            some (globalInByteAccess p ptrNoWrap b hbk (readByte b)), none⟩).advance
        with query := s.query + 1 }).write 7 (.bits 16 ((readByte b).setWidth 16)) :=
    step_loadByte_forward fixedProgram p ptrNoWrap profile O s 7 40 16 (Or.inl rfl) b hbk (readByte b)
      hinv.running (by rw [hinv.pc_eq]; rfl) hinv.r40 (by rw [hinv.query_eq]; exact hO)
  set s1 := MachineState.tick fixedProgram geometry coord0 profile (memory p) O s
  have hs1_run : s1.status = .running := by rw [h12]; simp [MachineState.write, MachineState.advance, MachineState.emitMemory, hinv.running]
  have hs1_pc : s1.pc = 13 := by rw [h12]; simp [MachineState.write, MachineState.advance, MachineState.emitMemory, hinv.pc_eq]
  have hs1_r7 : s1.registers 7 = some (.bits 16 ((readByte b).setWidth 16)) := by rw [h12]; simp [MachineState.write]
  have hs1_bk7 : s1.integer16Backing 7 = some ((readByte b).setWidth 32) := by
    rw [h12]; simp only [MachineState.write, put_self]; rfl
  have h13 : MachineState.tick fixedProgram geometry coord0 profile (memory p) O s1 =
      s1.advance.write 2 (.predicate (readByte b == 255#8)) :=
    step_cmpEq_s16_u8 fixedProgram p profile O s1 2 7 (readByte b) 255#8 hs1_run
      (by rw [hs1_pc]; rfl) hs1_r7 hs1_bk7
  set s2 := MachineState.tick fixedProgram geometry coord0 profile (memory p) O s1
  have hs2_r29 : s2.registers 29 = some (.bits 32 (if fullBytesAllOnes readByte b then 1#32 else 0#32)) := by
    rw [h13, h12]; simp [MachineState.write, MachineState.advance, MachineState.emitMemory, hinv.r29]
  have h14 : MachineState.tick fixedProgram geometry coord0 profile (memory p) O s2 =
      s2.advance.write 29 (.bits 32 (if (readByte b == 255#8) then (if fullBytesAllOnes readByte b then 1#32 else 0#32) else 0#32)) :=
    step_selp_b32 fixedProgram p profile O s2 29 (.register 29) (.immediate (.bits 32 0)) 2
      (if fullBytesAllOnes readByte b then 1#32 else 0#32) 0#32 (readByte b == 255#8)
      (by rw [h13]; simp [MachineState.write, MachineState.advance, hs1_run])
      (by rw [h13]; simp [MachineState.write, MachineState.advance, hs1_pc]; rfl)
      (by simp [MachineState.operand, hs2_r29]) rfl
      (by rw [h13]; simp [MachineState.write])
  set s3 := MachineState.tick fixedProgram geometry coord0 profile (memory p) O s2
  have hs3_r40 : s3.registers 40 = some (.bits 64 (BitVec.ofNat 64 (p.ptrPtr + b))) := by
    rw [h14, h13, h12]; simp [MachineState.write, MachineState.advance, MachineState.emitMemory, hinv.r40]
  have h15 : MachineState.tick fixedProgram geometry coord0 profile (memory p) O s3 =
      s3.advance.write 40 (.bits 64 (BitVec.ofNat 64 (p.ptrPtr + b) + 1#64)) :=
    step_add_w64 fixedProgram p profile O s3 40 (.register 40) (.immediate (.bits 64 1))
      (BitVec.ofNat 64 (p.ptrPtr + b)) 1#64
      (by rw [h14, h13]; simp [MachineState.write, MachineState.advance, hs1_run])
      (by rw [h14, h13]; simp [MachineState.write, MachineState.advance, hs1_pc]; rfl)
      (by simp [MachineState.operand, hs3_r40]) rfl
  set s4 := MachineState.tick fixedProgram geometry coord0 profile (memory p) O s3
  have hs4_r27 : s4.registers 27 = some (.bits 32 (BitVec.ofNat 32 b)) := by
    rw [h15, h14, h13, h12]; simp [MachineState.write, MachineState.advance, MachineState.emitMemory, hinv.r27]
  have h16 : MachineState.tick fixedProgram geometry coord0 profile (memory p) O s4 =
      s4.advance.write 27 (.bits 32 (BitVec.ofNat 32 b + 1#32)) :=
    step_add_w32 fixedProgram p profile O s4 27 (.register 27) (.immediate (.bits 32 1))
      (BitVec.ofNat 32 b) 1#32
      (by rw [h15, h14, h13]; simp [MachineState.write, MachineState.advance, hs1_run])
      (by rw [h15, h14, h13]; simp [MachineState.write, MachineState.advance, hs1_pc]; rfl)
      (by simp [MachineState.operand, hs4_r27]) rfl
  set s5 := MachineState.tick fixedProgram geometry coord0 profile (memory p) O s4
  have hs5_r27 : s5.registers 27 = some (.bits 32 (BitVec.ofNat 32 (b + 1))) := by
    rw [h16]; simp [MachineState.write, ofNat32_add]
  have hs5_r10 : s5.registers 10 = some (.bits 32 (BitVec.ofNat 32 (p.nBits / 8))) := by
    rw [h16, h15, h14, h13, h12]
    simp [MachineState.write, MachineState.advance, MachineState.emitMemory, hinv.r10]
  have h17 : MachineState.tick fixedProgram geometry coord0 profile (memory p) O s5 =
      s5.advance.write 3 (.predicate (integerCompare .lt false (BitVec.ofNat 32 (b + 1)) (BitVec.ofNat 32 (p.nBits / 8)))) :=
    step_cmp_w32 fixedProgram p profile O s5 .lt false 3 (.register 27) (.register 10)
      (BitVec.ofNat 32 (b + 1)) (BitVec.ofNat 32 (p.nBits / 8))
      (by rw [h16, h15, h14, h13]; simp [MachineState.write, MachineState.advance, hs1_run])
      (by rw [h16, h15, h14, h13]; simp [MachineState.write, MachineState.advance, hs1_pc]; rfl)
      (by simp [MachineState.operand, hs5_r27])
      (by simp [MachineState.operand, hs5_r10])
  set s6 := MachineState.tick fixedProgram geometry coord0 profile (memory p) O s5
  have hcmp : integerCompare .lt false (BitVec.ofNat 32 (b + 1)) (BitVec.ofNat 32 (p.nBits / 8)) =
      decide (b + 1 < p.nBits / 8) :=
    ofNat32_lt_iff (b + 1) (p.nBits / 8) (by omega) (by omega)
  have h18 : MachineState.tick fixedProgram geometry coord0 profile (memory p) O s6 =
      if decide (b + 1 < p.nBits / 8) then { s6.advance with pc := 12 } else s6.advance :=
    step_branch_guard fixedProgram p profile O s6 3 12 (decide (b + 1 < p.nBits / 8))
      (by rw [h17, h16, h15, h14, h13]; simp [MachineState.write, MachineState.advance, hs1_run])
      (by rw [h17, h16, h15, h14, h13]; simp [MachineState.write, MachineState.advance, hs1_pc]; rfl)
      (by rw [h17, hcmp]; simp [MachineState.write])
  have hrun7 : runFrom fixedProgram p profile O 7 s =
      MachineState.tick fixedProgram geometry coord0 profile (memory p) O s6 := rfl
  have hacc : (if (readByte b == 255#8) then (if fullBytesAllOnes readByte b then 1#32 else 0#32) else 0#32) =
      (if fullBytesAllOnes readByte (b + 1) then 1#32 else 0#32) := by
    simp only [fullBytesAllOnes]
    by_cases h1 : fullBytesAllOnes readByte b = true <;>
      by_cases h2 : (readByte b == 255#8) = true <;>
      simp [h1, h2]
  have hev_step : s6.events = [startEvent, paramPtrEvent p, paramNEvent p, paramOutEvent p] ++
      fixedLoopEvents p ptrNoWrap readByte (b + 1) := by
    rw [h17, h16, h15, h14, h13, h12]
    simp only [MachineState.write, MachineState.advance, MachineState.emitMemory, hinv.ev_eq,
      hinv.inst_eq, fixedLoopEvents, hbk, dite_true, List.append_assoc]
    rfl
  split_ifs with hlt
  · have hd : decide (b + 1 < p.nBits / 8) = true := decide_eq_true hlt
    have h18' : runFrom fixedProgram p profile O 7 s = { s6.advance with pc := 12 } := by
      rw [hrun7, h18, hd]; rfl
    rw [h18']
    refine ⟨?_, rfl, ?_, ?_, hev_step, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [h17, h16, h15, h14, h13]; simp [MachineState.write, MachineState.advance, hs1_run]
    · rw [h17, h16, h15, h14, h13, h12]
      simp [MachineState.write, MachineState.advance, MachineState.emitMemory, hinv.inst_eq]; omega
    · rw [h17, h16, h15, h14, h13, h12]
      simp [MachineState.write, MachineState.advance, MachineState.emitMemory, hinv.query_eq]
    · rw [h17, h16, h15, h14, h13, h12]
      simp [MachineState.write, MachineState.advance, MachineState.emitMemory, hinv.r32]
    · rw [h17, h16, h15, h14, h13, h12]
      simp [MachineState.write, MachineState.advance, MachineState.emitMemory, hinv.r35]
    · rw [h17, h16, h15, h14, h13, h12]
      simp [MachineState.write, MachineState.advance, MachineState.emitMemory, hinv.r9]
    · rw [h17, h16, h15, h14, h13, h12]
      simp [MachineState.write, MachineState.advance, MachineState.emitMemory, hinv.r10]
    · rw [h17]; simp [MachineState.write, MachineState.advance, hs5_r27]
    · rw [h17, h16, h15]
      simp [MachineState.write, MachineState.advance, ofNat64_add, Nat.add_assoc]
    · rw [h17, h16, h15, h14]
      simp only [MachineState.write, MachineState.advance, PTX.put, hacc]
      rfl
  · have hd : decide (b + 1 < p.nBits / 8) = false := decide_eq_false hlt
    have hbe : b + 1 = p.nBits / 8 := by omega
    have h18' : runFrom fixedProgram p profile O 7 s = s6.advance := by
      rw [hrun7, h18, hd]; rfl
    rw [h18']
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [h17, h16, h15, h14, h13]; simp [MachineState.write, MachineState.advance, hs1_run]
    · rw [h17, h16, h15, h14, h13]; simp [MachineState.write, MachineState.advance, hs1_pc]
    · rw [h17, h16, h15, h14, h13, h12]
      have hnz : p.nBits / 8 ≠ 0 := by omega
      simp only [MachineState.write, MachineState.advance, MachineState.emitMemory, hinv.inst_eq,
        fixedLoopExitInst, ite_eq_right hnz]
      omega
    · rw [h17, h16, h15, h14, h13, h12]
      simp [MachineState.write, MachineState.advance, MachineState.emitMemory, hinv.query_eq, hbe]
    · simpa [MachineState.advance, hbe] using hev_step
    · rw [h17, h16, h15, h14, h13, h12]
      simp [MachineState.write, MachineState.advance, MachineState.emitMemory, hinv.r32]
    · rw [h17, h16, h15, h14, h13, h12]
      simp [MachineState.write, MachineState.advance, MachineState.emitMemory, hinv.r35]
    · rw [h17, h16, h15, h14, h13, h12]
      simp [MachineState.write, MachineState.advance, MachineState.emitMemory, hinv.r9]
    · rw [h17, h16, h15, h14, h13, h12]
      simp [MachineState.write, MachineState.advance, MachineState.emitMemory, hinv.r10]
    · rw [h17, h16, h15, h14]
      simp only [MachineState.write, MachineState.advance, PTX.put, hacc, hbe]
      rfl

/-- Inductive loop execution: given `readByte` matching oracle `O` on `[b .. full-1]`,
`7 * (full - b)` ticks take any `FixedLoopState` at `b` to `FixedPostLoopState`. -/
private theorem fixed_loop_run (p : Params) (hBound : p.nBits + 7 < 2^32)
    (ptrNoWrap : p.ptrPtr + nBytes p.nBits ≤ 2^64) (profile : MachineProfile) (O : Oracle)
    (readByte : Nat → Byte8) (rem : Nat) :
    ∀ (b : Nat) (s : MachineState), b + rem = p.nBits / 8 → 0 < rem →
      FixedLoopState p ptrNoWrap readByte s b →
      (∀ k, b ≤ k → k < p.nBits / 8 → O k = .scalar (.bits 8 (readByte k))) →
      FixedPostLoopState p ptrNoWrap readByte (runFrom fixedProgram p profile O (7 * rem) s) := by
  induction rem with
  | zero => intro _ _ _ h0; omega
  | succ rem ih =>
    intro b s hsum _ hinv hO
    have hb : b < p.nBits / 8 := by omega
    have hstep := fixed_loop_one_iter p hBound ptrNoWrap profile O readByte s b hb hinv (hO b (le_refl _) hb)
    cases rem with
    | zero =>
      have hnot : ¬(b + 1 < p.nBits / 8) := by omega
      simpa [hnot] using hstep
    | succ rem' =>
      have hlt : b + 1 < p.nBits / 8 := by omega
      have hinv' : FixedLoopState p ptrNoWrap readByte
          (runFrom fixedProgram p profile O 7 s) (b + 1) := by
        simpa [hlt] using hstep
      rw [show 7 * (rem' + 1 + 1) = 7 + 7 * (rem' + 1) by omega, runFrom_add]
      exact ih (b + 1) _ (by omega) (by omega) hinv' (fun k hk1 hk2 => hO k (by omega) hk2)

/-- Prologue (`pc 0..8`, plus `pc 9..11` when `p.nBits / 8 > 0`). -/
private theorem fixed_prologue_run (p : Params) (hBound : p.nBits + 7 < 2^32)
    (ptrNoWrap : p.ptrPtr + nBytes p.nBits ≤ 2^64) (profile : MachineProfile) (O : Oracle)
    (readByte : Nat → Byte8) :
    if p.nBits / 8 = 0 then
      FixedPostLoopState p ptrNoWrap readByte
        (MachineState.run fixedProgram geometry coord0 profile (memory p) O 9)
    else
      FixedLoopState p ptrNoWrap readByte
        (MachineState.run fixedProgram geometry coord0 profile (memory p) O 12) 0 := by
  set s0 := MachineState.initial geometry coord0 with hs0
  have h0 : MachineState.tick fixedProgram geometry coord0 profile (memory p) O s0 =
      ((s0.emitMemory geometry coord0
        ⟨.gpuThread thread0, .load, ⟨.weak, none, .generic⟩, some (paramPtrAccess p), none⟩).advance).write
        36 (.bits 64 (BitVec.ofNat 64 p.ptrPtr)) :=
    step_loadParamPtr fixedProgram p profile O s0 36 rfl rfl
  set s1 := MachineState.tick fixedProgram geometry coord0 profile (memory p) O s0
  have h1 : MachineState.tick fixedProgram geometry coord0 profile (memory p) O s1 =
      ((s1.emitMemory geometry coord0
        ⟨.gpuThread thread0, .load, ⟨.weak, none, .generic⟩, some (paramNAccess p), none⟩).advance).write
        19 (.bits 32 (BitVec.ofNat 32 p.nBits)) :=
    step_loadParamN fixedProgram p profile O s1 19
      (by rw [h0]; rfl) (by rw [h0]; rfl)
  set s2 := MachineState.tick fixedProgram geometry coord0 profile (memory p) O s1
  have h2 : MachineState.tick fixedProgram geometry coord0 profile (memory p) O s2 =
      ((s2.emitMemory geometry coord0
        ⟨.gpuThread thread0, .load, ⟨.weak, none, .generic⟩, some (paramOutAccess p), none⟩).advance).write
        35 (.bits 64 (BitVec.ofNat 64 p.outPtr)) :=
    step_loadParamOut fixedProgram p profile O s2 35
      (by rw [h1, h0]; rfl) (by rw [h1, h0]; rfl)
  set s3 := MachineState.tick fixedProgram geometry coord0 profile (memory p) O s2
  have h3 : MachineState.tick fixedProgram geometry coord0 profile (memory p) O s3 =
      s3.advance.write 32 (.bits 64 (BitVec.ofNat 64 p.ptrPtr)) :=
    step_cvta_global fixedProgram p profile O s3 32 36 (BitVec.ofNat 64 p.ptrPtr)
      (by rw [h2, h1, h0]; rfl) (by rw [h2, h1, h0]; rfl)
      (by rw [h2, h1, h0]; simp [MachineState.write, MachineState.advance, MachineState.emitMemory])
  set s4 := MachineState.tick fixedProgram geometry coord0 profile (memory p) O s3
  have h4 : MachineState.tick fixedProgram geometry coord0 profile (memory p) O s4 =
      s4.advance.write 9 (.bits 32 (BitVec.ofNat 32 p.nBits &&& 7#32)) :=
    step_bitAnd_w32 fixedProgram p profile O s4 9 (.register 19) (.immediate (.bits 32 7))
      (BitVec.ofNat 32 p.nBits) 7#32
      (by rw [h3, h2, h1, h0]; rfl) (by rw [h3, h2, h1, h0]; rfl)
      (by rw [h3, h2, h1, h0]; simp [MachineState.operand, MachineState.write, MachineState.advance, MachineState.emitMemory]) rfl
  set s5 := MachineState.tick fixedProgram geometry coord0 profile (memory p) O s4
  have h5 : MachineState.tick fixedProgram geometry coord0 profile (memory p) O s5 =
      s5.advance.write 10 (.bits 32 (integerShift false false (BitVec.ofNat 32 p.nBits) 3#32)) :=
    step_shift_w32 fixedProgram p profile O s5 false false 10 (.register 19) (.immediate (.bits 32 3))
      (BitVec.ofNat 32 p.nBits) 3#32
      (by rw [h4, h3, h2, h1, h0]; rfl) (by rw [h4, h3, h2, h1, h0]; rfl)
      (by rw [h4, h3, h2, h1, h0]; simp [MachineState.operand, MachineState.write, MachineState.advance, MachineState.emitMemory]) rfl
  set s6 := MachineState.tick fixedProgram geometry coord0 profile (memory p) O s5
  have hshr : integerShift false false (BitVec.ofNat 32 p.nBits) 3#32 = BitVec.ofNat 32 (p.nBits / 8) := by
    simpa [integerShift] using shr_div8 p.nBits (by omega)
  have hand : (BitVec.ofNat 32 p.nBits &&& 7#32) = BitVec.ofNat 32 (p.nBits % 8) :=
    bitAnd_mod8 p.nBits (by omega)
  have h6 : MachineState.tick fixedProgram geometry coord0 profile (memory p) O s6 =
      s6.advance.write 1 (.predicate (integerCompare .eq true (BitVec.ofNat 32 (p.nBits / 8)) 0#32)) :=
    step_cmp_w32 fixedProgram p profile O s6 .eq true 1 (.register 10) (.immediate (.bits 32 0))
      (BitVec.ofNat 32 (p.nBits / 8)) 0#32
      (by rw [h5, h4, h3, h2, h1, h0]; rfl)
      (by rw [h5, h4, h3, h2, h1, h0]; rfl)
      (by rw [h5, hshr]; simp [MachineState.operand, MachineState.write]) rfl
  set s7 := MachineState.tick fixedProgram geometry coord0 profile (memory p) O s6
  have h7 : MachineState.tick fixedProgram geometry coord0 profile (memory p) O s7 =
      s7.advance.write 29 (.bits 32 1#32) :=
    step_mov_u32_imm fixedProgram p profile O s7 29 1#32
      (by rw [h6, h5, h4, h3, h2, h1, h0]; rfl)
      (by rw [h6, h5, h4, h3, h2, h1, h0]; rfl)
  set s8 := MachineState.tick fixedProgram geometry coord0 profile (memory p) O s7
  have hcmp0 : integerCompare .eq true (BitVec.ofNat 32 (p.nBits / 8)) 0#32 = decide (p.nBits / 8 = 0) := by
    simpa [integerCompare] using ofNat32_eq_zero_iff (p.nBits / 8) (by omega)
  have h8 : MachineState.tick fixedProgram geometry coord0 profile (memory p) O s8 =
      if decide (p.nBits / 8 = 0) then { s8.advance with pc := 19 } else s8.advance :=
    step_branch_guard fixedProgram p profile O s8 1 19 (decide (p.nBits / 8 = 0))
      (by rw [h7, h6, h5, h4, h3, h2, h1, h0]; rfl)
      (by rw [h7, h6, h5, h4, h3, h2, h1, h0]; rfl)
      (by rw [h7, h6, hcmp0]; simp [MachineState.write, MachineState.advance])
  set s9 := MachineState.tick fixedProgram geometry coord0 profile (memory p) O s8
  have hs9_ev : s9.events = [startEvent, paramPtrEvent p, paramNEvent p, paramOutEvent p] := by
    rw [h8]; split_ifs <;>
    · rw [h7, h6, h5, h4, h3, h2, h1, h0, hs0]
      simp only [MachineState.write, MachineState.advance, MachineState.emitMemory, MachineState.initial,
        startEvent, paramPtrEvent, paramNEvent, paramOutEvent, thread0, List.append_assoc]
      rfl
  split_ifs with hz
  · have hd : decide (p.nBits / 8 = 0) = true := decide_eq_true hz
    have h8' : s9 = { s8.advance with pc := 19 } := by rw [h8, hd]; rfl
    have hrun9 : MachineState.run fixedProgram geometry coord0 profile (memory p) O 9 = s9 := rfl
    rw [hrun9]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [h8', h7, h6, h5, h4, h3, h2, h1, h0]; rfl
    · rw [h8']
    · rw [h8', h7, h6, h5, h4, h3, h2, h1, h0, hs0]
      simp [fixedLoopExitInst, hz, MachineState.write, MachineState.advance, MachineState.emitMemory, MachineState.initial]
    · rw [h8', h7, h6, h5, h4, h3, h2, h1, h0, hs0]
      simp [hz, MachineState.write, MachineState.advance, MachineState.emitMemory, MachineState.initial]
    · rw [hs9_ev, hz]; simp [fixedLoopEvents]
    · rw [h8', h7, h6, h5, h4, h3]
      simp [MachineState.write, MachineState.advance]
    · rw [h8', h7, h6, h5, h4, h3, h2]
      simp [MachineState.write, MachineState.advance]
    · rw [h8', h7, h6, h5, h4, hand]
      simp [MachineState.write, MachineState.advance]
    · rw [h8', h7, h6, h5, hshr]
      simp [MachineState.write, MachineState.advance]
    · rw [h8', h7, hz]
      simp [MachineState.write, MachineState.advance, fullBytesAllOnes]
  · have hd : decide (p.nBits / 8 = 0) = false := decide_eq_false hz
    have h8' : s9 = s8.advance := by rw [h8, hd]; rfl
    have h9 : MachineState.tick fixedProgram geometry coord0 profile (memory p) O s9 =
        s9.advance.write 29 (.bits 32 1#32) :=
      step_mov_u32_imm fixedProgram p profile O s9 29 1#32
        (by rw [h8', h7, h6, h5, h4, h3, h2, h1, h0]; rfl)
        (by rw [h8', h7, h6, h5, h4, h3, h2, h1, h0]; rfl)
    set s10 := MachineState.tick fixedProgram geometry coord0 profile (memory p) O s9
    have h10 : MachineState.tick fixedProgram geometry coord0 profile (memory p) O s10 =
        s10.advance.write 27 (.bits 32 0#32) :=
      step_mov_u32_imm fixedProgram p profile O s10 27 0#32
        (by rw [h9, h8', h7, h6, h5, h4, h3, h2, h1, h0]; rfl)
        (by rw [h9, h8', h7, h6, h5, h4, h3, h2, h1, h0]; rfl)
    set s11 := MachineState.tick fixedProgram geometry coord0 profile (memory p) O s10
    have h11 : MachineState.tick fixedProgram geometry coord0 profile (memory p) O s11 =
        s11.advance.write 40 (.bits 64 (BitVec.ofNat 64 p.ptrPtr)) :=
      step_mov_u64_reg fixedProgram p profile O s11 40 32 (BitVec.ofNat 64 p.ptrPtr)
        (by rw [h10, h9, h8', h7, h6, h5, h4, h3, h2, h1, h0]; rfl)
        (by rw [h10, h9, h8', h7, h6, h5, h4, h3, h2, h1, h0]; rfl)
        (by rw [h10, h9, h8', h7, h6, h5, h4, h3]
            simp [MachineState.write, MachineState.advance])
    have hrun12 : MachineState.run fixedProgram geometry coord0 profile (memory p) O 12 =
        MachineState.tick fixedProgram geometry coord0 profile (memory p) O s11 := rfl
    rw [hrun12, h11]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [h10, h9, h8', h7, h6, h5, h4, h3, h2, h1, h0]; rfl
    · rw [h10, h9, h8', h7, h6, h5, h4, h3, h2, h1, h0]; rfl
    · rw [h10, h9, h8', h7, h6, h5, h4, h3, h2, h1, h0, hs0]
      simp [MachineState.write, MachineState.advance, MachineState.emitMemory, MachineState.initial]
    · rw [h10, h9, h8', h7, h6, h5, h4, h3, h2, h1, h0, hs0]
      simp [MachineState.write, MachineState.advance, MachineState.emitMemory, MachineState.initial]
    · rw [h10, h9]; simp [MachineState.write, MachineState.advance, hs9_ev, fixedLoopEvents]
    · rw [h10, h9, h8', h7, h6, h5, h4, h3]
      simp [MachineState.write, MachineState.advance]
    · rw [h10, h9, h8', h7, h6, h5, h4, h3, h2]
      simp [MachineState.write, MachineState.advance]
    · rw [h10, h9, h8', h7, h6, h5, h4, hand]
      simp [MachineState.write, MachineState.advance]
    · rw [h10, h9, h8', h7, h6, h5, hshr]
      simp [MachineState.write, MachineState.advance]
    · rw [h10]; simp [MachineState.write, MachineState.advance]
    · simp [MachineState.write, MachineState.advance]
    · rw [h10, h9]; simp [MachineState.write, MachineState.advance, fullBytesAllOnes]

/-- Tail (`pc 19..29`, conditional on `p.nBits % 8 ≠ 0`) + store & exit (`pc 30..32`). -/
private theorem fixed_tail_and_exit_run (p : Params) (hBound : p.nBits + 7 < 2^32)
    (ptrNoWrap : p.ptrPtr + nBytes p.nBits ≤ 2^64)
    (outNoWrap : p.outPtr + 1 ≤ 2^64)
    (disjoint : p.ptrPtr + nBytes p.nBits ≤ p.outPtr ∨ p.outPtr + 1 ≤ p.ptrPtr)
    (profile : MachineProfile) (O : Oracle) (readByte : Nat → Byte8) (s : MachineState)
    (hpost : FixedPostLoopState p ptrNoWrap readByte s)
    (hOtail : p.nBits % 8 ≠ 0 → O (p.nBits / 8) = .scalar (.bits 8 (readByte (p.nBits / 8)))) :
    let sf := runFrom fixedProgram p profile O (if p.nBits % 8 = 0 then 5 else 14) s
    sf.status = .exited ∧ sf.events = fixedEvents p ptrNoWrap outNoWrap readByte := by
  have h19 : MachineState.tick fixedProgram geometry coord0 profile (memory p) O s =
      s.advance.write 4 (.predicate (integerCompare .eq true (BitVec.ofNat 32 (p.nBits % 8)) 0#32)) :=
    step_cmp_w32 fixedProgram p profile O s .eq true 4 (.register 9) (.immediate (.bits 32 0))
      (BitVec.ofNat 32 (p.nBits % 8)) 0#32
      hpost.running (by rw [hpost.pc_eq]; rfl) (by simp [MachineState.operand, hpost.r9]) rfl
  set s1 := MachineState.tick fixedProgram geometry coord0 profile (memory p) O s
  have hcmp0 : integerCompare .eq true (BitVec.ofNat 32 (p.nBits % 8)) 0#32 = decide (p.nBits % 8 = 0) := by
    simpa [integerCompare] using ofNat32_eq_zero_iff (p.nBits % 8) (by omega)
  have h20 : MachineState.tick fixedProgram geometry coord0 profile (memory p) O s1 =
      if decide (p.nBits % 8 = 0) then { s1.advance with pc := 30 } else s1.advance :=
    step_branch_guard fixedProgram p profile O s1 4 30 (decide (p.nBits % 8 = 0))
      (by rw [h19]; simp [MachineState.write, MachineState.advance, hpost.running])
      (by rw [h19]; simp [MachineState.write, MachineState.advance, hpost.pc_eq]; rfl)
      (by rw [h19, hcmp0]; simp [MachineState.write])
  set s2 := MachineState.tick fixedProgram geometry coord0 profile (memory p) O s1
  by_cases hrem : p.nBits % 8 = 0
  · have hd : decide (p.nBits % 8 = 0) = true := decide_eq_true hrem
    have h20' : s2 = { s1.advance with pc := 30 } := by rw [h20, hd]; rfl
    rw [if_pos hrem]
    have h30 : MachineState.tick fixedProgram geometry coord0 profile (memory p) O s2 =
        s2.advance.write 39 (.bits 64 (BitVec.ofNat 64 p.outPtr)) :=
      step_cvta_global fixedProgram p profile O s2 39 35 (BitVec.ofNat 64 p.outPtr)
        (by rw [h20', h19]; simp [MachineState.write, MachineState.advance, hpost.running])
        (by rw [h20']; rfl)
        (by rw [h20', h19]; simp [MachineState.write, MachineState.advance, hpost.r35])
    set s3 := MachineState.tick fixedProgram geometry coord0 profile (memory p) O s2
    have hres : fixedResultBool p.nBits readByte = fullBytesAllOnes readByte (p.nBits / 8) := by
      simp [fixedResultBool, hrem]
    have h31 : MachineState.tick fixedProgram geometry coord0 profile (memory p) O s3 =
        (s3.emitMemory geometry coord0
          ⟨.gpuThread thread0, .store, ⟨.weak, none, .generic⟩, none,
            some (globalOutByteAccess p outNoWrap ((if fullBytesAllOnes readByte (p.nBits / 8) then 1#32 else 0#32).setWidth 8))⟩).advance :=
      step_storeByte fixedProgram p outNoWrap disjoint profile O s3 29 39 32 (Or.inr rfl)
        (if fullBytesAllOnes readByte (p.nBits / 8) then 1#32 else 0#32)
        (by rw [h30, h20', h19]; simp [MachineState.write, MachineState.advance, hpost.running])
        (by rw [h30, h20']; rfl)
        (by rw [h30, h20', h19]; simp [MachineState.write, MachineState.advance, hpost.r29])
        (by rw [h30]; simp [MachineState.write])
    set s4 := MachineState.tick fixedProgram geometry coord0 profile (memory p) O s3
    have h32 : MachineState.tick fixedProgram geometry coord0 profile (memory p) O s4 =
        { s4.advance with status := .exited, events := s4.events ++ [exitEvent s4.instruction] } :=
      step_exit fixedProgram p profile O s4
        (by rw [h31, h30, h20', h19]; simp [MachineState.write, MachineState.advance, MachineState.emitMemory, hpost.running])
        (by rw [h31, h30, h20']; rfl)
    have hrun5 : runFrom fixedProgram p profile O 5 s =
        MachineState.tick fixedProgram geometry coord0 profile (memory p) O s4 := rfl
    rw [hrun5, h32]
    refine ⟨rfl, ?_⟩
    rw [h31, h30, h20', h19]
    simp only [MachineState.write, MachineState.advance, MachineState.emitMemory, hpost.ev_eq,
      hpost.inst_eq, fixedEvents, hrem, dite_true, List.append_nil, List.append_assoc,
      fixedStoreInst, fixedExitInst, ite_true, bool32_setWidth8, hres]
    rfl
  · have hd : decide (p.nBits % 8 = 0) = false := decide_eq_false hrem
    have h20' : s2 = s1.advance := by rw [h20, hd]; rfl
    rw [if_neg hrem]
    have h21 : MachineState.tick fixedProgram geometry coord0 profile (memory p) O s2 =
        s2.advance.write 22 (.bits 32 (BitVec.ofNat 32 4294967295)) :=
      step_mov_u32_imm fixedProgram p profile O s2 22 (BitVec.ofNat 32 4294967295)
        (by rw [h20', h19]; simp [MachineState.write, MachineState.advance, hpost.running])
        (by rw [h20', h19]; simp [MachineState.write, MachineState.advance, hpost.pc_eq]; rfl)
    set s3 := MachineState.tick fixedProgram geometry coord0 profile (memory p) O s2
    have h22 : MachineState.tick fixedProgram geometry coord0 profile (memory p) O s3 =
        s3.advance.write 23 (.bits 32 (integerShift true false (BitVec.ofNat 32 4294967295) (BitVec.ofNat 32 (p.nBits % 8)))) :=
      step_shift_w32 fixedProgram p profile O s3 true false 23 (.register 22) (.register 9)
        (BitVec.ofNat 32 4294967295) (BitVec.ofNat 32 (p.nBits % 8))
        (by rw [h21, h20', h19]; simp [MachineState.write, MachineState.advance, hpost.running])
        (by rw [h21, h20', h19]; simp [MachineState.write, MachineState.advance, hpost.pc_eq]; rfl)
        (by rw [h21]; simp [MachineState.operand, MachineState.write])
        (by rw [h21, h20', h19]; simp [MachineState.operand, MachineState.write, MachineState.advance, hpost.r9])
    set s4 := MachineState.tick fixedProgram geometry coord0 profile (memory p) O s3
    have h23 : MachineState.tick fixedProgram geometry coord0 profile (memory p) O s4 =
        s4.advance.write 24 (.bits 32 (tailMask32 (p.nBits % 8))) := by
      rw [← integerShift_tailMask (p.nBits % 8) (Nat.mod_lt _ (by decide))]
      exact step_bitNot_w32 fixedProgram p profile O s4 24 23 _
        (by rw [h22, h21, h20', h19]; simp [MachineState.write, MachineState.advance, hpost.running])
        (by rw [h22, h21, h20', h19]; simp [MachineState.write, MachineState.advance, hpost.pc_eq]; rfl)
        (by rw [h22]; simp [MachineState.write])
    set s5 := MachineState.tick fixedProgram geometry coord0 profile (memory p) O s4
    have h24 : MachineState.tick fixedProgram geometry coord0 profile (memory p) O s5 =
        s5.advance.write 37 (.bits 64 (BitVec.ofNat 64 (p.nBits / 8))) := by
      rw [← ofNat32_setWidth64 (p.nBits / 8) (by omega)]
      exact step_cvt_u64_u32 fixedProgram p profile O s5 37 10 (BitVec.ofNat 32 (p.nBits / 8))
        (by rw [h23, h22, h21, h20', h19]; simp [MachineState.write, MachineState.advance, hpost.running])
        (by rw [h23, h22, h21, h20', h19]; simp [MachineState.write, MachineState.advance, hpost.pc_eq]; rfl)
        (by rw [h23, h22, h21, h20', h19]; simp [MachineState.write, MachineState.advance, hpost.r10])
    set s6 := MachineState.tick fixedProgram geometry coord0 profile (memory p) O s5
    have h25 : MachineState.tick fixedProgram geometry coord0 profile (memory p) O s6 =
        s6.advance.write 38 (.bits 64 (BitVec.ofNat 64 (p.ptrPtr + p.nBits / 8))) := by
      rw [← ofNat64_add]
      exact step_add_w64 fixedProgram p profile O s6 38 (.register 32) (.register 37)
        (BitVec.ofNat 64 p.ptrPtr) (BitVec.ofNat 64 (p.nBits / 8))
        (by rw [h24, h23, h22, h21, h20', h19]; simp [MachineState.write, MachineState.advance, hpost.running])
        (by rw [h24, h23, h22, h21, h20', h19]; simp [MachineState.write, MachineState.advance, hpost.pc_eq]; rfl)
        (by rw [h24, h23, h22, h21, h20', h19]; simp [MachineState.operand, MachineState.write, MachineState.advance, hpost.r32])
        (by rw [h24]; simp [MachineState.operand, MachineState.write])
    set s7 := MachineState.tick fixedProgram geometry coord0 profile (memory p) O s6
    have htk : p.nBits / 8 < nBytes p.nBits := by unfold nBytes; omega
    have h26 : MachineState.tick fixedProgram geometry coord0 profile (memory p) O s7 =
        ({ (s7.emitMemory geometry coord0
            ⟨.gpuThread thread0, .load, ⟨.weak, none, .generic⟩,
              some (globalInByteAccess p ptrNoWrap (p.nBits / 8) htk (readByte (p.nBits / 8))), none⟩).advance
          with query := s7.query + 1 }).write 25 (.bits 32 ((readByte (p.nBits / 8)).setWidth 32)) :=
      step_loadByte_forward fixedProgram p ptrNoWrap profile O s7 25 38 32 (Or.inr rfl)
        (p.nBits / 8) htk (readByte (p.nBits / 8))
        (by rw [h25, h24, h23, h22, h21, h20', h19]; simp [MachineState.write, MachineState.advance, hpost.running])
        (by rw [h25, h24, h23, h22, h21, h20', h19]; simp [MachineState.write, MachineState.advance, hpost.pc_eq]; rfl)
        (by rw [h25]; simp [MachineState.write])
        (by rw [h25, h24, h23, h22, h21, h20', h19]
            simp only [MachineState.write, MachineState.advance, hpost.query_eq]; exact hOtail hrem)
    set s8 := MachineState.tick fixedProgram geometry coord0 profile (memory p) O s7
    have h27 : MachineState.tick fixedProgram geometry coord0 profile (memory p) O s8 =
        s8.advance.write 26 (.bits 32 ((readByte (p.nBits / 8)).setWidth 32 &&& tailMask32 (p.nBits % 8))) :=
      step_bitAnd_w32 fixedProgram p profile O s8 26 (.register 25) (.register 24)
        ((readByte (p.nBits / 8)).setWidth 32) (tailMask32 (p.nBits % 8))
        (by rw [h26, h25, h24, h23, h22, h21, h20', h19]
            simp [MachineState.write, MachineState.advance, MachineState.emitMemory, hpost.running])
        (by rw [h26, h25, h24, h23, h22, h21, h20', h19]
            simp [MachineState.write, MachineState.advance, MachineState.emitMemory, hpost.pc_eq]; rfl)
        (by rw [h26]; simp [MachineState.operand, MachineState.write])
        (by rw [h26, h25, h24, h23]; simp [MachineState.operand, MachineState.write, MachineState.advance, MachineState.emitMemory])
    set s9 := MachineState.tick fixedProgram geometry coord0 profile (memory p) O s8
    let tailOk : Bool := ((readByte (p.nBits / 8)).setWidth 32 &&& tailMask32 (p.nBits % 8) == tailMask32 (p.nBits % 8))
    have h28 : MachineState.tick fixedProgram geometry coord0 profile (memory p) O s9 =
        s9.advance.write 5 (.predicate tailOk) :=
      step_cmp_w32 fixedProgram p profile O s9 .eq true 5 (.register 26) (.register 24)
        ((readByte (p.nBits / 8)).setWidth 32 &&& tailMask32 (p.nBits % 8)) (tailMask32 (p.nBits % 8))
        (by rw [h27, h26, h25, h24, h23, h22, h21, h20', h19]
            simp [MachineState.write, MachineState.advance, MachineState.emitMemory, hpost.running])
        (by rw [h27, h26, h25, h24, h23, h22, h21, h20', h19]
            simp [MachineState.write, MachineState.advance, MachineState.emitMemory, hpost.pc_eq]; rfl)
        (by rw [h27]; simp [MachineState.operand, MachineState.write])
        (by rw [h27, h26, h25, h24, h23]; simp [MachineState.operand, MachineState.write, MachineState.advance, MachineState.emitMemory])
    set s10 := MachineState.tick fixedProgram geometry coord0 profile (memory p) O s9
    have hres : fixedResultBool p.nBits readByte = (fullBytesAllOnes readByte (p.nBits / 8) && tailOk) := by
      simp [fixedResultBool, hrem, tailOk]
    have hsel : (if tailOk then (if fullBytesAllOnes readByte (p.nBits / 8) then 1#32 else 0#32) else 0#32) =
        (if fixedResultBool p.nBits readByte then 1#32 else 0#32) := by
      rw [hres]; cases fullBytesAllOnes readByte (p.nBits / 8) <;> cases tailOk <;> rfl
    have h29 : MachineState.tick fixedProgram geometry coord0 profile (memory p) O s10 =
        s10.advance.write 29 (.bits 32 (if fixedResultBool p.nBits readByte then 1#32 else 0#32)) := by
      rw [← hsel]
      exact step_selp_b32 fixedProgram p profile O s10 29 (.register 29) (.immediate (.bits 32 0)) 5
        (if fullBytesAllOnes readByte (p.nBits / 8) then 1#32 else 0#32) 0#32 tailOk
        (by rw [h28, h27, h26, h25, h24, h23, h22, h21, h20', h19]
            simp [MachineState.write, MachineState.advance, MachineState.emitMemory, hpost.running])
        (by rw [h28, h27, h26, h25, h24, h23, h22, h21, h20', h19]
            simp [MachineState.write, MachineState.advance, MachineState.emitMemory, hpost.pc_eq]; rfl)
        (by rw [h28, h27, h26, h25, h24, h23, h22, h21, h20', h19]
            simp [MachineState.operand, MachineState.write, MachineState.advance, MachineState.emitMemory, hpost.r29])
        rfl (by rw [h28]; simp [MachineState.write])
    set s11 := MachineState.tick fixedProgram geometry coord0 profile (memory p) O s10
    have h30 : MachineState.tick fixedProgram geometry coord0 profile (memory p) O s11 =
        s11.advance.write 39 (.bits 64 (BitVec.ofNat 64 p.outPtr)) :=
      step_cvta_global fixedProgram p profile O s11 39 35 (BitVec.ofNat 64 p.outPtr)
        (by rw [h29, h28, h27, h26, h25, h24, h23, h22, h21, h20', h19]
            simp [MachineState.write, MachineState.advance, MachineState.emitMemory, hpost.running])
        (by rw [h29, h28, h27, h26, h25, h24, h23, h22, h21, h20', h19]
            simp [MachineState.write, MachineState.advance, MachineState.emitMemory, hpost.pc_eq]; rfl)
        (by rw [h29, h28, h27, h26, h25, h24, h23, h22, h21, h20', h19]
            simp [MachineState.write, MachineState.advance, MachineState.emitMemory, hpost.r35])
    set s12 := MachineState.tick fixedProgram geometry coord0 profile (memory p) O s11
    have h31 : MachineState.tick fixedProgram geometry coord0 profile (memory p) O s12 =
        (s12.emitMemory geometry coord0
          ⟨.gpuThread thread0, .store, ⟨.weak, none, .generic⟩, none,
            some (globalOutByteAccess p outNoWrap ((if fixedResultBool p.nBits readByte then 1#32 else 0#32).setWidth 8))⟩).advance :=
      step_storeByte fixedProgram p outNoWrap disjoint profile O s12 29 39 32 (Or.inr rfl)
        (if fixedResultBool p.nBits readByte then 1#32 else 0#32)
        (by rw [h30, h29, h28, h27, h26, h25, h24, h23, h22, h21, h20', h19]
            simp [MachineState.write, MachineState.advance, MachineState.emitMemory, hpost.running])
        (by rw [h30, h29, h28, h27, h26, h25, h24, h23, h22, h21, h20', h19]
            simp [MachineState.write, MachineState.advance, MachineState.emitMemory, hpost.pc_eq]; rfl)
        (by rw [h30, h29]; simp [MachineState.write, MachineState.advance])
        (by rw [h30]; simp [MachineState.write])
    set s13 := MachineState.tick fixedProgram geometry coord0 profile (memory p) O s12
    have h32 : MachineState.tick fixedProgram geometry coord0 profile (memory p) O s13 =
        { s13.advance with status := .exited, events := s13.events ++ [exitEvent s13.instruction] } :=
      step_exit fixedProgram p profile O s13
        (by rw [h31, h30, h29, h28, h27, h26, h25, h24, h23, h22, h21, h20', h19]
            simp [MachineState.write, MachineState.advance, MachineState.emitMemory, hpost.running])
        (by rw [h31, h30, h29, h28, h27, h26, h25, h24, h23, h22, h21, h20', h19]
            simp [MachineState.write, MachineState.advance, MachineState.emitMemory, hpost.pc_eq]; rfl)
    have hrun14 : runFrom fixedProgram p profile O 14 s =
        MachineState.tick fixedProgram geometry coord0 profile (memory p) O s13 := rfl
    rw [hrun14, h32]
    refine ⟨rfl, ?_⟩
    rw [h31, h30, h29, h28, h27, h26, h25, h24, h23, h22, h21, h20', h19]
    simp only [MachineState.write, MachineState.advance, MachineState.emitMemory, hpost.ev_eq,
      hpost.inst_eq, fixedEvents, hrem, dite_false, List.append_assoc,
      fixedTailLoadInst, fixedStoreInst, fixedExitInst, ite_false, bool32_setWidth8]
    rfl

/-! ### Top-Level Forward & Backward Fixed Trace Theorems -/

/-- Forward execution of `fixedProgram` for arbitrary runtime `p.nBits` and any oracle matching `readByte`. -/
theorem fixed_run_forward (p : Params) (hBound : p.nBits + 7 < 2^32)
    (ptrNoWrap : p.ptrPtr + nBytes p.nBits ≤ 2^64)
    (outNoWrap : p.outPtr + 1 ≤ 2^64)
    (disjoint : p.ptrPtr + nBytes p.nBits ≤ p.outPtr ∨ p.outPtr + 1 ≤ p.ptrPtr)
    (profile : MachineProfile) (O : Oracle) (readByte : Nat → Byte8)
    (hO : ∀ k, k < nBytes p.nBits → O k = .scalar (.bits 8 (readByte k))) :
    let sf := MachineState.run fixedProgram geometry coord0 profile (memory p) O (fixedFuel p.nBits)
    sf.status = .exited ∧ sf.events = fixedEvents p ptrNoWrap outNoWrap readByte := by
  unfold fixedFuel
  rw [run_add_eq]
  have hpro := fixed_prologue_run p hBound ptrNoWrap profile O readByte
  have hpost : FixedPostLoopState p ptrNoWrap readByte
      (MachineState.run fixedProgram geometry coord0 profile (memory p) O
        (if p.nBits / 8 = 0 then 9 else 12 + 7 * (p.nBits / 8))) := by
    by_cases hz : p.nBits / 8 = 0
    · rw [if_pos hz] at hpro ⊢; exact hpro
    · rw [if_neg hz] at hpro ⊢
      rw [run_add_eq]
      exact fixed_loop_run p hBound ptrNoWrap profile O readByte (p.nBits / 8) 0 _
        (by omega) (by omega) hpro (fun k _ hk => hO k (by unfold nBytes; omega))
  exact fixed_tail_and_exit_run p hBound ptrNoWrap outNoWrap disjoint profile O readByte _ hpost
    (fun hrem => hO (p.nBits / 8) (by unfold nBytes; omega))

private theorem evalLoad_preserves_running (s sL : MachineState) (p : Params) (O : Oracle)
    (ld : ScalarLoad) (hr : s.status = .running)
    (hl : s.evalLoad geometry coord0 (memory p) O ld = .ok sL) :
    sL.status = .running := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, heq⟩ :=
    MachineState.evalLoad_data_provenance s sL geometry coord0 (memory p) O ld hl
  rw [heq, MachineState.writeMemoryValue_status]
  simp [MachineState.advance, MachineState.emitMemory, hr]

private theorem evalRegisterLoad_preserves_running (s st : MachineState) (p : Params) (O : Oracle)
    (spec : RegisterScalarLoad) (hr : s.status = .running)
    (he : s.evalRegisterLoad geometry coord0 (memory p) O spec = .ok st) :
    st.status = .running := by
  unfold MachineState.evalRegisterLoad at he
  cases hl : s.evalLoad geometry coord0 (memory p) O spec.load with
  | error e => rw [hl] at he; simp [bind, Except.bind] at he
  | ok sL =>
    rw [hl] at he
    have hsL := evalLoad_preserves_running s sL p O spec.load hr hl
    simp only [bind, Except.bind, pure, Except.pure] at he
    cases hreg : sL.registers spec.load.dst with
    | none => rw [hreg] at he; cases he
    | some v =>
      rw [hreg] at he
      dsimp only at he
      cases hlr : MachineState.loadRegisterValue spec.load.type spec.registerWidth v with
      | error e => rw [hlr] at he; cases he
      | ok w =>
        rw [hlr] at he; injection he with hst_eq
        rw [← hst_eq]
        simp only [MachineState.writeDeclaredMemoryValue]
        split_ifs <;> simp [MachineState.writeMemoryValue_status, MachineState.write, hsL]

/-- Backward trace extraction: from ANY terminating execution of `fixedProgram` with arbitrary `O` and `fuel`,
extracts `readByte : Nat → Byte8` returned by `O` on `[0 .. nBytes p.nBits - 1]` and proves the exact event trace! -/
theorem fixed_run_backward (p : Params) (hBound : p.nBits + 7 < 2^32)
    (ptrNoWrap : p.ptrPtr + nBytes p.nBits ≤ 2^64)
    (outNoWrap : p.outPtr + 1 ≤ 2^64)
    (disjoint : p.ptrPtr + nBytes p.nBits ≤ p.outPtr ∨ p.outPtr + 1 ≤ p.ptrPtr)
    (profile : MachineProfile) (O : Oracle) (fuel : Nat)
    (hexit : (MachineState.run fixedProgram geometry coord0 profile (memory p) O fuel).status = .exited) :
    ∃ readByte : Nat → Byte8,
      (∀ k, k < nBytes p.nBits → O k = .scalar (.bits 8 (readByte k))) ∧
      (MachineState.run fixedProgram geometry coord0 profile (memory p) O fuel).events =
        fixedEvents p ptrNoWrap outNoWrap readByte := by
  let readByte : Nat → Byte8 := fun k =>
    match O k with
    | .scalar (.bits 8 b) => b
    | _ => 0#8
  have hO_of_ok : ∀ k, (∃ b : Byte8, O k = .scalar (.bits 8 b)) → O k = .scalar (.bits 8 (readByte k)) := by
    rintro k ⟨b, hb⟩; simp [readByte, hb]
  have hno_fault : ∀ m, m ≤ fuel →
      ∀ e, (MachineState.run fixedProgram geometry coord0 profile (memory p) O m).status ≠ .fault e := by
    intro m hm e hfe
    exact MachineState.exited_run_no_fault_prefix fixedProgram geometry coord0 profile (memory p) O
      fuel hexit m hm e hfe
  have hlt_fuel : ∀ m, m ≤ fuel →
      (MachineState.run fixedProgram geometry coord0 profile (memory p) O m).status = .running → m < fuel := by
    intro m hm hr
    by_cases h : m = fuel
    · subst h; rw [hr] at hexit; cases hexit
    · omega
  have hloop_all : ∀ b, b ≤ p.nBits / 8 →
      (∀ k, k < b → O k = .scalar (.bits 8 (readByte k))) ∧
      (0 < p.nBits / 8 → 12 + 7 * b ≤ fuel) := by
    intro b
    induction b with
    | zero =>
      intro _
      refine ⟨fun _ h => by omega, fun hpos => ?_⟩
      have hpro := fixed_prologue_run p hBound ptrNoWrap profile O readByte
      rw [if_neg (by omega)] at hpro
      by_contra hlt
      have : (MachineState.run fixedProgram geometry coord0 profile (memory p) O 12).status = .exited := by
        rw [show 12 = fuel + (12 - fuel) by omega, run_add_eq, runFrom_after_exited _ _ _ _ _ _ hexit]
        exact hexit
      rw [hpro.running] at this; cases this
    | succ b ih =>
      intro hb1
      have ⟨hprev, hle_prev⟩ := ih (by omega)
      have hpos : 0 < p.nBits / 8 := by omega
      have h12b : 12 + 7 * b ≤ fuel := hle_prev hpos
      have hpro := fixed_prologue_run p hBound ptrNoWrap profile O readByte
      rw [if_neg (by omega)] at hpro
      have hinv_b : FixedLoopState p ptrNoWrap readByte
          (MachineState.run fixedProgram geometry coord0 profile (memory p) O (12 + 7 * b)) b := by
        have hreach : ∀ m, m ≤ b → FixedLoopState p ptrNoWrap readByte
            (MachineState.run fixedProgram geometry coord0 profile (memory p) O (12 + 7 * m)) m := by
          intro m
          induction m with
          | zero => intro _; simpa using hpro
          | succ m' ihm =>
            intro hm1
            have hinv' := ihm (by omega)
            have hstep := fixed_loop_one_iter p hBound ptrNoWrap profile O readByte _ m' (by omega) hinv'
              (hprev m' (by omega))
            have hlt' : m' + 1 < p.nBits / 8 := by omega
            rw [show 12 + 7 * (m' + 1) = (12 + 7 * m') + 7 by omega, run_add_eq]
            simpa [hlt'] using hstep
        exact hreach b (le_refl _)
      have hlt_b : 12 + 7 * b < fuel := hlt_fuel (12 + 7 * b) h12b hinv_b.running
      set sb := MachineState.run fixedProgram geometry coord0 profile (memory p) O (12 + 7 * b)
      have hstep1_not_fault : (MachineState.tick fixedProgram geometry coord0 profile (memory p) O sb).status = .running := by
        have hrun1 : MachineState.run fixedProgram geometry coord0 profile (memory p) O (12 + 7 * b + 1) =
            MachineState.tick fixedProgram geometry coord0 profile (memory p) O sb := rfl
        cases hst : (MachineState.tick fixedProgram geometry coord0 profile (memory p) O sb).status with
        | running => rfl
        | fault e =>
          exfalso; exact hno_fault (12 + 7 * b + 1) (by omega) e (by rw [hrun1, hst])
        | exited =>
          exfalso
          simp only [MachineState.tick, hinv_b.running, show fixedProgram[sb.pc]? =
            some ⟨none, .registerMemory (.load ⟨⟨.unsigned .w8, .global, ⟨.weak, none, .generic⟩, 7, ⟨.register 40, 0⟩⟩, 16⟩)⟩
            from by rw [hinv_b.pc_eq]; rfl, MachineState.step, MachineState.evalOpcode,
            MachineState.evalRegisterMemory] at hst
          cases he : sb.evalRegisterLoad geometry coord0 (memory p) O _ with
          | error e => rw [he] at hst; cases hst
          | ok st =>
            rw [he] at hst
            have hst_run := evalRegisterLoad_preserves_running sb st p O _ hinv_b.running he
            simp [hst_run] at hst
      have ⟨bb, hOb, _⟩ := step_loadByte_backward fixedProgram p ptrNoWrap profile O sb 7 40 16
        (Or.inl rfl) b (by unfold nBytes; omega) hinv_b.running (by rw [hinv_b.pc_eq]; rfl)
        hinv_b.r40 hstep1_not_fault
      rw [hinv_b.query_eq] at hOb
      have hOb' : O b = .scalar (.bits 8 (readByte b)) := hO_of_ok b ⟨bb, hOb⟩
      have hstep7 := fixed_loop_one_iter p hBound ptrNoWrap profile O readByte sb b (by omega) hinv_b hOb'
      have hrun7_running : (MachineState.run fixedProgram geometry coord0 profile (memory p) O
          (12 + 7 * (b + 1))).status = .running := by
        rw [show 12 + 7 * (b + 1) = (12 + 7 * b) + 7 by omega, run_add_eq]
        split_ifs at hstep7 with hlt7
        · exact hstep7.running
        · exact hstep7.running
      refine ⟨?_, fun _ => ?_⟩
      · intro k hk
        by_cases hkb : k < b
        · exact hprev k hkb
        · have : k = b := by omega
          subst this; exact hOb'
      · by_contra hltf
        have h1 : (MachineState.run fixedProgram geometry coord0 profile (memory p) O
            (12 + 7 * (b + 1))).status = .exited := by
          rw [show 12 + 7 * (b + 1) = fuel + (12 + 7 * (b + 1) - fuel) by omega, run_add_eq,
            runFrom_after_exited _ _ _ _ _ _ hexit]
          exact hexit
        rw [hrun7_running] at h1; cases h1
  have ⟨hO_loop, _⟩ := hloop_all (p.nBits / 8) (le_refl _)
  have hO_all : ∀ k, k < nBytes p.nBits → O k = .scalar (.bits 8 (readByte k)) := by
    intro k hk
    by_cases hkl : k < p.nBits / 8
    · exact hO_loop k hkl
    · have hrem : p.nBits % 8 ≠ 0 := by unfold nBytes at hk; omega
      have hkeq : k = p.nBits / 8 := by unfold nBytes at hk; omega
      subst hkeq
      let mPre := if p.nBits / 8 = 0 then 9 else 12 + 7 * (p.nBits / 8)
      have hpost : FixedPostLoopState p ptrNoWrap readByte
          (MachineState.run fixedProgram geometry coord0 profile (memory p) O mPre) := by
        have hpro := fixed_prologue_run p hBound ptrNoWrap profile O readByte
        dsimp only [mPre]
        by_cases hz : p.nBits / 8 = 0
        · rw [if_pos hz] at hpro ⊢; exact hpro
        · rw [if_neg hz] at hpro ⊢
          rw [run_add_eq]
          exact fixed_loop_run p hBound ptrNoWrap profile O readByte (p.nBits / 8) 0 _
            (by omega) (by omega) hpro (fun j _ hj => hO_loop j hj)
      set sp := MachineState.run fixedProgram geometry coord0 profile (memory p) O mPre
      have h19 : MachineState.tick fixedProgram geometry coord0 profile (memory p) O sp =
          sp.advance.write 4 (.predicate (decide (p.nBits % 8 = 0))) := by
        have := step_cmp_w32 fixedProgram p profile O sp .eq true 4 (.register 9) (.immediate (.bits 32 0))
          (BitVec.ofNat 32 (p.nBits % 8)) 0#32
          hpost.running (by rw [hpost.pc_eq]; rfl) (by simp [MachineState.operand, hpost.r9]) rfl
        simpa [integerCompare, ofNat32_eq_zero_iff (p.nBits % 8) (by omega)] using this
      set s1 := MachineState.tick fixedProgram geometry coord0 profile (memory p) O sp
      have h20 : MachineState.tick fixedProgram geometry coord0 profile (memory p) O s1 = s1.advance := by
        have := step_branch_guard fixedProgram p profile O s1 4 30 false
          (by rw [h19]; simp [MachineState.write, MachineState.advance, hpost.running])
          (by rw [h19]; simp [MachineState.write, MachineState.advance, hpost.pc_eq]; rfl)
          (by rw [h19, decide_eq_false hrem]; simp [MachineState.write])
        simpa using this
      set s2 := MachineState.tick fixedProgram geometry coord0 profile (memory p) O s1
      have h21 : MachineState.tick fixedProgram geometry coord0 profile (memory p) O s2 =
          s2.advance.write 22 (.bits 32 (BitVec.ofNat 32 4294967295)) :=
        step_mov_u32_imm fixedProgram p profile O s2 22 (BitVec.ofNat 32 4294967295)
          (by rw [h20, h19]; simp [MachineState.write, MachineState.advance, hpost.running])
          (by rw [h20, h19]; simp [MachineState.write, MachineState.advance, hpost.pc_eq]; rfl)
      set s3 := MachineState.tick fixedProgram geometry coord0 profile (memory p) O s2
      have h22 : MachineState.tick fixedProgram geometry coord0 profile (memory p) O s3 =
          s3.advance.write 23 (.bits 32 (integerShift true false (BitVec.ofNat 32 4294967295) (BitVec.ofNat 32 (p.nBits % 8)))) :=
        step_shift_w32 fixedProgram p profile O s3 true false 23 (.register 22) (.register 9)
          (BitVec.ofNat 32 4294967295) (BitVec.ofNat 32 (p.nBits % 8))
          (by rw [h21, h20, h19]; simp [MachineState.write, MachineState.advance, hpost.running])
          (by rw [h21, h20, h19]; simp [MachineState.write, MachineState.advance, hpost.pc_eq]; rfl)
          (by rw [h21]; simp [MachineState.operand, MachineState.write])
          (by rw [h21, h20, h19]; simp [MachineState.operand, MachineState.write, MachineState.advance, hpost.r9])
      set s4 := MachineState.tick fixedProgram geometry coord0 profile (memory p) O s3
      have h23 : MachineState.tick fixedProgram geometry coord0 profile (memory p) O s4 =
          s4.advance.write 24 (.bits 32 (tailMask32 (p.nBits % 8))) := by
        rw [← integerShift_tailMask (p.nBits % 8) (Nat.mod_lt _ (by decide))]
        exact step_bitNot_w32 fixedProgram p profile O s4 24 23 _
          (by rw [h22, h21, h20, h19]; simp [MachineState.write, MachineState.advance, hpost.running])
          (by rw [h22, h21, h20, h19]; simp [MachineState.write, MachineState.advance, hpost.pc_eq]; rfl)
          (by rw [h22]; simp [MachineState.write])
      set s5 := MachineState.tick fixedProgram geometry coord0 profile (memory p) O s4
      have h24 : MachineState.tick fixedProgram geometry coord0 profile (memory p) O s5 =
          s5.advance.write 37 (.bits 64 (BitVec.ofNat 64 (p.nBits / 8))) := by
        rw [← ofNat32_setWidth64 (p.nBits / 8) (by omega)]
        exact step_cvt_u64_u32 fixedProgram p profile O s5 37 10 (BitVec.ofNat 32 (p.nBits / 8))
          (by rw [h23, h22, h21, h20, h19]; simp [MachineState.write, MachineState.advance, hpost.running])
          (by rw [h23, h22, h21, h20, h19]; simp [MachineState.write, MachineState.advance, hpost.pc_eq]; rfl)
          (by rw [h23, h22, h21, h20, h19]; simp [MachineState.write, MachineState.advance, hpost.r10])
      set s6 := MachineState.tick fixedProgram geometry coord0 profile (memory p) O s5
      have h25 : MachineState.tick fixedProgram geometry coord0 profile (memory p) O s6 =
          s6.advance.write 38 (.bits 64 (BitVec.ofNat 64 (p.ptrPtr + p.nBits / 8))) := by
        rw [← ofNat64_add]
        exact step_add_w64 fixedProgram p profile O s6 38 (.register 32) (.register 37)
          (BitVec.ofNat 64 p.ptrPtr) (BitVec.ofNat 64 (p.nBits / 8))
          (by rw [h24, h23, h22, h21, h20, h19]; simp [MachineState.write, MachineState.advance, hpost.running])
          (by rw [h24, h23, h22, h21, h20, h19]; simp [MachineState.write, MachineState.advance, hpost.pc_eq]; rfl)
          (by rw [h24, h23, h22, h21, h20, h19]; simp [MachineState.operand, MachineState.write, MachineState.advance, hpost.r32])
          (by rw [h24]; simp [MachineState.operand, MachineState.write])
      set s7 := MachineState.tick fixedProgram geometry coord0 profile (memory p) O s6
      have hs7_eq : MachineState.run fixedProgram geometry coord0 profile (memory p) O (mPre + 7) = s7 := by
        rw [run_add_eq]; rfl
      have hs7_run : s7.status = .running := by
        rw [h25, h24, h23, h22, h21, h20, h19]
        simp [MachineState.write, MachineState.advance, hpost.running]
      have hm7_le : mPre + 7 ≤ fuel := by
        by_contra hltf
        have : s7.status = .exited := by
          rw [← hs7_eq, show mPre + 7 = fuel + (mPre + 7 - fuel) by omega, run_add_eq,
            runFrom_after_exited _ _ _ _ _ _ hexit]
          exact hexit
        rw [hs7_run] at this; cases this
      have hm7_lt : mPre + 7 < fuel := hlt_fuel (mPre + 7) hm7_le (by rw [hs7_eq]; exact hs7_run)
      have hs7_pc : s7.pc = 26 := by
        rw [h25, h24, h23, h22, h21, h20, h19]
        simp [MachineState.write, MachineState.advance, hpost.pc_eq]
      have hs7_q : s7.query = p.nBits / 8 := by
        rw [h25, h24, h23, h22, h21, h20, h19]
        simp [MachineState.write, MachineState.advance, hpost.query_eq]
      have hs7_r38 : s7.registers 38 = some (.bits 64 (BitVec.ofNat 64 (p.ptrPtr + p.nBits / 8))) := by
        rw [h25]; simp [MachineState.write]
      have htick_run : (MachineState.tick fixedProgram geometry coord0 profile (memory p) O s7).status = .running := by
        have hrun1 : MachineState.run fixedProgram geometry coord0 profile (memory p) O (mPre + 7 + 1) =
            MachineState.tick fixedProgram geometry coord0 profile (memory p) O s7 := by
          rw [← hs7_eq]; rfl
        cases hst : (MachineState.tick fixedProgram geometry coord0 profile (memory p) O s7).status with
        | running => rfl
        | fault e => exfalso; exact hno_fault (mPre + 7 + 1) (by omega) e (by rw [hrun1, hst])
        | exited =>
          exfalso
          simp only [MachineState.tick, hs7_run, show fixedProgram[s7.pc]? =
            some ⟨none, .registerMemory (.load ⟨⟨.unsigned .w8, .global, ⟨.weak, none, .generic⟩, 25, ⟨.register 38, 0⟩⟩, 32⟩)⟩
            from by rw [hs7_pc]; rfl, MachineState.step, MachineState.evalOpcode,
            MachineState.evalRegisterMemory] at hst
          cases he : s7.evalRegisterLoad geometry coord0 (memory p) O _ with
          | error e => rw [he] at hst; cases hst
          | ok st =>
            rw [he] at hst
            have hst_run := evalRegisterLoad_preserves_running s7 st p O _ hs7_run he
            simp [hst_run] at hst
      have ⟨bt, hOt, _⟩ := step_loadByte_backward fixedProgram p ptrNoWrap profile O s7 25 38 32
        (Or.inr rfl) (p.nBits / 8) hk hs7_run (by rw [hs7_pc]; rfl) hs7_r38 htick_run
      rw [hs7_q] at hOt
      exact hO_of_ok (p.nBits / 8) ⟨bt, hOt⟩
  have ⟨hf_exit, hf_ev⟩ := fixed_run_forward p hBound ptrNoWrap outNoWrap disjoint profile O readByte hO_all
  refine ⟨readByte, hO_all, ?_⟩
  by_cases hle : fixedFuel p.nBits ≤ fuel
  · rw [show fuel = fixedFuel p.nBits + (fuel - fixedFuel p.nBits) by omega, run_add_eq,
      runFrom_after_exited _ _ _ _ _ _ hf_exit]
    exact hf_ev
  · have h1 : MachineState.run fixedProgram geometry coord0 profile (memory p) O (fixedFuel p.nBits) =
        MachineState.run fixedProgram geometry coord0 profile (memory p) O fuel := by
      rw [show fixedFuel p.nBits = fuel + (fixedFuel p.nBits - fuel) by omega, run_add_eq,
        runFrom_after_exited _ _ _ _ _ _ hexit]
    rw [← h1]
    exact hf_ev

/-! ### Buggy-Program Forward Execution on `N = 8, data 0 = 0x01` Counterexample -/

def buggyDemoParams : Params := demoParams 8
def buggyDemoData : Nat → Byte8 := fun _ => 1#8

def buggyDemoEvents (ptrNoWrap : buggyDemoParams.ptrPtr + nBytes 8 ≤ 2^64)
    (outNoWrap : buggyDemoParams.outPtr + 1 ≤ 2^64) : List (Event SymbolicByte) :=
  [ startEvent
  , paramPtrEvent buggyDemoParams
  , paramNEvent buggyDemoParams
  , paramOutEvent buggyDemoParams
  , loadInByteEvent buggyDemoParams ptrNoWrap 0 (by decide) 12 1#8
  , storeOutByteEvent buggyDemoParams outNoWrap 22 1#8
  , exitEvent 23 ]

theorem buggy_demo_forward (profile : MachineProfile) (O : Oracle)
    (hO0 : O 0 = .scalar (.bits 8 1#8)) :
    let ptrNoWrap : buggyDemoParams.ptrPtr + nBytes 8 ≤ 2^64 := by decide
    let outNoWrap : buggyDemoParams.outPtr + 1 ≤ 2^64 := by decide
    let sf := MachineState.run buggyProgram geometry coord0 profile (memory buggyDemoParams) O 23
    sf.status = .exited ∧ sf.events = buggyDemoEvents ptrNoWrap outNoWrap := by
  have ptrNoWrap : buggyDemoParams.ptrPtr + nBytes 8 ≤ 2^64 := by decide
  have outNoWrap : buggyDemoParams.outPtr + 1 ≤ 2^64 := by decide
  have disj : buggyDemoParams.ptrPtr + nBytes 8 ≤ buggyDemoParams.outPtr ∨
      buggyDemoParams.outPtr + 1 ≤ buggyDemoParams.ptrPtr := Or.inl (by decide)
  set p := buggyDemoParams
  set s0 := MachineState.initial geometry coord0 with hs0
  have h0 := step_loadParamPtr buggyProgram p profile O s0 27 rfl rfl
  set s1 := MachineState.tick buggyProgram geometry coord0 profile (memory p) O s0
  have h1 := step_loadParamN buggyProgram p profile O s1 17 (by rw [h0]; rfl) (by rw [h0]; rfl)
  set s2 := MachineState.tick buggyProgram geometry coord0 profile (memory p) O s1
  have h2 := step_loadParamOut buggyProgram p profile O s2 28 (by rw [h1, h0]; rfl) (by rw [h1, h0]; rfl)
  set s3 := MachineState.tick buggyProgram geometry coord0 profile (memory p) O s2
  have h3 := step_add_w32 buggyProgram p profile O s3 18 (.register 17) (.immediate (.bits 32 7)) 8#32 7#32
    (by rw [h2, h1, h0]; rfl) (by rw [h2, h1, h0]; rfl)
    (by rw [h2, h1]; simp [MachineState.operand, MachineState.write, MachineState.advance, MachineState.emitMemory, p, buggyDemoParams, demoParams]) rfl
  set s4 := MachineState.tick buggyProgram geometry coord0 profile (memory p) O s3
  have h4 := step_shift_w32 buggyProgram p profile O s4 false false 12 (.register 18) (.immediate (.bits 32 3)) 15#32 3#32
    (by rw [h3, h2, h1, h0]; rfl) (by rw [h3, h2, h1, h0]; rfl)
    (by rw [h3]; simp [MachineState.operand, MachineState.write]) rfl
  set s5 := MachineState.tick buggyProgram geometry coord0 profile (memory p) O s4
  have h5 := step_cmp_w32 buggyProgram p profile O s5 .eq true 1 (.register 12) (.immediate (.bits 32 0)) 1#32 0#32
    (by rw [h4, h3, h2, h1, h0]; rfl) (by rw [h4, h3, h2, h1, h0]; rfl)
    (by rw [h4]; simp [MachineState.operand, MachineState.write]; rfl) rfl
  set s6 := MachineState.tick buggyProgram geometry coord0 profile (memory p) O s5
  have h6 := step_mov_u16_imm buggyProgram p profile O s6 10 1#16
    (by rw [h5, h4, h3, h2, h1, h0]; rfl) (by rw [h5, h4, h3, h2, h1, h0]; rfl)
  set s7 := MachineState.tick buggyProgram geometry coord0 profile (memory p) O s6
  have h7 := step_branch_guard buggyProgram p profile O s7 1 20 false
    (by rw [h6, h5, h4, h3, h2, h1, h0]; rfl)
    (by rw [h6, h5, h4, h3, h2, h1, h0]; rfl)
    (by rw [h6, h5]; simp [MachineState.write, MachineState.advance]; rfl)
  set s8 := MachineState.tick buggyProgram geometry coord0 profile (memory p) O s7
  have h8 := step_cvta_global buggyProgram p profile O s8 30 27 (BitVec.ofNat 64 p.ptrPtr)
    (by rw [h7, h6, h5, h4, h3, h2, h1, h0]; rfl)
    (by rw [h7, h6, h5, h4, h3, h2, h1, h0]; rfl)
    (by rw [h7, h6, h5, h4, h3, h2, h1, h0]; simp [MachineState.write, MachineState.advance, MachineState.emitMemory])
  set s9 := MachineState.tick buggyProgram geometry coord0 profile (memory p) O s8
  have h9 := step_mov_u32_imm buggyProgram p profile O s9 21 0#32
    (by rw [h8, h7, h6, h5, h4, h3, h2, h1, h0]; rfl)
    (by rw [h8, h7, h6, h5, h4, h3, h2, h1, h0]; rfl)
  set s10 := MachineState.tick buggyProgram geometry coord0 profile (memory p) O s9
  have h10 := step_mov_u32_reg buggyProgram p profile O s10 22 21 0#32
    (by rw [h9, h8, h7, h6, h5, h4, h3, h2, h1, h0]; rfl)
    (by rw [h9, h8, h7, h6, h5, h4, h3, h2, h1, h0]; rfl)
    (by rw [h9]; simp [MachineState.write])
  set s11 := MachineState.tick buggyProgram geometry coord0 profile (memory p) O s10
  have h11 := step_loadByte_forward buggyProgram p ptrNoWrap profile O s11 9 30 16 (Or.inl rfl) 0 (by decide) 1#8
    (by rw [h10, h9, h8, h7, h6, h5, h4, h3, h2, h1, h0]; rfl)
    (by rw [h10, h9, h8, h7, h6, h5, h4, h3, h2, h1, h0]; rfl)
    (by rw [h10, h9, h8]; simp [MachineState.write, MachineState.advance])
    (by rw [h10, h9, h8, h7, h6, h5, h4, h3, h2, h1, h0, hs0]
        simpa [MachineState.write, MachineState.advance, MachineState.emitMemory, MachineState.initial] using hO0)
  set s12 := MachineState.tick buggyProgram geometry coord0 profile (memory p) O s11
  have h12 := step_cmpEq_s16_u8 buggyProgram p profile O s12 2 9 1#8 0#8
    (by rw [h11, h10, h9, h8, h7, h6, h5, h4, h3, h2, h1, h0]; rfl)
    (by rw [h11, h10, h9, h8, h7, h6, h5, h4, h3, h2, h1, h0]; rfl)
    (by rw [h11]; simp [MachineState.write])
    (by rw [h11]; simp [MachineState.write])
  set s13 := MachineState.tick buggyProgram geometry coord0 profile (memory p) O s12
  have h13 := step_selp_b32 buggyProgram p profile O s13 22 (.immediate (.bits 32 1)) (.register 22) 2 1#32 0#32 false
    (by rw [h12, h11, h10, h9, h8, h7, h6, h5, h4, h3, h2, h1, h0]; rfl)
    (by rw [h12, h11, h10, h9, h8, h7, h6, h5, h4, h3, h2, h1, h0]; rfl)
    rfl (by rw [h12, h11, h10]; simp [MachineState.operand, MachineState.write, MachineState.advance, MachineState.emitMemory])
    (by rw [h12]; simp [MachineState.write])
  set s14 := MachineState.tick buggyProgram geometry coord0 profile (memory p) O s13
  have h14 := step_add_w64 buggyProgram p profile O s14 30 (.register 30) (.immediate (.bits 64 1)) (BitVec.ofNat 64 p.ptrPtr) 1#64
    (by rw [h13, h12, h11, h10, h9, h8, h7, h6, h5, h4, h3, h2, h1, h0]; rfl)
    (by rw [h13, h12, h11, h10, h9, h8, h7, h6, h5, h4, h3, h2, h1, h0]; rfl)
    (by rw [h13, h12, h11, h10, h9, h8]; simp [MachineState.operand, MachineState.write, MachineState.advance, MachineState.emitMemory]) rfl
  set s15 := MachineState.tick buggyProgram geometry coord0 profile (memory p) O s14
  have h15 := step_add_w32 buggyProgram p profile O s15 21 (.register 21) (.immediate (.bits 32 1)) 0#32 1#32
    (by rw [h14, h13, h12, h11, h10, h9, h8, h7, h6, h5, h4, h3, h2, h1, h0]; rfl)
    (by rw [h14, h13, h12, h11, h10, h9, h8, h7, h6, h5, h4, h3, h2, h1, h0]; rfl)
    (by rw [h14, h13, h12, h11, h10, h9]; simp [MachineState.operand, MachineState.write, MachineState.advance, MachineState.emitMemory]) rfl
  set s16 := MachineState.tick buggyProgram geometry coord0 profile (memory p) O s15
  have h16 := step_cmp_w32 buggyProgram p profile O s16 .lt false 3 (.register 21) (.register 12) 1#32 1#32
    (by rw [h15, h14, h13, h12, h11, h10, h9, h8, h7, h6, h5, h4, h3, h2, h1, h0]; rfl)
    (by rw [h15, h14, h13, h12, h11, h10, h9, h8, h7, h6, h5, h4, h3, h2, h1, h0]; rfl)
    (by rw [h15]; simp [MachineState.operand, MachineState.write])
    (by rw [h15, h14, h13, h12, h11, h10, h9, h8, h7, h6, h5, h4]
        simp [MachineState.operand, MachineState.write, MachineState.advance, MachineState.emitMemory]; rfl)
  set s17 := MachineState.tick buggyProgram geometry coord0 profile (memory p) O s16
  have h17 := step_branch_guard buggyProgram p profile O s17 3 11 false
    (by rw [h16, h15, h14, h13, h12, h11, h10, h9, h8, h7, h6, h5, h4, h3, h2, h1, h0]; rfl)
    (by rw [h16, h15, h14, h13, h12, h11, h10, h9, h8, h7, h6, h5, h4, h3, h2, h1, h0]; rfl)
    (by rw [h16]; simp [MachineState.write]; rfl)
  set s18 := MachineState.tick buggyProgram geometry coord0 profile (memory p) O s17
  have h18 := step_cmp_w32 buggyProgram p profile O s18 .eq true 4 (.register 22) (.immediate (.bits 32 0)) 0#32 0#32
    (by rw [h17, h16, h15, h14, h13, h12, h11, h10, h9, h8, h7, h6, h5, h4, h3, h2, h1, h0]; rfl)
    (by rw [h17, h16, h15, h14, h13, h12, h11, h10, h9, h8, h7, h6, h5, h4, h3, h2, h1, h0]; rfl)
    (by rw [h17, h16, h15, h14, h13]; simp [MachineState.operand, MachineState.write, MachineState.advance]) rfl
  set s19 := MachineState.tick buggyProgram geometry coord0 profile (memory p) O s18
  have h19 := step_selp_u16_imm buggyProgram p profile O s19 10 4 1#16 0#16 true
    (by rw [h18, h17, h16, h15, h14, h13, h12, h11, h10, h9, h8, h7, h6, h5, h4, h3, h2, h1, h0]; rfl)
    (by rw [h18, h17, h16, h15, h14, h13, h12, h11, h10, h9, h8, h7, h6, h5, h4, h3, h2, h1, h0]; rfl)
    (by rw [h18]; simp [MachineState.write]; rfl)
  set s20 := MachineState.tick buggyProgram geometry coord0 profile (memory p) O s19
  have h20 := step_cvta_global buggyProgram p profile O s20 29 28 (BitVec.ofNat 64 p.outPtr)
    (by rw [h19, h18, h17, h16, h15, h14, h13, h12, h11, h10, h9, h8, h7, h6, h5, h4, h3, h2, h1, h0]; rfl)
    (by rw [h19, h18, h17, h16, h15, h14, h13, h12, h11, h10, h9, h8, h7, h6, h5, h4, h3, h2, h1, h0]; rfl)
    (by rw [h19, h18, h17, h16, h15, h14, h13, h12, h11, h10, h9, h8, h7, h6, h5, h4, h3, h2]
        simp [MachineState.write, MachineState.advance, MachineState.emitMemory])
  set s21 := MachineState.tick buggyProgram geometry coord0 profile (memory p) O s20
  have h21 := step_storeByte buggyProgram p outNoWrap disj profile O s21 10 29 16 (Or.inl rfl) 1#16
    (by rw [h20, h19, h18, h17, h16, h15, h14, h13, h12, h11, h10, h9, h8, h7, h6, h5, h4, h3, h2, h1, h0]; rfl)
    (by rw [h20, h19, h18, h17, h16, h15, h14, h13, h12, h11, h10, h9, h8, h7, h6, h5, h4, h3, h2, h1, h0]; rfl)
    (by rw [h20, h19]; simp [MachineState.write, MachineState.advance])
    (by rw [h20]; simp [MachineState.write])
  set s22 := MachineState.tick buggyProgram geometry coord0 profile (memory p) O s21
  have h22 := step_exit buggyProgram p profile O s22
    (by rw [h21, h20, h19, h18, h17, h16, h15, h14, h13, h12, h11, h10, h9, h8, h7, h6, h5, h4, h3, h2, h1, h0]; rfl)
    (by rw [h21, h20, h19, h18, h17, h16, h15, h14, h13, h12, h11, h10, h9, h8, h7, h6, h5, h4, h3, h2, h1, h0]; rfl)
  have hrun23 : MachineState.run buggyProgram geometry coord0 profile (memory p) O 23 =
      MachineState.tick buggyProgram geometry coord0 profile (memory p) O s22 := rfl
  rw [hrun23, h22]
  refine ⟨rfl, ?_⟩
  rw [h21, h20, h19, h18, h17, h16, h15, h14, h13, h12, h11, h10, h9, h8, h7, h6, h5, h4, h3, h2, h1, h0, hs0]
  simp only [MachineState.write, MachineState.advance, MachineState.emitMemory, MachineState.initial,
    buggyDemoEvents, startEvent, paramPtrEvent, paramNEvent, paramOutEvent, loadInByteEvent,
    storeOutByteEvent, exitEvent, List.append_assoc]
  rfl

end Cutlass.Bug0063BitAndReduce
