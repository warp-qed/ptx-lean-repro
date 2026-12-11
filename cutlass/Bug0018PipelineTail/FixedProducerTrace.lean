import cutlass.Bug0018PipelineTail.StepRules

namespace Cutlass.Bug0018PipelineTail
open PTX.Model
set_option maxHeartbeats 400000

def tid0 : Tid := ⟨0, by decide⟩
def tid1 : Tid := ⟨1, by decide⟩

local macro "reg_step" : tactic =>
  `(tactic| (simp only [MachineState.write, MachineState.advance, MachineState.emitMemory,
    put_self, put_ne, ne_eq, Nat.reduceEqDiff, not_false_eq_true,
    Bool.false_eq_true, ↓reduceIte]; try rfl))

noncomputable def runFrom (P : List Instruction) (t : Tid) (profile : MachineProfile) (p : Params) (O : Oracle)
    (s : MachineState) : Nat → MachineState
  | 0 => s
  | n + 1 => MachineState.tick P geometry (coord t) profile (memory p) O (runFrom P t profile p O s n)

theorem runFrom_add (P : List Instruction) (t : Tid) (profile : MachineProfile) (p : Params) (O : Oracle)
    (s : MachineState) (m n : Nat) :
    runFrom P t profile p O s (m + n) = runFrom P t profile p O (runFrom P t profile p O s m) n := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (MachineState.tick P geometry (coord t) profile (memory p) O) ih

theorem run_eq_runFrom (P : List Instruction) (t : Tid) (profile : MachineProfile) (p : Params) (O : Oracle)
    (n : Nat) :
    MachineState.run P geometry (coord t) profile (memory p) O n =
      runFrom P t profile p O (MachineState.initial geometry (coord t)) n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [MachineState.run, runFrom, ih]

theorem run_add_eq_runFrom (P : List Instruction) (t : Tid) (profile : MachineProfile) (p : Params) (O : Oracle)
    (m n : Nat) :
    MachineState.run P geometry (coord t) profile (memory p) O (m + n) =
      runFrom P t profile p O (MachineState.run P geometry (coord t) profile (memory p) O m) n := by
  rw [run_eq_runFrom, run_eq_runFrom, runFrom_add]

theorem tick_load_running_of_exit (P : List Instruction) (p : Params) (profile : MachineProfile)
    (t : Tid) (O : Oracle) (steps n : Nat) (ld : ScalarLoad)
    (hexit : (MachineState.run P geometry (coord t) profile (memory p) O steps).status = .exited)
    (hlt : n < steps)
    (hr : (MachineState.run P geometry (coord t) profile (memory p) O n).status = .running)
    (hf : P[(MachineState.run P geometry (coord t) profile (memory p) O n).pc]? = some ⟨none, .load ld⟩) :
    (MachineState.tick P geometry (coord t) profile (memory p) O
      (MachineState.run P geometry (coord t) profile (memory p) O n)).status = .running := by
  obtain ⟨next, hev, hnext⟩ := MachineState.run_unconditional_load_success_of_exit
    P geometry (coord t) profile (memory p) O steps n ld hexit hlt hr hf
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hn⟩ :=
    MachineState.evalLoad_data_provenance _ next geometry (coord t) (memory p) O ld hev
  change (MachineState.run P geometry (coord t) profile (memory p) O (n + 1)).status = .running
  rw [hnext, hn]
  simp [MachineState.writeMemoryValue, MachineState.writeInteger16, MachineState.emitMemory,
    MachineState.advance, MachineState.write, hr]
  split <;> simp [MachineState.write, hr]

/-! ### Arithmetic Helpers -/

theorem add_neg1_ofNat32 (n : Nat) (h1 : 1 ≤ n) (h2 : n < 2^32) :
    BitVec.ofNat 32 n + 4294967295#32 = BitVec.ofNat 32 (n - 1) := by
  apply BitVec.eq_of_toNat_eq
  have hneg : (4294967295#32 : Word32).toNat = 4294967295 := rfl
  rw [BitVec.toNat_add, hneg, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt h2, Nat.mod_eq_of_lt (by omega : n - 1 < 2^32)]
  have hadd : n + 4294967295 = (n - 1) + 2^32 := by omega
  rw [hadd, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

theorem ofNat32_add_one (n : Nat) (h : n + 1 < 2^32) :
    BitVec.ofNat 32 n + 1#32 = BitVec.ofNat 32 (n + 1) := by
  apply BitVec.eq_of_toNat_eq
  have h1 : (1#32 : Word32).toNat = 1 := rfl
  rw [BitVec.toNat_add, h1, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : n < 2^32), Nat.mod_eq_of_lt h]

theorem ofNat32_shl2 (n : Nat) (h : 4 * n < 2^32) :
    BitVec.ofNat 32 n <<< 2 = BitVec.ofNat 32 (4 * n) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega : n < 2^32), Nat.shiftLeft_eq]
  have h4 : (2 : Nat) ^ 2 = 4 := rfl
  rw [h4, Nat.mul_comm, Nat.mod_eq_of_lt h]

theorem mul_wide_u32_4 (n : Nat) (h : n < 2^30) :
    (BitVec.ofNat 32 n).zeroExtend 64 * (4#32 : Word32).zeroExtend 64 =
      BitVec.ofNat 64 (4 * n) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_mul, BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega : n < 2^32),
      Nat.mod_eq_of_lt (by omega : n < 2^64),
      Nat.mod_eq_of_lt (by decide : 4 < 2^32),
      Nat.mod_eq_of_lt (by decide : 4 < 2^64),
      Nat.mod_eq_of_lt (by omega : n * 4 < 2^64),
      Nat.mod_eq_of_lt (by omega : 4 * n < 2^64)]
  omega

theorem addr64_add_4i (base i : Nat) (h : base + 4 * i < 2^64) :
    BitVec.ofNat 64 base + BitVec.ofNat 64 (4 * i) = BitVec.ofNat 64 (base + 4 * i) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : base < 2^64),
    Nat.mod_eq_of_lt (by omega : 4 * i < 2^64), Nat.mod_eq_of_lt h]

theorem cmp_eq_s32_zero (n : Nat) (h : n < 2^32) :
    integerCompare .eq true (BitVec.ofNat 32 n) 0#32 = decide (n = 0) := by
  simp only [integerCompare]
  by_cases hn : n = 0
  · subst hn; rfl
  · simp only [hn, decide_false, beq_eq_false_iff_ne]
    intro heq
    have := congrArg BitVec.toNat heq
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h] at this
    exact hn this

theorem cmp_ne_s32_zero (n : Nat) (h : n < 2^32) :
    integerCompare .ne true (BitVec.ofNat 32 n) 0#32 = decide (n ≠ 0) := by
  simp only [integerCompare]
  by_cases hn : n = 0
  · subst hn; rfl
  · simp only [hn, ne_eq, not_false_eq_true, decide_true, bne_iff_ne]
    intro heq
    have := congrArg BitVec.toNat heq
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h] at this
    exact hn this

theorem cmp_ne_s32_one (n : Nat) (h : n < 2^32) :
    integerCompare .ne true (BitVec.ofNat 32 n) 1#32 = decide (n ≠ 1) := by
  simp only [integerCompare]
  by_cases hn : n = 1
  · subst hn; rfl
  · simp only [hn, ne_eq, not_false_eq_true, decide_true, bne_iff_ne]
    intro heq
    have := congrArg BitVec.toNat heq
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h] at this
    exact hn this

theorem cmp_lt_u32_ofNat (a b : Nat) (ha : a < 2^32) (hb : b < 2^32) :
    integerCompare .lt false (BitVec.ofNat 32 a) (BitVec.ofNat 32 b) = decide (a < b) := by
  simp only [integerCompare, Bool.false_eq_true, ↓reduceIte, BitVec.ult, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]

theorem cmp_gt_u32_ofNat (a b : Nat) (ha : a < 2^32) (hb : b < 2^32) :
    integerCompare .gt false (BitVec.ofNat 32 a) (BitVec.ofNat 32 b) = decide (a > b) := by
  simp only [integerCompare, Bool.false_eq_true, ↓reduceIte, BitVec.ult, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb, gt_iff_lt]

theorem cmp_eq_s32_word_zero (v : Word32) :
    integerCompare .eq true v 0#32 = decide (v = 0#32) := by
  simp only [integerCompare]
  by_cases hv : v = 0#32
  · subst hv; rfl
  · simp [hv]

/-! ### Producer Event Lists -/

def producerLoopEvents (p : Params) (aNoWrap : p.aBase + 64 ≤ 2^64)
    (vals : Nat → Word32) : (k : Nat) → k ≤ 15 → List (Event SymbolicByte)
  | 0, _ => []
  | k + 1, hk =>
    producerLoopEvents p aNoWrap vals k (by omega) ++
      [loadGlobalU32Event tid0 (p.aBase + 4 * k) (by omega) (14 + 9 * k) (vals k),
       storeSharedU32Event tid0 weakAttrs (4 * k) (by omega) (17 + 9 * k) (vals k)]

def fixedProducerEvents (p : Params) (aNoWrap : p.aBase + 64 ≤ 2^64)
    (vals : Nat → Word32) (hK : p.kTiles ≤ 15) : List (Event SymbolicByte) :=
  [startEvent tid0, param64Event p tid0 0 1, param64Event p tid0 1 2, param32Event p tid0 3] ++
    producerLoopEvents p aNoWrap vals p.kTiles hK ++
    [storeSharedU32Event tid0 relAttrs 64 (by decide) (15 + 9 * p.kTiles) 1#32,
     exitEvent tid0 (18 + 9 * p.kTiles)]

/-! ### Shared Prefix (PC 0..5) for Both Threads -/

theorem fixed_prefix (p : Params) (profile : MachineProfile) (t : Tid) (O : Oracle) :
    let s6 := MachineState.run fixedProgram geometry (coord t) profile (memory p) O 6
    s6.status = .running ∧
    s6.pc = (if t.val = 0 then 6 else 24) ∧
    s6.instruction = 7 ∧
    s6.query = 0 ∧
    s6.registers 65 = some (.bits 64 (BitVec.ofNat 64 p.aBase)) ∧
    s6.registers 66 = some (.bits 64 (BitVec.ofNat 64 p.outBase)) ∧
    s6.registers 26 = some (.bits 32 (BitVec.ofNat 32 p.kTiles)) ∧
    s6.registers 37 = some (.bits 32 (BitVec.ofNat 32 t.val)) ∧
    s6.events = [startEvent t, param64Event p t 0 1, param64Event p t 1 2, param32Event p t 3] := by
  let P := fixedProgram
  let T := MachineState.tick P geometry (coord t) profile (memory p) O
  have h0 : MachineState.run P geometry (coord t) profile (memory p) O 0 =
      MachineState.initial geometry (coord t) := rfl
  have h1 := (congrArg T h0).trans (step_param64 P p profile t O _ ⟨0, by decide⟩ 65 rfl rfl)
  have h2 := (congrArg T h1).trans (step_param64 P p profile t O _ ⟨1, by decide⟩ 66 rfl rfl)
  have h3 := (congrArg T h2).trans (step_param32 P p profile t O _ 26 rfl rfl)
  have h4 := (congrArg T h3).trans (step_mov_tidX P p profile t O _ 37 rfl rfl)
  have hcmp : integerCompare .ne true (BitVec.ofNat 32 t.val) 0#32 = decide (t.val ≠ 0) :=
    cmp_ne_s32_zero t.val (by have := t.isLt; omega)
  have h5 := (congrArg T h4).trans (step_cmp_w32 P p profile t O _ .ne true 1 (.register 37)
    (.immediate (.bits 32 0)) (BitVec.ofNat 32 t.val) 0#32 rfl rfl
    (by simp only [MachineState.operand]; reg_step) rfl)
  have h6 := (congrArg T h5).trans (step_branch_guard P p profile t O _ 1 24 (decide (t.val ≠ 0))
    rfl rfl (by reg_step; rw [hcmp]))
  dsimp only
  rw [show MachineState.run P geometry (coord t) profile (memory p) O 6 = _ from h6]
  rcases t with ⟨tval, htlt⟩
  have hcases : tval = 0 ∨ tval = 1 := by omega
  rcases hcases with rfl | rfl <;>
    · dsimp only
      simp only [ne_eq, not_true_eq_false, decide_false, one_ne_zero, not_false_eq_true,
        decide_true, Bool.false_eq_true, ↓reduceIte]
      refine ⟨by reg_step, by reg_step, by reg_step, by reg_step,
        by reg_step, by reg_step, by reg_step, by reg_step, ?_⟩
      simp [MachineState.write, MachineState.advance, MachineState.emitMemory, MachineState.initial,
        startEvent, param64Event, param32Event, param64Value, thread]

/-! ### Producer Forward & Backward Trace -/

structure ProducerLoopState (p : Params) (i : Nat) (s : MachineState) : Prop where
  pc : s.pc = 11
  inst : s.instruction = 12 + 9 * i
  query : s.query = i
  status : s.status = .running
  r26 : s.registers 26 = some (.bits 32 (BitVec.ofNat 32 p.kTiles))
  r37 : s.registers 37 = some (.bits 32 0#32)
  r63 : s.registers 63 = some (.bits 64 (BitVec.ofNat 64 p.aBase))
  r32 : s.registers 32 = some (.bits 32 0#32)
  r54 : s.registers 54 = some (.bits 32 (BitVec.ofNat 32 i))

theorem fixed_producer_setup (p : Params) (profile : MachineProfile) (O : Oracle)
    (hkPos : 1 ≤ p.kTiles) (hkBound : p.kTiles ≤ 15) :
    let s11 := MachineState.run fixedProgram geometry (coord tid0) profile (memory p) O 11
    ProducerLoopState p 0 s11 ∧
      s11.events = [startEvent tid0, param64Event p tid0 0 1, param64Event p tid0 1 2, param32Event p tid0 3] := by
  let P := fixedProgram
  let T := MachineState.tick P geometry (coord tid0) profile (memory p) O
  obtain ⟨hs6, hpc6, hinst6, hq6, hr65, _, hr26, hr37, hev6⟩ := fixed_prefix p profile tid0 O
  have hpc6' : (MachineState.run P geometry (coord tid0) profile (memory p) O 6).pc = 6 := hpc6
  have hcmp2 : integerCompare .eq true (BitVec.ofNat 32 p.kTiles) 0#32 = false := by
    rw [cmp_eq_s32_zero p.kTiles (by omega)]; simp [show p.kTiles ≠ 0 by omega]
  have h0 : runFrom P tid0 profile p O (MachineState.run P geometry (coord tid0) profile (memory p) O 6) 0 =
      MachineState.run P geometry (coord tid0) profile (memory p) O 6 := rfl
  have h1 := (congrArg T h0).trans (step_cmp_w32 P p profile tid0 O _ .eq true 2 (.register 26)
    (.immediate (.bits 32 0)) (BitVec.ofNat 32 p.kTiles) 0#32 hs6 (by rw [hpc6']; rfl)
    (by simp only [MachineState.operand]; rw [show _ = _ from hr26]) rfl)
  have h2 := (congrArg T h1).trans (step_branch_guard P p profile tid0 O _ 2 20 false
    (by reg_step; exact hs6) (by reg_step; rw [hpc6']; rfl) (by reg_step; rw [hcmp2]))
  have h3 := (congrArg T h2).trans (step_cvta_global P p profile tid0 O _ 63 65 (BitVec.ofNat 64 p.aBase)
    (by reg_step; exact hs6) (by reg_step; rw [hpc6']; rfl) (by reg_step; exact hr65))
  have h4 := (congrArg T h3).trans (step_mov_imm32 P p profile tid0 O _ 54 0#32
    (by reg_step; exact hs6) (by reg_step; rw [hpc6']; rfl))
  have h5 := (congrArg T h4).trans (step_mov_imm32 P p profile tid0 O _ 32 0#32
    (by reg_step; exact hs6) (by reg_step; rw [hpc6']; rfl))
  dsimp only
  rw [show (11 : Nat) = 6 + 5 from rfl, run_add_eq_runFrom,
    show runFrom P tid0 profile p O (MachineState.run P geometry (coord tid0) profile (memory p) O 6) 5 = _ from h5]
  refine ⟨⟨by reg_step; rw [hpc6'], by reg_step; rw [hinst6], by reg_step; exact hq6,
    by reg_step; exact hs6, by reg_step; exact hr26, by reg_step; exact hr37,
    by reg_step, by reg_step, by reg_step⟩, by reg_step; exact hev6⟩

theorem fixed_producer_loop_iter_forward (p : Params) (profile : MachineProfile) (O : Oracle)
    (aNoWrap : p.aBase + 64 ≤ 2^64) (aAligned : p.aBase % 4 = 0)
    (hkBound : p.kTiles ≤ 15) (i : Nat) (hi : i < p.kTiles)
    (s : MachineState) (hs : ProducerLoopState p i s)
    (v : Word32) (hO : O i = .scalar (.bits 32 v)) :
    let s' := runFrom fixedProgram tid0 profile p O s 9
    s'.pc = (if i + 1 < p.kTiles then 11 else 20) ∧
    s'.instruction = 12 + 9 * (i + 1) ∧
    s'.query = i + 1 ∧
    s'.status = .running ∧
    s'.registers 26 = some (.bits 32 (BitVec.ofNat 32 p.kTiles)) ∧
    s'.registers 37 = some (.bits 32 0#32) ∧
    s'.registers 63 = some (.bits 64 (BitVec.ofNat 64 p.aBase)) ∧
    s'.registers 32 = some (.bits 32 0#32) ∧
    s'.registers 54 = some (.bits 32 (BitVec.ofNat 32 (i + 1))) ∧
    s'.events = s.events ++
      [loadGlobalU32Event tid0 (p.aBase + 4 * i) (by omega) (14 + 9 * i) v,
       storeSharedU32Event tid0 weakAttrs (4 * i) (by omega) (17 + 9 * i) v] := by
  let P := fixedProgram
  let T := MachineState.tick P geometry (coord tid0) profile (memory p) O
  have hmul := mul_wide_u32_4 i (by omega)
  have haddr := addr64_add_4i p.aBase i (by omega)
  have hshl := ofNat32_shl2 i (by omega)
  have hinc := ofNat32_add_one i (by omega)
  have hcmp := cmp_lt_u32_ofNat (i + 1) p.kTiles (by omega) (by omega)
  have h0 : runFrom P tid0 profile p O s 0 = s := rfl
  have h1 := (congrArg T h0).trans (step_mul_wide_u32_imm P p profile tid0 O s 67 54 (BitVec.ofNat 32 i) 4#32
    hs.status (by rw [hs.pc]; rfl) hs.r54)
  have h2 := (congrArg T h1).trans (step_add_w64 P p profile tid0 O _ 68 63 67
    (BitVec.ofNat 64 p.aBase) (BitVec.ofNat 64 (4 * i))
    (by reg_step; exact hs.status) (by reg_step; rw [hs.pc]; rfl)
    (by reg_step; exact hs.r63) (by reg_step; rw [hmul]))
  have h3 := (congrArg T h2).trans (step_globalA_load_forward P p profile tid0 O _ 30 68
    aNoWrap aAligned i (by omega) v
    (by reg_step; exact hs.status) (by reg_step; rw [hs.pc]; rfl)
    (by reg_step; rw [haddr]) (by reg_step; rw [hs.query]; exact hO))
  have h4 := (congrArg T h3).trans (step_shl_w32_imm P p profile tid0 O _ 31 54 (BitVec.ofNat 32 i) 2#32
    (by decide)
    (by reg_step; exact hs.status) (by reg_step; rw [hs.pc]; rfl) (by reg_step; exact hs.r54))
  have h2val : (2#32 : Word32).toNat = 2 := rfl
  have h5 := (congrArg T h4).trans (step_add_w32 P p profile tid0 O _ 33 (.register 32) (.register 31)
    0#32 (BitVec.ofNat 32 (4 * i))
    (by reg_step; exact hs.status) (by reg_step; rw [hs.pc]; rfl)
    (by simp only [MachineState.operand]; reg_step; rw [hs.r32])
    (by simp only [MachineState.operand]; reg_step; rw [h2val, hshl]))
  have h6 := (congrArg T h5).trans (step_shared_store P p profile tid0 O _ weakAttrs (Or.inl rfl) 30 33
    (4 * i) (by omega) (by omega) v
    (by reg_step; exact hs.status) (by reg_step; rw [hs.pc]; rfl)
    (by reg_step) (by reg_step; simp))
  have h7 := (congrArg T h6).trans (step_add_w32 P p profile tid0 O _ 54 (.register 54) (.immediate (.bits 32 1))
    (BitVec.ofNat 32 i) 1#32
    (by reg_step; exact hs.status) (by reg_step; rw [hs.pc]; rfl)
    (by simp only [MachineState.operand]; reg_step; rw [hs.r54]) rfl)
  have h8 := (congrArg T h7).trans (step_cmp_w32 P p profile tid0 O _ .lt false 3 (.register 54) (.register 26)
    (BitVec.ofNat 32 (i + 1)) (BitVec.ofNat 32 p.kTiles)
    (by reg_step; exact hs.status) (by reg_step; rw [hs.pc]; rfl)
    (by simp only [MachineState.operand]; reg_step; rw [hinc])
    (by simp only [MachineState.operand]; reg_step; rw [hs.r26]))
  have h9 := (congrArg T h8).trans (step_branch_guard P p profile tid0 O _ 3 11 (decide (i + 1 < p.kTiles))
    (by reg_step; exact hs.status) (by reg_step; rw [hs.pc]; rfl)
    (by reg_step; rw [hcmp]))
  dsimp only
  rw [show runFrom P tid0 profile p O s 9 = _ from h9]
  by_cases hlt : i + 1 < p.kTiles <;>
    simp only [hlt, decide_true, decide_false, ↓reduceIte] <;>
    refine ⟨by reg_step; try (rw [hs.pc]), by reg_step; rw [hs.inst]; omega,
      by reg_step; rw [hs.query], by reg_step; exact hs.status,
      by reg_step; exact hs.r26, by reg_step; exact hs.r37,
      by reg_step; exact hs.r63, by reg_step; exact hs.r32,
      by reg_step; rw [hinc], ?_⟩ <;>
    · simp only [MachineState.write, MachineState.advance, MachineState.emitMemory,
        Bool.false_eq_true, ↓reduceIte, hs.inst, loadGlobalU32Event, storeSharedU32Event,
        thread, List.append_assoc, List.cons_append, List.nil_append]
      have h14 : 12 + 9 * i + 1 + 1 = 14 + 9 * i := by omega
      have h17 : 12 + 9 * i + 1 + 1 + 1 + 1 + 1 = 17 + 9 * i := by omega
      rw [h17, h14]

theorem fixed_producer_loop_forward (p : Params) (profile : MachineProfile) (O : Oracle)
    (aNoWrap : p.aBase + 64 ≤ 2^64) (aAligned : p.aBase % 4 = 0)
    (hkPos : 1 ≤ p.kTiles) (hkBound : p.kTiles ≤ 15)
    (vals : Nat → Word32) (hO : ∀ i < p.kTiles, O i = .scalar (.bits 32 (vals i))) :
    ∀ rem i, (hi : i + rem = p.kTiles) → ∀ s, ProducerLoopState p i s →
      s.events = [startEvent tid0, param64Event p tid0 0 1, param64Event p tid0 1 2, param32Event p tid0 3] ++
        producerLoopEvents p aNoWrap vals i (by omega) →
      let sEnd := runFrom fixedProgram tid0 profile p O s (9 * rem)
      sEnd.pc = (if rem = 0 then 11 else 20) ∧
      sEnd.instruction = 12 + 9 * p.kTiles ∧
      sEnd.query = p.kTiles ∧
      sEnd.status = .running ∧
      sEnd.registers 37 = some (.bits 32 0#32) ∧
      sEnd.events = [startEvent tid0, param64Event p tid0 0 1, param64Event p tid0 1 2, param32Event p tid0 3] ++
        producerLoopEvents p aNoWrap vals p.kTiles hkBound := by
  intro rem
  induction rem with
  | zero =>
    intro i hi s hs hev
    have hik : i = p.kTiles := by omega
    subst hik
    exact ⟨hs.pc, hs.inst, hs.query, hs.status, hs.r37, hev⟩
  | succ rem ih =>
    intro i hi s hs hev
    have hsplit : 9 * (rem + 1) = 9 + 9 * rem := by omega
    dsimp only
    rw [hsplit, runFrom_add]
    have hstep := fixed_producer_loop_iter_forward p profile O aNoWrap aAligned hkBound i (by omega) s hs
      (vals i) (hO i (by omega))
    rcases hstep with ⟨hpc, hinst, hq, hst, hr26, hr37, hr63, hr32, hr54, hev'⟩
    cases rem with
    | zero =>
      have hik : i + 1 = p.kTiles := by omega
      have hnot : ¬ (i + 1 < p.kTiles) := by omega
      simp only [hnot, ↓reduceIte] at hpc
      simp only [Nat.mul_zero, runFrom]
      refine ⟨hpc, by change (runFrom fixedProgram tid0 profile p O s 9).instruction = _; rw [hinst, hik],
        by change (runFrom fixedProgram tid0 profile p O s 9).query = _; rw [hq, hik], hst, hr37, ?_⟩
      change (runFrom fixedProgram tid0 profile p O s 9).events = _
      rw [hev', hev, List.append_assoc]
      have hpe : ∀ k (hk : k ≤ 15), k = i + 1 →
          producerLoopEvents p aNoWrap vals k hk =
            producerLoopEvents p aNoWrap vals i (by omega) ++
              [loadGlobalU32Event tid0 (p.aBase + 4 * i) (by omega) (14 + 9 * i) (vals i),
               storeSharedU32Event tid0 weakAttrs (4 * i) (by omega) (17 + 9 * i) (vals i)] := by
        intro k hk heq; subst heq; rfl
      rw [hpe p.kTiles hkBound hik.symm]
    | succ rem' =>
      have hlt : i + 1 < p.kTiles := by omega
      simp only [hlt, ↓reduceIte] at hpc
      have hs' : ProducerLoopState p (i + 1) (runFrom fixedProgram tid0 profile p O s 9) :=
        ⟨hpc, hinst, hq, hst, hr26, hr37, hr63, hr32, hr54⟩
      have hev'' : (runFrom fixedProgram tid0 profile p O s 9).events =
          [startEvent tid0, param64Event p tid0 0 1, param64Event p tid0 1 2, param32Event p tid0 3] ++
            producerLoopEvents p aNoWrap vals (i + 1) (by omega) := by
        rw [hev', hev, List.append_assoc]; rfl
      have hrec := ih (i + 1) (by omega) _ hs' hev''
      simpa using hrec

theorem fixed_producer_epilogue_6 (p : Params) (profile : MachineProfile) (O : Oracle)
    (s : MachineState) (hpc : s.pc = 20) (hinst : s.instruction = 12 + 9 * p.kTiles)
    (hst : s.status = .running) (hr37 : s.registers 37 = some (.bits 32 0#32)) :
    let s6 := runFrom fixedProgram tid0 profile p O s 6
    s6.status = .running ∧ s6.pc = 53 ∧ s6.instruction = 18 + 9 * p.kTiles ∧
    s6.events = s.events ++ [storeSharedU32Event tid0 relAttrs 64 (by decide) (15 + 9 * p.kTiles) 1#32] := by
  let P := fixedProgram
  let T := MachineState.tick P geometry (coord tid0) profile (memory p) O
  have h0 : runFrom P tid0 profile p O s 0 = s := rfl
  have h1 := (congrArg T h0).trans (step_mov_imm32 P p profile tid0 O s 36 0#32 hst (by rw [hpc]; rfl))
  have h2 := (congrArg T h1).trans (step_add_w32 P p profile tid0 O _ 34 (.register 36) (.immediate (.bits 32 64))
    0#32 64#32 (by reg_step; exact hst) (by reg_step; rw [hpc]; rfl)
    (by simp only [MachineState.operand]; reg_step) rfl)
  have h3 := (congrArg T h2).trans (step_mov_imm32 P p profile tid0 O _ 35 1#32
    (by reg_step; exact hst) (by reg_step; rw [hpc]; rfl))
  have h4 := (congrArg T h3).trans (step_shared_store P p profile tid0 O _ relAttrs (Or.inr rfl) 35 34
    64 (by decide) (by decide) 1#32
    (by reg_step; exact hst) (by reg_step; rw [hpc]; rfl)
    (by reg_step) (by reg_step))
  have h5 := (congrArg T h4).trans (step_cmp_w32 P p profile tid0 O _ .eq true 4 (.register 37)
    (.immediate (.bits 32 0)) 0#32 0#32
    (by reg_step; exact hst) (by reg_step; rw [hpc]; rfl)
    (by simp only [MachineState.operand]; reg_step; rw [hr37]) rfl)
  have h6 := (congrArg T h5).trans (step_branch_guard P p profile tid0 O _ 4 53 true
    (by reg_step; exact hst) (by reg_step; rw [hpc]; rfl)
    (by reg_step))
  dsimp only
  rw [show runFrom P tid0 profile p O s 6 = _ from h6]
  refine ⟨by reg_step; exact hst, by reg_step, by reg_step; rw [hinst]; omega, ?_⟩
  simp only [MachineState.write, MachineState.advance, MachineState.emitMemory,
    Bool.false_eq_true, ↓reduceIte, hinst, storeSharedU32Event, thread]
  have h15 : 12 + 9 * p.kTiles + 1 + 1 + 1 = 15 + 9 * p.kTiles := by omega
  rw [h15]

theorem fixed_producer_forward (p : Params) (profile : MachineProfile) (O : Oracle)
    (aNoWrap : p.aBase + 64 ≤ 2^64) (aAligned : p.aBase % 4 = 0)
    (hkPos : 1 ≤ p.kTiles) (hkBound : p.kTiles ≤ 15)
    (vals : Nat → Word32) (hO : ∀ i < p.kTiles, O i = .scalar (.bits 32 (vals i))) :
    let s := MachineState.run fixedProgram geometry (coord tid0) profile (memory p) O (18 + 9 * p.kTiles)
    s.status = .exited ∧ s.events = fixedProducerEvents p aNoWrap vals hkBound := by
  have h17 : (17 + 9 * p.kTiles : Nat) = (11 + 9 * p.kTiles) + 6 := by omega
  have h18 : (18 + 9 * p.kTiles : Nat) = (17 + 9 * p.kTiles) + 1 := by omega
  obtain ⟨hs11, hev11⟩ := fixed_producer_setup p profile O hkPos hkBound
  have hloop := fixed_producer_loop_forward p profile O aNoWrap aAligned hkPos hkBound vals hO
    p.kTiles 0 (by omega) _ hs11 (by simpa [producerLoopEvents] using hev11)
  have hne : p.kTiles ≠ 0 := by omega
  simp only [hne, ↓reduceIte] at hloop
  rcases hloop with ⟨hpc20, hinst20, _, hst20, hr37_20, hev20⟩
  have hepi6 := fixed_producer_epilogue_6 p profile O _ hpc20 hinst20 hst20 hr37_20
  rcases hepi6 with ⟨hst17, hpc17, hinst17, hev17⟩
  have hrun17 : MachineState.run fixedProgram geometry (coord tid0) profile (memory p) O (17 + 9 * p.kTiles) =
      runFrom fixedProgram tid0 profile p O
        (runFrom fixedProgram tid0 profile p O
          (MachineState.run fixedProgram geometry (coord tid0) profile (memory p) O 11)
          (9 * p.kTiles)) 6 := by
    rw [h17, run_add_eq_runFrom, run_add_eq_runFrom]
  have hex := step_exit fixedProgram p profile tid0 O
    (MachineState.run fixedProgram geometry (coord tid0) profile (memory p) O (17 + 9 * p.kTiles))
    (by rw [hrun17]; exact hst17) (by rw [hrun17, hpc17]; rfl)
  dsimp only
  rw [h18]
  change (MachineState.tick fixedProgram geometry (coord tid0) profile (memory p) O _).status = .exited ∧
    (MachineState.tick fixedProgram geometry (coord tid0) profile (memory p) O _).events = _
  rw [hex]
  refine ⟨rfl, ?_⟩
  simp only [MachineState.advance, hrun17, hev17, hev20, hinst17, exitEvent, fixedProducerEvents,
    thread, List.append_assoc]
  rfl

/-! ### Producer Backward Trace (Any Exiting Run) -/

theorem fixed_producer_backward (p : Params) (profile : MachineProfile) (O : Oracle)
    (aNoWrap : p.aBase + 64 ≤ 2^64) (aAligned : p.aBase % 4 = 0)
    (hkPos : 1 ≤ p.kTiles) (hkBound : p.kTiles ≤ 15)
    (steps : Nat)
    (hexit : (MachineState.run fixedProgram geometry (coord tid0) profile (memory p) O steps).status = .exited) :
    ∃ vals : Nat → Word32,
      (MachineState.run fixedProgram geometry (coord tid0) profile (memory p) O steps).events =
        fixedProducerEvents p aNoWrap vals hkBound := by
  let P := fixedProgram
  let T := MachineState.tick P geometry (coord tid0) profile (memory p) O
  have hvals : ∀ k ≤ p.kTiles,
      (∀ i < k, ∃ v : Word32, O i = .scalar (.bits 32 v)) ∧
      (k < p.kTiles →
        ProducerLoopState p k (MachineState.run P geometry (coord tid0) profile (memory p) O (11 + 9 * k))) := by
    intro k
    induction k with
    | zero =>
      intro _
      exact ⟨fun i hi => by omega, fun _ => (fixed_producer_setup p profile O hkPos hkBound).1⟩
    | succ k ih =>
      intro hk
      obtain ⟨hprev, hst_prev⟩ := ih (by omega)
      have hs_k := hst_prev (by omega)
      have h0 : runFrom P tid0 profile p O
          (MachineState.run P geometry (coord tid0) profile (memory p) O (11 + 9 * k)) 0 =
          MachineState.run P geometry (coord tid0) profile (memory p) O (11 + 9 * k) := rfl
      have h1 := (congrArg T h0).trans (step_mul_wide_u32_imm P p profile tid0 O _ 67 54
        (BitVec.ofNat 32 k) 4#32 hs_k.status (by rw [hs_k.pc]; rfl) hs_k.r54)
      have hmul := mul_wide_u32_4 k (by omega)
      have h2 := (congrArg T h1).trans (step_add_w64 P p profile tid0 O _ 68 63 67
        (BitVec.ofNat 64 p.aBase) (BitVec.ofNat 64 (4 * k))
        (by reg_step; exact hs_k.status) (by reg_step; rw [hs_k.pc]; rfl)
        (by reg_step; exact hs_k.r63) (by reg_step; rw [hmul]))
      have haddr := addr64_add_4i p.aBase k (by omega)
      have hrun2 : MachineState.run P geometry (coord tid0) profile (memory p) O (11 + 9 * k + 2) =
          runFrom P tid0 profile p O
            (MachineState.run P geometry (coord tid0) profile (memory p) O (11 + 9 * k)) 2 :=
        run_add_eq_runFrom P tid0 profile p O (11 + 9 * k) 2
      have h2' : runFrom P tid0 profile p O
          (MachineState.run P geometry (coord tid0) profile (memory p) O (11 + 9 * k)) 2 = _ := h2
      have hst2 : (MachineState.run P geometry (coord tid0) profile (memory p) O (11 + 9 * k + 2)).status = .running := by
        rw [hrun2, h2']; reg_step; exact hs_k.status
      have hpc2 : (MachineState.run P geometry (coord tid0) profile (memory p) O (11 + 9 * k + 2)).pc = 13 := by
        rw [hrun2, h2']; reg_step; rw [hs_k.pc]
      have hq2 : (MachineState.run P geometry (coord tid0) profile (memory p) O (11 + 9 * k + 2)).query = k := by
        rw [hrun2, h2']; reg_step; exact hs_k.query
      have hr68 : (MachineState.run P geometry (coord tid0) profile (memory p) O (11 + 9 * k + 2)).registers 68 =
          some (.bits 64 (BitVec.ofNat 64 (p.aBase + 4 * k))) := by
        rw [hrun2, h2']; reg_step; rw [haddr]
      have hlt_steps : 11 + 9 * k + 2 < steps :=
        MachineState.running_index_before_exit P geometry (coord tid0) profile (memory p) O steps
          (11 + 9 * k + 2) hexit hst2
      have hnf := tick_load_running_of_exit P p profile tid0 O steps (11 + 9 * k + 2)
        ⟨.unsigned .w32, .global, weakAttrs, 30, ⟨.register 68, 0⟩⟩
        hexit hlt_steps hst2 (by rw [hpc2]; rfl)
      obtain ⟨vk, hOk, _⟩ := step_globalA_load_backward P p profile tid0 O _ 30 68
        aNoWrap aAligned k (by omega) hst2 (by rw [hpc2]; rfl) hr68 hnf
      rw [hq2] at hOk
      refine ⟨fun i hi => if h : i < k then hprev i h else ⟨vk, by rw [show i = k by omega]; exact hOk⟩,
        fun hlt => ?_⟩
      have hstep_eq : 11 + 9 * (k + 1) = (11 + 9 * k) + 9 := by omega
      rw [hstep_eq, run_add_eq_runFrom]
      have hstep := fixed_producer_loop_iter_forward p profile O aNoWrap aAligned hkBound k (by omega) _ hs_k vk hOk
      rcases hstep with ⟨hpc, hinst, hq, hst, hr26, hr37, hr63, hr32, hr54, _⟩
      simp only [hlt, ↓reduceIte] at hpc
      exact ⟨hpc, hinst, hq, hst, hr26, hr37, hr63, hr32, hr54⟩
  choose f hf using (hvals p.kTiles le_rfl).1
  let vals : Nat → Word32 := fun i => if hi : i < p.kTiles then f i hi else 0#32
  have hO : ∀ i < p.kTiles, O i = .scalar (.bits 32 (vals i)) := fun i hi => by
    simp only [vals, hi, ↓reduceDIte]; exact hf i hi
  have hfwd := fixed_producer_forward p profile O aNoWrap aAligned hkPos hkBound vals hO
  refine ⟨vals, ?_⟩
  have hrun17 : (MachineState.run P geometry (coord tid0) profile (memory p) O (17 + 9 * p.kTiles)).status = .running := by
    have h17 : (17 + 9 * p.kTiles : Nat) = (11 + 9 * p.kTiles) + 6 := by omega
    rw [h17, run_add_eq_runFrom, run_add_eq_runFrom]
    obtain ⟨hs11, hev11⟩ := fixed_producer_setup p profile O hkPos hkBound
    have hloop := fixed_producer_loop_forward p profile O aNoWrap aAligned hkPos hkBound vals hO
      p.kTiles 0 (by omega) _ hs11 (by simpa [producerLoopEvents] using hev11)
    have hne : p.kTiles ≠ 0 := by omega
    simp only [hne, ↓reduceIte] at hloop
    rcases hloop with ⟨hpc20, hinst20, _, hst20, hr37_20, _⟩
    exact (fixed_producer_epilogue_6 p profile O _ hpc20 hinst20 hst20 hr37_20).1
  have hlt17 : 17 + 9 * p.kTiles < steps :=
    MachineState.running_index_before_exit P geometry (coord tid0) profile (memory p) O steps
      (17 + 9 * p.kTiles) hexit hrun17
  have hge : 18 + 9 * p.kTiles ≤ steps := by omega
  have hfreeze := MachineState.run_after_exit P geometry (coord tid0) profile (memory p) O
    (18 + 9 * p.kTiles) (steps - (18 + 9 * p.kTiles)) hfwd.1
  have hsum : (18 + 9 * p.kTiles) + (steps - (18 + 9 * p.kTiles)) = steps := by omega
  rw [hsum] at hfreeze
  rw [hfreeze]
  exact hfwd.2

end Cutlass.Bug0018PipelineTail
