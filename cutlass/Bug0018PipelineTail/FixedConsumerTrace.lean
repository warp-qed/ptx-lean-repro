import cutlass.Bug0018PipelineTail.FixedProducerTrace

namespace Cutlass.Bug0018PipelineTail
open PTX.Model
set_option maxHeartbeats 400000

local macro "reg_simp" : tactic =>
  `(tactic| simp only [MachineState.write, MachineState.advance, MachineState.emitMemory,
    put_self, put_ne, ne_eq, Nat.reduceEqDiff, not_false_eq_true,
    Bool.false_eq_true, ↓reduceIte])

local macro "reg_step" : tactic =>
  `(tactic| (reg_simp; try rfl))

/-! ### Consumer Sums, Instruction Indices & Event Lists -/

def wordSum (w : Nat → Word32) : Nat → Word32
  | 0 => 0#32
  | k + 1 => wordSum w k + w k

theorem wordSum_one (w : Nat → Word32) : wordSum w 1 = w 0 := by
  simp [wordSum]

theorem wordSum_eq_expectedSum (A : Fin 16 → Word32) (w : Nat → Word32) (K : Nat) (hK : K ≤ 15)
    (hw : ∀ j (hj : j < K), w j = A ⟨j, by omega⟩) :
    wordSum w K = expectedSum A K := by
  induction K with
  | zero => rfl
  | succ k ih =>
    rw [wordSum, expectedSum_succ (by omega), ih (by omega) (fun j hj => hw j (by omega)), hw k (by omega)]

def consumerTileInst (s K j : Nat) : Nat :=
  if j = 0 then 15 + 3 * s
  else if j + 1 < K then 23 + 3 * s + 8 * (j - 1)
  else if K = 2 then 24 + 3 * s
  else 25 + 3 * s + 8 * (K - 2)

def consumerStoreStep (s K : Nat) : Nat :=
  if K = 1 then 21 + 3 * s
  else if K = 2 then 25 + 3 * s
  else 26 + 3 * s + 8 * (K - 2)

def consumerStoreInst (s K : Nat) : Nat := consumerStoreStep s K + 1
def consumerExitInst (s K : Nat) : Nat := consumerStoreStep s K + 2
def consumerTotalSteps (s K : Nat) : Nat := consumerStoreStep s K + 2

theorem consumerTileInst_gt_acq (s K j : Nat) :
    12 + 3 * s < consumerTileInst s K j := by
  unfold consumerTileInst; split_ifs <;> omega

theorem consumerTileInst_lt_store (s K j : Nat) (hK : 1 ≤ K) (hj : j < K) :
    consumerTileInst s K j < consumerStoreInst s K := by
  unfold consumerTileInst consumerStoreInst consumerStoreStep
  split_ifs <;> omega

theorem consumerTileInst_strictMono (s K j1 j2 : Nat) (h12 : j1 < j2) (h2 : j2 < K) :
    consumerTileInst s K j1 < consumerTileInst s K j2 := by
  unfold consumerTileInst; split_ifs <;> omega

def spinZeroEvents : Nat → List (Event SymbolicByte)
  | 0 => []
  | s + 1 => spinZeroEvents s ++ [loadSharedU32Event tid1 acqAttrs 64 (by decide) (12 + 3 * s) 0#32]

def consumerTileEvents (s K : Nat) (hK : K ≤ 15) (w : Nat → Word32) :
    (m : Nat) → m ≤ K → List (Event SymbolicByte)
  | 0, _ => []
  | m + 1, hm =>
    consumerTileEvents s K hK w m (by omega) ++
      [loadSharedU32Event tid1 weakAttrs (4 * m) (by omega) (consumerTileInst s K m) (w m)]

def fixedConsumerEvents (p : Params) (outNoWrap : p.outBase + 4 ≤ 2^64)
    (hK : p.kTiles ≤ 15) (s : Nat) (ready : Word32) (w : Nat → Word32) : List (Event SymbolicByte) :=
  [startEvent tid1, param64Event p tid1 0 1, param64Event p tid1 1 2, param32Event p tid1 3] ++
    spinZeroEvents s ++
    [loadSharedU32Event tid1 acqAttrs 64 (by decide) (12 + 3 * s) ready] ++
    consumerTileEvents s p.kTiles hK w p.kTiles le_rfl ++
    [storeGlobalU32Event tid1 p.outBase outNoWrap (consumerStoreInst s p.kTiles) (wordSum w p.kTiles),
     exitEvent tid1 (consumerExitInst s p.kTiles)]

/-! ### Consumer Setup (PC 24..28) and Spin Loop (PC 29..31) -/

structure ConsumerSpinState (p : Params) (j : Nat) (st : MachineState) : Prop where
  pc : st.pc = 29
  inst : st.instruction = 12 + 3 * j
  query : st.query = j
  status : st.status = .running
  r26 : st.registers 26 = some (.bits 32 (BitVec.ofNat 32 p.kTiles))
  r64 : st.registers 64 = some (.bits 64 (BitVec.ofNat 64 p.outBase))
  r41 : st.registers 41 = some (.bits 32 0#32)
  r40 : st.registers 40 = some (.bits 32 64#32)

theorem fixed_consumer_setup (p : Params) (profile : MachineProfile) (O : Oracle) :
    let s11 := MachineState.run fixedProgram geometry (coord tid1) profile (memory p) O 11
    ConsumerSpinState p 0 s11 ∧
      s11.events = [startEvent tid1, param64Event p tid1 0 1, param64Event p tid1 1 2, param32Event p tid1 3] := by
  let P := fixedProgram
  let T := MachineState.tick P geometry (coord tid1) profile (memory p) O
  obtain ⟨hs6, hpc6, hinst6, hq6, _, hr66, hr26, hr37, hev6⟩ := fixed_prefix p profile tid1 O
  have hpc6' : (MachineState.run P geometry (coord tid1) profile (memory p) O 6).pc = 24 := hpc6
  have hr37' : (MachineState.run P geometry (coord tid1) profile (memory p) O 6).registers 37 =
      some (.bits 32 1#32) := hr37
  have h0 : runFrom P tid1 profile p O (MachineState.run P geometry (coord tid1) profile (memory p) O 6) 0 =
      MachineState.run P geometry (coord tid1) profile (memory p) O 6 := rfl
  have h1 := (congrArg T h0).trans (step_cmp_w32 P p profile tid1 O _ .eq true 4 (.register 37)
    (.immediate (.bits 32 0)) 1#32 0#32 hs6 (by rw [hpc6']; rfl)
    (by simp only [MachineState.operand]; rw [hr37']) rfl)
  have h2 := (congrArg T h1).trans (step_branch_guard P p profile tid1 O _ 4 53 false
    (by reg_step; exact hs6) (by reg_step; rw [hpc6']; rfl) (by reg_step))
  have h3 := (congrArg T h2).trans (step_cvta_global P p profile tid1 O _ 64 66 (BitVec.ofNat 64 p.outBase)
    (by reg_step; exact hs6) (by reg_step; rw [hpc6']; rfl) (by reg_step; exact hr66))
  have h4 := (congrArg T h3).trans (step_mov_imm32 P p profile tid1 O _ 41 0#32
    (by reg_step; exact hs6) (by reg_step; rw [hpc6']; rfl))
  have h5 := (congrArg T h4).trans (step_add_w32 P p profile tid1 O _ 40 (.register 41) (.immediate (.bits 32 64))
    0#32 64#32 (by reg_step; exact hs6) (by reg_step; rw [hpc6']; rfl)
    (by simp only [MachineState.operand]; reg_step) rfl)
  dsimp only
  rw [show (11 : Nat) = 6 + 5 from rfl, run_add_eq_runFrom,
    show runFrom P tid1 profile p O (MachineState.run P geometry (coord tid1) profile (memory p) O 6) 5 = _ from h5]
  refine ⟨⟨by reg_step; rw [hpc6'], by reg_step; rw [hinst6], by reg_step; exact hq6,
    by reg_step; exact hs6, by reg_step; exact hr26, by reg_step, by reg_step, by reg_step⟩,
    by reg_step; exact hev6⟩

theorem fixed_consumer_spin_iter (p : Params) (profile : MachineProfile) (O : Oracle)
    (j : Nat) (st : MachineState) (hs : ConsumerSpinState p j st)
    (rv : Word32) (hO : O j = .scalar (.bits 32 rv)) :
    let st' := runFrom fixedProgram tid1 profile p O st 3
    st'.pc = (if rv = 0#32 then 29 else 32) ∧
    st'.instruction = 12 + 3 * (j + 1) ∧
    st'.query = j + 1 ∧
    st'.status = .running ∧
    st'.registers 26 = some (.bits 32 (BitVec.ofNat 32 p.kTiles)) ∧
    st'.registers 64 = some (.bits 64 (BitVec.ofNat 64 p.outBase)) ∧
    st'.registers 41 = some (.bits 32 0#32) ∧
    st'.registers 40 = some (.bits 32 64#32) ∧
    st'.events = st.events ++ [loadSharedU32Event tid1 acqAttrs 64 (by decide) (12 + 3 * j) rv] := by
  let P := fixedProgram
  let T := MachineState.tick P geometry (coord tid1) profile (memory p) O
  have hcmp := cmp_eq_s32_word_zero rv
  have h0 : runFrom P tid1 profile p O st 0 = st := rfl
  have h1 := (congrArg T h0).trans (step_shared_load_reg_forward P p profile tid1 O st acqAttrs
    (Or.inr rfl) 39 40 64 (by decide) (by decide) rv hs.status (by rw [hs.pc]; rfl) hs.r40
    (by rw [hs.query]; exact hO))
  have h2 := (congrArg T h1).trans (step_cmp_w32 P p profile tid1 O _ .eq true 5 (.register 39)
    (.immediate (.bits 32 0)) rv 0#32 (by reg_step; exact hs.status) (by reg_step; rw [hs.pc]; rfl)
    (by simp only [MachineState.operand]; reg_step) rfl)
  have h3 := (congrArg T h2).trans (step_branch_guard P p profile tid1 O _ 5 29 (decide (rv = 0#32))
    (by reg_step; exact hs.status) (by reg_step; rw [hs.pc]; rfl) (by reg_simp; rw [hcmp]))
  dsimp only
  rw [show runFrom P tid1 profile p O st 3 = _ from h3]
  by_cases hrv : rv = 0#32 <;>
    simp only [hrv, decide_true, decide_false, ↓reduceIte] <;>
    refine ⟨by reg_step; try (rw [hs.pc]), by reg_step; rw [hs.inst]; omega,
      by reg_step; rw [hs.query], by reg_step; exact hs.status,
      by reg_step; exact hs.r26, by reg_step; exact hs.r64,
      by reg_step; exact hs.r41, by reg_step; exact hs.r40, ?_⟩ <;>
    · simp only [MachineState.write, MachineState.advance, MachineState.emitMemory,
        Bool.false_eq_true, ↓reduceIte, hs.inst, loadSharedU32Event, thread]

/-! ### Consumer Prologue (PC 32..36), Main Loop (PC 37..45), Tail (PC 46..51), Epilogue (PC 52..53) -/

structure ConsumerMainLoopState (p : Params) (s idx : Nat) (acc : Word32) (st : MachineState) : Prop where
  pc : st.pc = 38
  inst : st.instruction = 21 + 3 * s + 8 * (idx - 1)
  query : st.query = s + 1 + idx
  status : st.status = .running
  r64 : st.registers 64 = some (.bits 64 (BitVec.ofNat 64 p.outBase))
  r41 : st.registers 41 = some (.bits 32 0#32)
  r59 : st.registers 59 = some (.bits 32 (BitVec.ofNat 32 idx))
  r55 : st.registers 55 = some (.bits 32 (BitVec.ofNat 32 (p.kTiles - idx)))
  r58 : st.registers 58 = some (.bits 32 acc)

structure ConsumerTailState (p : Params) (s : Nat) (acc : Word32) (st : MachineState) : Prop where
  pc : st.pc = 46
  inst : st.instruction = (if p.kTiles < 3 then 20 + 3 * s else 21 + 3 * s + 8 * (p.kTiles - 2))
  query : st.query = (if p.kTiles = 1 then s + 2 else s + p.kTiles)
  status : st.status = .running
  r64 : st.registers 64 = some (.bits 64 (BitVec.ofNat 64 p.outBase))
  r41 : st.registers 41 = some (.bits 32 0#32)
  r59 : st.registers 59 = some (.bits 32 (BitVec.ofNat 32 (if p.kTiles = 1 then 1 else p.kTiles - 1)))
  r55 : st.registers 55 = some (.bits 32 (BitVec.ofNat 32 (if p.kTiles = 1 then 0 else 1)))
  r58 : st.registers 58 = some (.bits 32 acc)

theorem fixed_consumer_prologue (p : Params) (profile : MachineProfile) (O : Oracle)
    (hkPos : 1 ≤ p.kTiles) (hkBound : p.kTiles ≤ 15) (s : Nat)
    (st : MachineState)
    (hpc : st.pc = 32) (hinst : st.instruction = 15 + 3 * s) (hq : st.query = s + 1)
    (hst : st.status = .running)
    (hr26 : st.registers 26 = some (.bits 32 (BitVec.ofNat 32 p.kTiles)))
    (hr64 : st.registers 64 = some (.bits 64 (BitVec.ofNat 64 p.outBase)))
    (hr41 : st.registers 41 = some (.bits 32 0#32))
    (w0 : Word32) (hO : O (s + 1) = .scalar (.bits 32 w0)) :
    let st' := runFrom fixedProgram tid1 profile p O st 5
    st'.pc = (if p.kTiles < 3 then 46 else 37) ∧
    st'.instruction = 20 + 3 * s ∧
    st'.query = s + 2 ∧
    st'.status = .running ∧
    st'.registers 64 = some (.bits 64 (BitVec.ofNat 64 p.outBase)) ∧
    st'.registers 41 = some (.bits 32 0#32) ∧
    st'.registers 59 = some (.bits 32 1#32) ∧
    st'.registers 55 = some (.bits 32 (BitVec.ofNat 32 (p.kTiles - 1))) ∧
    st'.registers 58 = some (.bits 32 w0) ∧
    st'.events = st.events ++ [loadSharedU32Event tid1 weakAttrs 0 (by decide) (15 + 3 * s) w0] := by
  let P := fixedProgram
  let T := MachineState.tick P geometry (coord tid1) profile (memory p) O
  have hdec := add_neg1_ofNat32 p.kTiles hkPos (by omega)
  have hcmp := cmp_lt_u32_ofNat (p.kTiles - 1) 2 (by omega) (by decide)
  have h0 : runFrom P tid1 profile p O st 0 = st := rfl
  have h1 := (congrArg T h0).trans (step_shared_load_imm_forward P p profile tid1 O st 58 0
    (by decide) (by decide) w0 hst (by rw [hpc]; rfl) (by rw [hq]; exact hO))
  have h2 := (congrArg T h1).trans (step_add_w32 P p profile tid1 O _ 55 (.register 26)
    (.immediate (.bits 32 4294967295#32)) (BitVec.ofNat 32 p.kTiles) 4294967295#32
    (by reg_step; exact hst) (by reg_step; rw [hpc]; rfl)
    (by simp only [MachineState.operand]; reg_step; rw [hr26]) rfl)
  have h3 := (congrArg T h2).trans (step_cmp_w32 P p profile tid1 O _ .lt false 6 (.register 55)
    (.immediate (.bits 32 2)) (BitVec.ofNat 32 (p.kTiles - 1)) 2#32
    (by reg_step; exact hst) (by reg_step; rw [hpc]; rfl)
    (by simp only [MachineState.operand]; reg_simp; rw [hdec]) rfl)
  have h4 := (congrArg T h3).trans (step_mov_imm32 P p profile tid1 O _ 59 1#32
    (by reg_step; exact hst) (by reg_step; rw [hpc]; rfl))
  have h5 := (congrArg T h4).trans (step_branch_guard P p profile tid1 O _ 6 46 (decide (p.kTiles - 1 < 2))
    (by reg_step; exact hst) (by reg_step; rw [hpc]; rfl) (by reg_simp; rw [hcmp]))
  dsimp only
  rw [show runFrom P tid1 profile p O st 5 = _ from h5]
  have hiff : (p.kTiles - 1 < 2) ↔ (p.kTiles < 3) := by omega
  by_cases hlt : p.kTiles < 3
  · have hlt' : p.kTiles - 1 < 2 := hiff.mpr hlt
    simp only [hlt, hlt', decide_true, ↓reduceIte]
    refine ⟨by reg_step, by reg_step; rw [hinst]; omega, by reg_step; rw [hq],
      by reg_step; exact hst, by reg_step; exact hr64, by reg_step; exact hr41,
      by reg_step, by reg_simp; rw [hdec], by reg_step, ?_⟩
    simp only [MachineState.write, MachineState.advance, MachineState.emitMemory,
      hinst, loadSharedU32Event, thread]
  · have hge' : ¬ (p.kTiles - 1 < 2) := fun h => hlt (hiff.mp h)
    simp only [hlt, hge', decide_false, ↓reduceIte]
    refine ⟨by reg_step; rw [hpc], by reg_step; rw [hinst]; omega, by reg_step; rw [hq],
      by reg_step; exact hst, by reg_step; exact hr64, by reg_step; exact hr41,
      by reg_step, by reg_simp; rw [hdec], by reg_step, ?_⟩
    simp only [MachineState.write, MachineState.advance, MachineState.emitMemory,
      Bool.false_eq_true, ↓reduceIte, hinst, loadSharedU32Event, thread]

theorem fixed_consumer_main_iter (p : Params) (profile : MachineProfile) (O : Oracle)
    (hkBound : p.kTiles ≤ 15) (s idx : Nat) (hidx1 : 1 ≤ idx) (hidxK : idx + 1 < p.kTiles)
    (acc wv : Word32) (st : MachineState) (hs : ConsumerMainLoopState p s idx acc st)
    (hO : O (s + 1 + idx) = .scalar (.bits 32 wv)) :
    let st' := runFrom fixedProgram tid1 profile p O st 8
    st'.pc = (if idx + 2 < p.kTiles then 38 else 46) ∧
    st'.instruction = 21 + 3 * s + 8 * idx ∧
    st'.query = s + 1 + (idx + 1) ∧
    st'.status = .running ∧
    st'.registers 64 = some (.bits 64 (BitVec.ofNat 64 p.outBase)) ∧
    st'.registers 41 = some (.bits 32 0#32) ∧
    st'.registers 59 = some (.bits 32 (BitVec.ofNat 32 (idx + 1))) ∧
    st'.registers 55 = some (.bits 32 (BitVec.ofNat 32 (p.kTiles - (idx + 1)))) ∧
    st'.registers 58 = some (.bits 32 (acc + wv)) ∧
    st'.events = st.events ++
      [loadSharedU32Event tid1 weakAttrs (4 * idx) (by omega) (23 + 3 * s + 8 * (idx - 1)) wv] := by
  let P := fixedProgram
  let T := MachineState.tick P geometry (coord tid1) profile (memory p) O
  have h2val : (2#32 : Word32).toNat = 2 := rfl
  have hshl := ofNat32_shl2 idx (by omega)
  have hinc := ofNat32_add_one idx (by omega)
  have hdec := add_neg1_ofNat32 (p.kTiles - idx) (by omega) (by omega)
  have hsub : p.kTiles - idx - 1 = p.kTiles - (idx + 1) := by omega
  rw [hsub] at hdec
  have hcmp := cmp_gt_u32_ofNat (p.kTiles - (idx + 1)) 1 (by omega) (by decide)
  have h0 : runFrom P tid1 profile p O st 0 = st := rfl
  have h1 := (congrArg T h0).trans (step_shl_w32_imm P p profile tid1 O st 46 59
    (BitVec.ofNat 32 idx) 2#32 (by decide) hs.status (by rw [hs.pc]; rfl) hs.r59)
  have h2 := (congrArg T h1).trans (step_add_w32 P p profile tid1 O _ 48 (.register 41) (.register 46)
    0#32 (BitVec.ofNat 32 (4 * idx)) (by reg_step; exact hs.status) (by reg_step; rw [hs.pc]; rfl)
    (by simp only [MachineState.operand]; reg_step; rw [hs.r41])
    (by simp only [MachineState.operand]; reg_step; rw [h2val, hshl]))
  have h3 := (congrArg T h2).trans (step_shared_load_reg_forward P p profile tid1 O _ weakAttrs
    (Or.inl rfl) 49 48 (4 * idx) (by omega) (by omega) wv
    (by reg_step; exact hs.status) (by reg_step; rw [hs.pc]; rfl)
    (by reg_step; simp) (by reg_step; rw [hs.query]; exact hO))
  have h4 := (congrArg T h3).trans (step_add_w32 P p profile tid1 O _ 58 (.register 49) (.register 58)
    wv acc (by reg_step; exact hs.status) (by reg_step; rw [hs.pc]; rfl)
    (by simp only [MachineState.operand]; reg_step)
    (by simp only [MachineState.operand]; reg_step; rw [hs.r58]))
  have h5 := (congrArg T h4).trans (step_add_w32 P p profile tid1 O _ 59 (.register 59) (.immediate (.bits 32 1))
    (BitVec.ofNat 32 idx) 1#32 (by reg_step; exact hs.status) (by reg_step; rw [hs.pc]; rfl)
    (by simp only [MachineState.operand]; reg_step; rw [hs.r59]) rfl)
  have h6 := (congrArg T h5).trans (step_add_w32 P p profile tid1 O _ 55 (.register 55)
    (.immediate (.bits 32 4294967295#32)) (BitVec.ofNat 32 (p.kTiles - idx)) 4294967295#32
    (by reg_step; exact hs.status) (by reg_step; rw [hs.pc]; rfl)
    (by simp only [MachineState.operand]; reg_step; rw [hs.r55]) rfl)
  have h7 := (congrArg T h6).trans (step_cmp_w32 P p profile tid1 O _ .gt false 7 (.register 55)
    (.immediate (.bits 32 1)) (BitVec.ofNat 32 (p.kTiles - (idx + 1))) 1#32
    (by reg_step; exact hs.status) (by reg_step; rw [hs.pc]; rfl)
    (by simp only [MachineState.operand]; reg_simp; rw [hdec]) rfl)
  have h8 := (congrArg T h7).trans (step_branch_guard P p profile tid1 O _ 7 38
    (decide (p.kTiles - (idx + 1) > 1))
    (by reg_step; exact hs.status) (by reg_step; rw [hs.pc]; rfl) (by reg_simp; rw [hcmp]))
  dsimp only
  rw [show runFrom P tid1 profile p O st 8 = _ from h8]
  have hiff : (p.kTiles - (idx + 1) > 1) ↔ (idx + 2 < p.kTiles) := by omega
  by_cases hlt : idx + 2 < p.kTiles <;>
    (have hlt' : (p.kTiles - (idx + 1) > 1) ↔ (idx + 2 < p.kTiles) := hiff;
     simp only [hlt, hlt', decide_true, decide_false, ↓reduceIte]) <;>
    refine ⟨by reg_step; try (rw [hs.pc]), by reg_step; rw [hs.inst]; omega,
      by reg_step; rw [hs.query]; omega, by reg_step; exact hs.status,
      by reg_step; exact hs.r64, by reg_step; exact hs.r41,
      by reg_simp; rw [hinc], by reg_simp; rw [hdec],
      by reg_simp; rw [BitVec.add_comm], ?_⟩ <;>
    · simp only [MachineState.write, MachineState.advance, MachineState.emitMemory,
        Bool.false_eq_true, ↓reduceIte, hs.inst, loadSharedU32Event, thread]
      have h23 : 21 + 3 * s + 8 * (idx - 1) + 1 + 1 = 23 + 3 * s + 8 * (idx - 1) := by omega
      rw [h23]

theorem fixed_consumer_tail_and_epilogue (p : Params) (profile : MachineProfile) (O : Oracle)
    (outNoWrap : p.outBase + 4 ≤ 2^64) (outAligned : p.outBase % 4 = 0)
    (disjoint : p.aBase + 64 ≤ p.outBase ∨ p.outBase + 4 ≤ p.aBase)
    (hkPos : 1 ≤ p.kTiles) (hkBound : p.kTiles ≤ 15) (s : Nat) (w : Nat → Word32)
    (st : MachineState) (hs : ConsumerTailState p s (wordSum w (if p.kTiles = 1 then 1 else p.kTiles - 1)) st)
    (hOlast : p.kTiles ≥ 2 → O (s + p.kTiles) = .scalar (.bits 32 (w (p.kTiles - 1)))) :
    let remSteps := if p.kTiles = 1 then 4 else 8
    let stEnd := runFrom fixedProgram tid1 profile p O st remSteps
    stEnd.status = .exited ∧
    (runFrom fixedProgram tid1 profile p O st (remSteps - 1)).status = .running ∧
    stEnd.events = st.events ++
      (if p.kTiles = 1 then [] else
        [loadSharedU32Event tid1 weakAttrs (4 * (p.kTiles - 1)) (by omega)
          (consumerTileInst s p.kTiles (p.kTiles - 1)) (w (p.kTiles - 1))]) ++
      [storeGlobalU32Event tid1 p.outBase outNoWrap (consumerStoreInst s p.kTiles) (wordSum w p.kTiles),
       exitEvent tid1 (consumerExitInst s p.kTiles)] := by
  let P := fixedProgram
  let T := MachineState.tick P geometry (coord tid1) profile (memory p) O
  have h0 : runFrom P tid1 profile p O st 0 = st := rfl
  by_cases hk1 : p.kTiles = 1
  · simp only [hk1, ↓reduceIte] at hs ⊢
    have hr55' : st.registers 55 = some (.bits 32 0#32) := by simpa [hk1] using hs.r55
    have h1 := (congrArg T h0).trans (step_cmp_w32 P p profile tid1 O st .ne true 8 (.register 55)
      (.immediate (.bits 32 1)) 0#32 1#32 hs.status (by rw [hs.pc]; rfl)
      (by simp only [MachineState.operand]; rw [hr55']) rfl)
    have h2 := (congrArg T h1).trans (step_branch_guard P p profile tid1 O _ 8 52 true
      (by reg_step; exact hs.status) (by reg_step; rw [hs.pc]; rfl) (by reg_step))
    have h3 := (congrArg T h2).trans (step_globalOut_store P p profile tid1 O _ 58 64
      outNoWrap outAligned disjoint (wordSum w 1)
      (by reg_step; exact hs.status) (by reg_step)
      (by reg_step; exact hs.r58) (by reg_step; exact hs.r64))
    have h4 := (congrArg T h3).trans (step_exit P p profile tid1 O _
      (by reg_step; exact hs.status) (by reg_step))
    refine ⟨?_, ?_, ?_⟩
    · rw [show runFrom P tid1 profile p O st 4 = _ from h4]
    · rw [show runFrom P tid1 profile p O st 3 = _ from h3]; reg_step; exact hs.status
    · rw [show runFrom P tid1 profile p O st 4 = _ from h4]
      have hinst : st.instruction = 20 + 3 * s := by simpa [hk1] using hs.inst
      simp only [MachineState.write, MachineState.advance, MachineState.emitMemory,
        hinst, storeGlobalU32Event, exitEvent, consumerStoreInst, consumerExitInst,
        consumerStoreStep, ↓reduceIte, thread, List.append_nil, List.append_assoc,
        List.cons_append, List.nil_append]
      have h22 : 20 + 3 * s + 1 + 1 = 21 + 3 * s + 1 := by omega
      have h23 : 20 + 3 * s + 1 + 1 + 1 = 21 + 3 * s + 2 := by omega
      rw [h23, h22]
  · have hk2 : p.kTiles ≥ 2 := by omega
    simp only [hk1, ↓reduceIte] at hs ⊢
    have hr55' : st.registers 55 = some (.bits 32 1#32) := by simpa [hk1] using hs.r55
    have hr59' : st.registers 59 = some (.bits 32 (BitVec.ofNat 32 (p.kTiles - 1))) := by simpa [hk1] using hs.r59
    have hq' : st.query = s + p.kTiles := by simpa [hk1] using hs.query
    have h2val : (2#32 : Word32).toNat = 2 := rfl
    have hshl := ofNat32_shl2 (p.kTiles - 1) (by omega)
    have h1 := (congrArg T h0).trans (step_cmp_w32 P p profile tid1 O st .ne true 8 (.register 55)
      (.immediate (.bits 32 1)) 1#32 1#32 hs.status (by rw [hs.pc]; rfl)
      (by simp only [MachineState.operand]; rw [hr55']) rfl)
    have h2 := (congrArg T h1).trans (step_branch_guard P p profile tid1 O _ 8 52 false
      (by reg_step; exact hs.status) (by reg_step; rw [hs.pc]; rfl) (by reg_step))
    have h3 := (congrArg T h2).trans (step_shl_w32_imm P p profile tid1 O _ 50 59
      (BitVec.ofNat 32 (p.kTiles - 1)) 2#32 (by decide)
      (by reg_step; exact hs.status) (by reg_step; rw [hs.pc]; rfl) (by reg_step; exact hr59'))
    have h4 := (congrArg T h3).trans (step_add_w32 P p profile tid1 O _ 52 (.register 41) (.register 50)
      0#32 (BitVec.ofNat 32 (4 * (p.kTiles - 1)))
      (by reg_step; exact hs.status) (by reg_step; rw [hs.pc]; rfl)
      (by simp only [MachineState.operand]; reg_step; rw [hs.r41])
      (by simp only [MachineState.operand]; reg_step; rw [h2val, hshl]))
    have h5 := (congrArg T h4).trans (step_shared_load_reg_forward P p profile tid1 O _ weakAttrs
      (Or.inl rfl) 53 52 (4 * (p.kTiles - 1)) (by omega) (by omega) (w (p.kTiles - 1))
      (by reg_step; exact hs.status) (by reg_step; rw [hs.pc]; rfl)
      (by reg_step; simp) (by reg_step; rw [hq']; exact hOlast hk2))
    have h6 := (congrArg T h5).trans (step_add_w32 P p profile tid1 O _ 58 (.register 53) (.register 58)
      (w (p.kTiles - 1)) (wordSum w (p.kTiles - 1))
      (by reg_step; exact hs.status) (by reg_step; rw [hs.pc]; rfl)
      (by simp only [MachineState.operand]; reg_step)
      (by simp only [MachineState.operand]; reg_step; rw [hs.r58]))
    have hsum : w (p.kTiles - 1) + wordSum w (p.kTiles - 1) = wordSum w p.kTiles := by
      rw [BitVec.add_comm]
      have hkEq : p.kTiles = (p.kTiles - 1) + 1 := by omega
      conv_rhs => rw [hkEq, wordSum]
    have h7 := (congrArg T h6).trans (step_globalOut_store P p profile tid1 O _ 58 64
      outNoWrap outAligned disjoint (wordSum w p.kTiles)
      (by reg_step; exact hs.status) (by reg_step; rw [hs.pc]; rfl)
      (by reg_simp; rw [hsum]) (by reg_step; exact hs.r64))
    have h8 := (congrArg T h7).trans (step_exit P p profile tid1 O _
      (by reg_step; exact hs.status) (by reg_step; rw [hs.pc]; rfl))
    refine ⟨?_, ?_, ?_⟩
    · rw [show runFrom P tid1 profile p O st 8 = _ from h8]
    · rw [show runFrom P tid1 profile p O st 7 = _ from h7]; reg_step; exact hs.status
    · rw [show runFrom P tid1 profile p O st 8 = _ from h8]
      simp only [MachineState.write, MachineState.advance, MachineState.emitMemory,
        Bool.false_eq_true, ↓reduceIte, hs.inst, loadSharedU32Event, storeGlobalU32Event, exitEvent,
        consumerTileInst, consumerStoreInst, consumerExitInst, consumerStoreStep,
        thread, List.append_assoc, List.cons_append, List.nil_append]
      by_cases hk2eq : p.kTiles = 2
      · simp only [hk2eq, show (2 : Nat) < 3 by decide, show ¬ (2 : Nat) = 1 by decide,
          show ¬ (2 - 1 : Nat) = 0 by decide, show ¬ (2 - 1 + 1 < 2) by decide, ↓reduceIte]
        have ha : 20 + 3 * s + 1 + 1 + 1 + 1 = 24 + 3 * s := by omega
        have hb : 20 + 3 * s + 1 + 1 + 1 + 1 + 1 + 1 = 25 + 3 * s + 1 := by omega
        have hc : 20 + 3 * s + 1 + 1 + 1 + 1 + 1 + 1 + 1 = 25 + 3 * s + 2 := by omega
        rw [hc, hb, ha]
      · have hk3 : ¬ (p.kTiles < 3) := by omega
        have hj0 : ¬ (p.kTiles - 1 = 0) := by omega
        have hjK : ¬ (p.kTiles - 1 + 1 < p.kTiles) := by omega
        simp only [hk1, hk2eq, hk3, hj0, hjK, ↓reduceIte]
        have ha : 21 + 3 * s + 8 * (p.kTiles - 2) + 1 + 1 + 1 + 1 = 25 + 3 * s + 8 * (p.kTiles - 2) := by omega
        have hb : 21 + 3 * s + 8 * (p.kTiles - 2) + 1 + 1 + 1 + 1 + 1 + 1 = 26 + 3 * s + 8 * (p.kTiles - 2) + 1 := by omega
        have hc : 21 + 3 * s + 8 * (p.kTiles - 2) + 1 + 1 + 1 + 1 + 1 + 1 + 1 = 26 + 3 * s + 8 * (p.kTiles - 2) + 2 := by omega
        rw [hc, hb, ha]

/-! ### Consumer Main Loop Iteration (Forward) & Full Forward/Backward Theorems -/

private theorem consumer_main_loop_go (p : Params) (profile : MachineProfile) (O : Oracle)
    (hk3 : 3 ≤ p.kTiles) (hkBound : p.kTiles ≤ 15) (s : Nat) (w : Nat → Word32)
    (pfx : List (Event SymbolicByte))
    (hO : ∀ idx, 1 ≤ idx → idx + 1 < p.kTiles → O (s + 1 + idx) = .scalar (.bits 32 (w idx))) :
    ∀ rem idx, 1 ≤ idx → (hsum : idx + rem = p.kTiles - 1) → 1 ≤ rem → ∀ st,
      ConsumerMainLoopState p s idx (wordSum w idx) st →
      st.events = pfx ++ consumerTileEvents s p.kTiles hkBound w idx (by omega) →
      let stEnd := runFrom fixedProgram tid1 profile p O st (8 * rem)
      ConsumerTailState p s (wordSum w (p.kTiles - 1)) stEnd ∧
      stEnd.events = pfx ++ consumerTileEvents s p.kTiles hkBound w (p.kTiles - 1) (by omega) := by
  intro rem
  induction rem with
  | zero => intro _ _ _ h1; omega
  | succ rem ih =>
    intro idx hidx1 hsum _ st hs hev
    have hsplit : 8 * (rem + 1) = 8 + 8 * rem := by omega
    dsimp only
    rw [hsplit, runFrom_add]
    have hstep := fixed_consumer_main_iter p profile O hkBound s idx hidx1 (by omega)
      (wordSum w idx) (w idx) st hs (hO idx hidx1 (by omega))
    rcases hstep with ⟨hpc, hinst, hq, hst, hr64, hr41, hr59, hr55, hr58, hev'⟩
    have hinstTile : consumerTileInst s p.kTiles idx = 23 + 3 * s + 8 * (idx - 1) := by
      unfold consumerTileInst
      have hne0 : idx ≠ 0 := by omega
      have hltK : idx + 1 < p.kTiles := by omega
      simp [hne0, hltK]
    have hevNext : (runFrom fixedProgram tid1 profile p O st 8).events =
        pfx ++ consumerTileEvents s p.kTiles hkBound w (idx + 1) (by omega) := by
      rw [hev', hev, List.append_assoc, ← hinstTile]; rfl
    cases rem with
    | zero =>
      have hidxEq : idx + 1 = p.kTiles - 1 := by omega
      have hnot : ¬ (idx + 2 < p.kTiles) := by omega
      have hnot3 : ¬ (p.kTiles < 3) := by omega
      have hnot1 : p.kTiles ≠ 1 := by omega
      simp only [hnot, ↓reduceIte] at hpc
      simp only [runFrom]
      refine ⟨?_, ?_⟩
      · refine ⟨hpc, ?_, ?_, hst, hr64, hr41, ?_, ?_, ?_⟩
        · simp only [hnot3, ↓reduceIte]
          change (runFrom fixedProgram tid1 profile p O st 8).instruction = _
          rw [hinst, show idx = p.kTiles - 2 by omega]
        · simp only [hnot1, ↓reduceIte]
          change (runFrom fixedProgram tid1 profile p O st 8).query = _
          rw [hq]; omega
        · simp only [hnot1, ↓reduceIte]
          change (runFrom fixedProgram tid1 profile p O st 8).registers 59 = _
          rw [hr59, hidxEq]
        · simp only [hnot1, ↓reduceIte]
          change (runFrom fixedProgram tid1 profile p O st 8).registers 55 = _
          rw [hr55, show p.kTiles - (idx + 1) = 1 by omega]
        · change (runFrom fixedProgram tid1 profile p O st 8).registers 58 = _
          rw [hr58, ← hidxEq]; rfl
      · change (runFrom fixedProgram tid1 profile p O st 8).events = _
        have hce : ∀ m (hm : m ≤ p.kTiles), m = idx + 1 →
            consumerTileEvents s p.kTiles hkBound w m hm =
              consumerTileEvents s p.kTiles hkBound w (idx + 1) (by omega) := by
          intro m hm heq; subst heq; rfl
        rw [hevNext, hce (p.kTiles - 1) (by omega) hidxEq.symm]
    | succ rem' =>
      have hlt2 : idx + 2 < p.kTiles := by omega
      simp only [hlt2, ↓reduceIte] at hpc
      have hs' : ConsumerMainLoopState p s (idx + 1) (wordSum w (idx + 1))
          (runFrom fixedProgram tid1 profile p O st 8) :=
        ⟨hpc, hinst, hq, hst, hr64, hr41, hr59, hr55, hr58⟩
      exact ih (idx + 1) (by omega) (by omega) (by omega) _ hs' hevNext

theorem fixed_consumer_after_spin_forward (p : Params) (profile : MachineProfile) (O : Oracle)
    (outNoWrap : p.outBase + 4 ≤ 2^64) (outAligned : p.outBase % 4 = 0)
    (disjoint : p.aBase + 64 ≤ p.outBase ∨ p.outBase + 4 ≤ p.aBase)
    (hkPos : 1 ≤ p.kTiles) (hkBound : p.kTiles ≤ 15) (s : Nat) (ready : Word32) (w : Nat → Word32)
    (hO : ∀ j < p.kTiles, O (s + 1 + j) = .scalar (.bits 32 (w j)))
    (st : MachineState)
    (hpc : st.pc = 32) (hinst : st.instruction = 15 + 3 * s) (hq : st.query = s + 1)
    (hst : st.status = .running)
    (hr26 : st.registers 26 = some (.bits 32 (BitVec.ofNat 32 p.kTiles)))
    (hr64 : st.registers 64 = some (.bits 64 (BitVec.ofNat 64 p.outBase)))
    (hr41 : st.registers 41 = some (.bits 32 0#32))
    (hev : st.events =
      [startEvent tid1, param64Event p tid1 0 1, param64Event p tid1 1 2, param32Event p tid1 3] ++
        spinZeroEvents s ++
        [loadSharedU32Event tid1 acqAttrs 64 (by decide) (12 + 3 * s) ready]) :
    let remTotal := consumerTotalSteps s p.kTiles - (14 + 3 * s)
    let stEnd := runFrom fixedProgram tid1 profile p O st remTotal
    stEnd.status = .exited ∧
    (runFrom fixedProgram tid1 profile p O st (remTotal - 1)).status = .running ∧
    stEnd.events = fixedConsumerEvents p outNoWrap hkBound s ready w := by
  let P := fixedProgram
  let T := MachineState.tick P geometry (coord tid1) profile (memory p) O
  have hpro := fixed_consumer_prologue p profile O hkPos hkBound s st hpc hinst hq hst hr26 hr64 hr41
    (w 0) (by simpa using hO 0 (by omega))
  rcases hpro with ⟨hpc5, hinst5, hq5, hst5, hr64_5, hr41_5, hr59_5, hr55_5, hr58_5, hev5⟩
  have hct1 : consumerTileEvents s p.kTiles hkBound w 1 (by omega) =
      [loadSharedU32Event tid1 weakAttrs 0 (by decide) (15 + 3 * s) (w 0)] := by
    simp [consumerTileEvents, consumerTileInst]
  by_cases hk1 : p.kTiles = 1
  · have hrem : consumerTotalSteps s p.kTiles - (14 + 3 * s) = 5 + 4 := by
      unfold consumerTotalSteps consumerStoreStep; simp [hk1]; omega
    have hrem1 : consumerTotalSteps s p.kTiles - (14 + 3 * s) - 1 = 5 + 3 := by omega
    have hlt3 : p.kTiles < 3 := by omega
    simp only [hlt3, ↓reduceIte] at hpc5
    have htail : ConsumerTailState p s (wordSum w (if p.kTiles = 1 then 1 else p.kTiles - 1))
        (runFrom P tid1 profile p O st 5) := by
      dsimp only [P]
      simp only [hk1, ↓reduceIte]
      exact ⟨hpc5, by simp [hk1, hinst5], by simp [hk1, hq5], hst5, hr64_5, hr41_5,
        by simp [hk1, hr59_5], by simp [hk1, hr55_5], by simpa [wordSum_one] using hr58_5⟩
    have hte := fixed_consumer_tail_and_epilogue p profile O outNoWrap outAligned disjoint
      hkPos hkBound s w _ htail (fun h => by omega)
    simp only [hk1, ↓reduceIte] at hte
    dsimp only
    rw [hrem, show (5 + 4 - 1 : Nat) = 5 + 3 from rfl, runFrom_add, runFrom_add]
    refine ⟨hte.1, hte.2.1, ?_⟩
    rw [hte.2.2, hev5, hev]
    simp only [fixedConsumerEvents, List.append_nil, List.append_assoc]
    have hce1 : consumerTileEvents s p.kTiles hkBound w p.kTiles le_rfl =
        [loadSharedU32Event tid1 weakAttrs 0 (by decide) (15 + 3 * s) (w 0)] := by
      have : ∀ m (hm : m ≤ p.kTiles), m = 1 →
          consumerTileEvents s p.kTiles hkBound w m hm =
            [loadSharedU32Event tid1 weakAttrs 0 (by decide) (15 + 3 * s) (w 0)] := by
        intro m hm heq; subst heq; exact hct1
      exact this p.kTiles le_rfl hk1
    rw [hce1]; simp [hk1]
  · by_cases hk2 : p.kTiles = 2
    · have hrem : consumerTotalSteps s p.kTiles - (14 + 3 * s) = 5 + 8 := by
        unfold consumerTotalSteps consumerStoreStep; simp [hk1, hk2]; omega
      have hlt3 : p.kTiles < 3 := by omega
      simp only [hlt3, ↓reduceIte] at hpc5
      have htail : ConsumerTailState p s (wordSum w (if p.kTiles = 1 then 1 else p.kTiles - 1))
          (runFrom P tid1 profile p O st 5) := by
        dsimp only [P]
        simp only [hk1, ↓reduceIte]
        exact ⟨hpc5, by simp [hlt3, hinst5], by simp [hk1, hk2, hq5], hst5, hr64_5, hr41_5,
          by simp [hk1, hk2, hr59_5], by simp [hk1, hk2, hr55_5], by simpa [hk2, wordSum_one] using hr58_5⟩
      have hte := fixed_consumer_tail_and_epilogue p profile O outNoWrap outAligned disjoint
        hkPos hkBound s w _ htail (fun _ => by simpa [hk2] using hO 1 (by omega))
      simp only [hk1, ↓reduceIte] at hte
      dsimp only
      rw [hrem, show (5 + 8 - 1 : Nat) = 5 + 7 from rfl, runFrom_add, runFrom_add]
      refine ⟨hte.1, hte.2.1, ?_⟩
      rw [hte.2.2, hev5, hev]
      simp only [fixedConsumerEvents, List.append_assoc]
      have hce2 : consumerTileEvents s p.kTiles hkBound w p.kTiles le_rfl =
          [loadSharedU32Event tid1 weakAttrs 0 (by decide) (15 + 3 * s) (w 0),
           loadSharedU32Event tid1 weakAttrs (4 * (p.kTiles - 1)) (by omega)
             (consumerTileInst s p.kTiles (p.kTiles - 1)) (w (p.kTiles - 1))] := by
        have : ∀ m (hm : m ≤ p.kTiles), m = 2 →
            consumerTileEvents s p.kTiles hkBound w m hm =
              consumerTileEvents s p.kTiles hkBound w 1 (by omega) ++
                [loadSharedU32Event tid1 weakAttrs (4 * (p.kTiles - 1)) (by omega)
                  (consumerTileInst s p.kTiles (p.kTiles - 1)) (w (p.kTiles - 1))] := by
          intro m hm heq; subst heq; simp [consumerTileEvents, hk2]
        rw [this p.kTiles le_rfl hk2, hct1]; rfl
      rw [hce2]; simp [List.append_assoc]
    · have hk3 : 3 ≤ p.kTiles := by omega
      have hlt3 : ¬ (p.kTiles < 3) := by omega
      simp only [hlt3, ↓reduceIte] at hpc5
      -- Step PC 37: mov r59, 1
      have h37 := step_mov_imm32 P p profile tid1 O (runFrom P tid1 profile p O st 5) 59 1#32
        hst5 (by rw [hpc5]; rfl)
      have hs6 : ConsumerMainLoopState p s 1 (wordSum w 1) (runFrom P tid1 profile p O st 6) := by
        have h6eq : runFrom P tid1 profile p O st 6 =
            MachineState.tick P geometry (coord tid1) profile (memory p) O (runFrom P tid1 profile p O st 5) := rfl
        rw [h6eq, h37]
        exact ⟨by reg_step; rw [hpc5], by reg_step; rw [hinst5]; omega, by reg_step; exact hq5,
          by reg_step; exact hst5, by reg_step; exact hr64_5, by reg_step; exact hr41_5,
          by reg_step, by reg_step; exact hr55_5, by reg_step; simpa [wordSum_one] using hr58_5⟩
      have hev6 : (runFrom P tid1 profile p O st 6).events =
          ([startEvent tid1, param64Event p tid1 0 1, param64Event p tid1 1 2, param32Event p tid1 3] ++
            spinZeroEvents s ++
            [loadSharedU32Event tid1 acqAttrs 64 (by decide) (12 + 3 * s) ready]) ++
          consumerTileEvents s p.kTiles hkBound w 1 (by omega) := by
        have h6eq : runFrom P tid1 profile p O st 6 =
            MachineState.tick P geometry (coord tid1) profile (memory p) O (runFrom P tid1 profile p O st 5) := rfl
        rw [h6eq, h37]; reg_step; rw [hev5, hev, hct1]
      have hloop := consumer_main_loop_go p profile O hk3 hkBound s w
        ([startEvent tid1, param64Event p tid1 0 1, param64Event p tid1 1 2, param32Event p tid1 3] ++
          spinZeroEvents s ++
          [loadSharedU32Event tid1 acqAttrs 64 (by decide) (12 + 3 * s) ready])
        (fun idx _ hlt => hO idx (by omega))
        (p.kTiles - 2) 1 le_rfl (by omega) (by omega) _ hs6 hev6
      have htail : ConsumerTailState p s (wordSum w (if p.kTiles = 1 then 1 else p.kTiles - 1))
          (runFrom P tid1 profile p O (runFrom P tid1 profile p O st 6) (8 * (p.kTiles - 2))) := by
        simpa [hk1] using hloop.1
      have hte := fixed_consumer_tail_and_epilogue p profile O outNoWrap outAligned disjoint
        hkPos hkBound s w _ htail (fun _ => by
          have : s + 1 + (p.kTiles - 1) = s + p.kTiles := by omega
          rw [← this]; exact hO (p.kTiles - 1) (by omega))
      simp only [hk1, ↓reduceIte] at hte
      have hrem : consumerTotalSteps s p.kTiles - (14 + 3 * s) = 6 + 8 * (p.kTiles - 2) + 8 := by
        unfold consumerTotalSteps consumerStoreStep; simp [hk1, hk2]; omega
      dsimp only
      rw [hrem, show 6 + 8 * (p.kTiles - 2) + 8 - 1 = 6 + 8 * (p.kTiles - 2) + 7 by omega,
        runFrom_add, runFrom_add, runFrom_add, runFrom_add]
      refine ⟨hte.1, hte.2.1, ?_⟩
      rw [hte.2.2, hloop.2]
      have hceLast : consumerTileEvents s p.kTiles hkBound w p.kTiles le_rfl =
          consumerTileEvents s p.kTiles hkBound w (p.kTiles - 1) (by omega) ++
            [loadSharedU32Event tid1 weakAttrs (4 * (p.kTiles - 1)) (by omega)
              (consumerTileInst s p.kTiles (p.kTiles - 1)) (w (p.kTiles - 1))] := by
        have : ∀ m (hm : m ≤ p.kTiles), m = (p.kTiles - 1) + 1 →
            consumerTileEvents s p.kTiles hkBound w m hm =
              consumerTileEvents s p.kTiles hkBound w (p.kTiles - 1) (by omega) ++
                [loadSharedU32Event tid1 weakAttrs (4 * (p.kTiles - 1)) (by omega)
                  (consumerTileInst s p.kTiles (p.kTiles - 1)) (w (p.kTiles - 1))] := by
          intro m hm heq; subst heq; rfl
        exact this p.kTiles le_rfl (by omega)
      simp only [fixedConsumerEvents, hceLast, List.append_assoc]

theorem fixed_consumer_forward_0 (p : Params) (profile : MachineProfile) (O : Oracle)
    (outNoWrap : p.outBase + 4 ≤ 2^64) (outAligned : p.outBase % 4 = 0)
    (disjoint : p.aBase + 64 ≤ p.outBase ∨ p.outBase + 4 ≤ p.aBase)
    (hkPos : 1 ≤ p.kTiles) (hkBound : p.kTiles ≤ 15)
    (ready : Word32) (hready : ready ≠ 0#32) (w : Nat → Word32)
    (hO0 : O 0 = .scalar (.bits 32 ready))
    (hOw : ∀ j < p.kTiles, O (1 + j) = .scalar (.bits 32 (w j))) :
    let st := MachineState.run fixedProgram geometry (coord tid1) profile (memory p) O (consumerTotalSteps 0 p.kTiles)
    st.status = .exited ∧ st.events = fixedConsumerEvents p outNoWrap hkBound 0 ready w := by
  obtain ⟨hs11, hev11⟩ := fixed_consumer_setup p profile O
  have hspin := fixed_consumer_spin_iter p profile O 0 _ hs11 ready hO0
  simp only [hready, ↓reduceIte] at hspin
  rcases hspin with ⟨hpc, hinst, hq, hst, hr26, hr64, hr41, _, hev14⟩
  have hafter := fixed_consumer_after_spin_forward p profile O outNoWrap outAligned disjoint
    hkPos hkBound 0 ready w (fun j hj => by simpa using hOw j hj)
    (runFrom fixedProgram tid1 profile p O (MachineState.run fixedProgram geometry (coord tid1) profile (memory p) O 11) 3)
    hpc hinst hq hst hr26 hr64 hr41 (by rw [hev14, hev11]; simp [spinZeroEvents])
  have htot : consumerTotalSteps 0 p.kTiles = 11 + 3 + (consumerTotalSteps 0 p.kTiles - (14 + 3 * 0)) := by
    unfold consumerTotalSteps consumerStoreStep; split_ifs <;> omega
  dsimp only
  rw [htot, run_add_eq_runFrom, run_add_eq_runFrom]
  exact ⟨hafter.1, hafter.2.2⟩

/-! ### Consumer Backward Trace (Arbitrary Spins `s ≥ 0` and Exiting Run) -/

theorem fixed_consumer_backward (p : Params) (profile : MachineProfile) (O : Oracle)
    (outNoWrap : p.outBase + 4 ≤ 2^64) (outAligned : p.outBase % 4 = 0)
    (disjoint : p.aBase + 64 ≤ p.outBase ∨ p.outBase + 4 ≤ p.aBase)
    (hkPos : 1 ≤ p.kTiles) (hkBound : p.kTiles ≤ 15)
    (steps : Nat)
    (hexit : (MachineState.run fixedProgram geometry (coord tid1) profile (memory p) O steps).status = .exited) :
    ∃ (s : Nat) (ready : Word32) (w : Nat → Word32),
      ready ≠ 0#32 ∧
      (MachineState.run fixedProgram geometry (coord tid1) profile (memory p) O steps).events =
        fixedConsumerEvents p outNoWrap hkBound s ready w := by
  let P := fixedProgram
  let R := MachineState.run P geometry (coord tid1) profile (memory p) O
  let T := MachineState.tick P geometry (coord tid1) profile (memory p) O
  -- Phase 1: extract spin count s and exiting ready ≠ 0#32 by induction on remaining fuel `fuel`
  have hspin_exit : ∀ fuel j, steps ≤ (11 + 3 * j) + fuel →
      ConsumerSpinState p j (R (11 + 3 * j)) →
      (R (11 + 3 * j)).events =
        [startEvent tid1, param64Event p tid1 0 1, param64Event p tid1 1 2, param32Event p tid1 3] ++
          spinZeroEvents j →
      ∃ (s : Nat) (ready : Word32), ready ≠ 0#32 ∧
        (R (14 + 3 * s)).pc = 32 ∧
        (R (14 + 3 * s)).instruction = 15 + 3 * s ∧
        (R (14 + 3 * s)).query = s + 1 ∧
        (R (14 + 3 * s)).status = .running ∧
        (R (14 + 3 * s)).registers 26 = some (.bits 32 (BitVec.ofNat 32 p.kTiles)) ∧
        (R (14 + 3 * s)).registers 64 = some (.bits 64 (BitVec.ofNat 64 p.outBase)) ∧
        (R (14 + 3 * s)).registers 41 = some (.bits 32 0#32) ∧
        (R (14 + 3 * s)).events =
          [startEvent tid1, param64Event p tid1 0 1, param64Event p tid1 1 2, param32Event p tid1 3] ++
            spinZeroEvents s ++
            [loadSharedU32Event tid1 acqAttrs 64 (by decide) (12 + 3 * s) ready] := by
    intro fuel
    induction fuel with
    | zero =>
      intro j hle hs _
      have hlt := MachineState.running_index_before_exit P geometry (coord tid1) profile (memory p) O
        steps (11 + 3 * j) hexit hs.status
      omega
    | succ fuel ih =>
      intro j hle hs hev
      have hlt := MachineState.running_index_before_exit P geometry (coord tid1) profile (memory p) O
        steps (11 + 3 * j) hexit hs.status
      have hnf := tick_load_running_of_exit P p profile tid1 O steps (11 + 3 * j)
        ⟨.unsigned .w32, .sharedCTA, acqAttrs, 39, ⟨.register 40, 0⟩⟩
        hexit hlt hs.status (by rw [hs.pc]; rfl)
      obtain ⟨rv, hOj, _⟩ := step_shared_load_reg_backward P p profile tid1 O (R (11 + 3 * j))
        acqAttrs (Or.inr rfl) 39 40 64 (by decide) (by decide) hs.status (by rw [hs.pc]; rfl) hs.r40 hnf
      rw [hs.query] at hOj
      have hstep := fixed_consumer_spin_iter p profile O j (R (11 + 3 * j)) hs rv hOj
      have heq3 : R (14 + 3 * j) = runFrom P tid1 profile p O (R (11 + 3 * j)) 3 := by
        dsimp only [R]; rw [show 14 + 3 * j = (11 + 3 * j) + 3 by omega]
        exact run_add_eq_runFrom P tid1 profile p O (11 + 3 * j) 3
      rcases hstep with ⟨hpc, hinst, hq, hst, hr26, hr64, hr41, hr40, hev'⟩
      by_cases hrv : rv = 0#32
      · subst hrv
        simp only [↓reduceIte] at hpc
        have h14 : 11 + 3 * (j + 1) = 14 + 3 * j := by omega
        have hs' : ConsumerSpinState p (j + 1) (R (11 + 3 * (j + 1))) := by
          rw [h14, heq3]; exact ⟨hpc, hinst, hq, hst, hr26, hr64, hr41, hr40⟩
        have hev'' : (R (11 + 3 * (j + 1))).events =
            [startEvent tid1, param64Event p tid1 0 1, param64Event p tid1 1 2, param32Event p tid1 3] ++
              spinZeroEvents (j + 1) := by
          rw [h14, heq3, hev', hev, List.append_assoc]; rfl
        have hlt3 := MachineState.running_index_before_exit P geometry (coord tid1) profile (memory p) O
          steps (11 + 3 * (j + 1)) hexit hs'.status
        exact ih (j + 1) (by omega) hs' hev''
      · simp only [hrv, ↓reduceIte] at hpc
        refine ⟨j, rv, hrv, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · rw [heq3]; exact hpc
        · rw [heq3]; rw [hinst]; omega
        · rw [heq3]; exact hq
        · rw [heq3]; exact hst
        · rw [heq3]; exact hr26
        · rw [heq3]; exact hr64
        · rw [heq3]; exact hr41
        · rw [heq3, hev', hev]
  obtain ⟨hs11, hev11⟩ := fixed_consumer_setup p profile O
  obtain ⟨s, ready, hready, hpc32, hinst32, hq32, hst32, hr26_32, hr64_32, hr41_32, hev32⟩ :=
    hspin_exit steps 0 (by omega) hs11 (by simpa [spinZeroEvents] using hev11)
  -- Phase 2: extract w 0 at step 14 + 3 * s (PC 32)
  have hlt32 := MachineState.running_index_before_exit P geometry (coord tid1) profile (memory p) O
    steps (14 + 3 * s) hexit hst32
  have hnf0 := tick_load_running_of_exit P p profile tid1 O steps (14 + 3 * s)
    ⟨.unsigned .w32, .sharedCTA, weakAttrs, 58, ⟨.immediate (.bits 32 0), 0⟩⟩
    hexit hlt32 hst32 (by rw [hpc32]; rfl)
  obtain ⟨w0, hOw0, _⟩ := step_shared_load_imm_backward P p profile tid1 O (R (14 + 3 * s)) 58 0
    (by decide) (by decide) hst32 (by rw [hpc32]; rfl) hnf0
  rw [hq32] at hOw0
  have hpro := fixed_consumer_prologue p profile O hkPos hkBound s (R (14 + 3 * s))
    hpc32 hinst32 hq32 hst32 hr26_32 hr64_32 hr41_32 w0 hOw0
  rcases hpro with ⟨hpc5, hinst5, hq5, hst5, hr64_5, hr41_5, hr59_5, hr55_5, hr58_5, _⟩
  have h19eq : R (19 + 3 * s) = runFrom P tid1 profile p O (R (14 + 3 * s)) 5 := by
    dsimp only [R]; rw [show 19 + 3 * s = (14 + 3 * s) + 5 by omega]
    exact run_add_eq_runFrom P tid1 profile p O (14 + 3 * s) 5
  -- Helper to extract the tail load (when K ≥ 2) given ConsumerTailState at tailStep
  have extract_tail : ∀ (tailStep : Nat) (acc : Word32),
      ConsumerTailState p s acc (R tailStep) → p.kTiles ≥ 2 →
      ∃ wLast : Word32, O (s + p.kTiles) = .scalar (.bits 32 wLast) := by
    intro tailStep acc hts hk2
    have hk1 : p.kTiles ≠ 1 := by omega
    have hr55' : (R tailStep).registers 55 = some (.bits 32 1#32) := by simpa [hk1] using hts.r55
    have hr59' : (R tailStep).registers 59 = some (.bits 32 (BitVec.ofNat 32 (p.kTiles - 1))) := by simpa [hk1] using hts.r59
    have hq' : (R tailStep).query = s + p.kTiles := by simpa [hk1] using hts.query
    have h2val : (2#32 : Word32).toNat = 2 := rfl
    have hshl := ofNat32_shl2 (p.kTiles - 1) (by omega)
    have h0 : runFrom P tid1 profile p O (R tailStep) 0 = R tailStep := rfl
    have h1 := (congrArg T h0).trans (step_cmp_w32 P p profile tid1 O _ .ne true 8 (.register 55)
      (.immediate (.bits 32 1)) 1#32 1#32 hts.status (by rw [hts.pc]; rfl)
      (by simp only [MachineState.operand]; rw [hr55']) rfl)
    have h2 := (congrArg T h1).trans (step_branch_guard P p profile tid1 O _ 8 52 false
      (by reg_step; exact hts.status) (by reg_step; rw [hts.pc]; rfl) (by reg_step))
    have h3 := (congrArg T h2).trans (step_shl_w32_imm P p profile tid1 O _ 50 59
      (BitVec.ofNat 32 (p.kTiles - 1)) 2#32 (by decide)
      (by reg_step; exact hts.status) (by reg_step; rw [hts.pc]; rfl) (by reg_step; exact hr59'))
    have h4 := (congrArg T h3).trans (step_add_w32 P p profile tid1 O _ 52 (.register 41) (.register 50)
      0#32 (BitVec.ofNat 32 (4 * (p.kTiles - 1)))
      (by reg_step; exact hts.status) (by reg_step; rw [hts.pc]; rfl)
      (by simp only [MachineState.operand]; reg_step; rw [hts.r41])
      (by simp only [MachineState.operand]; reg_step; rw [h2val, hshl]))
    have hrun4 : R (tailStep + 4) = runFrom P tid1 profile p O (R tailStep) 4 :=
      run_add_eq_runFrom P tid1 profile p O tailStep 4
    have h4' : runFrom P tid1 profile p O (R tailStep) 4 = _ := h4
    have hst4 : (R (tailStep + 4)).status = .running := by rw [hrun4, h4']; reg_step; exact hts.status
    have hpc4 : (R (tailStep + 4)).pc = 50 := by rw [hrun4, h4']; reg_step; rw [hts.pc]
    have hq4 : (R (tailStep + 4)).query = s + p.kTiles := by rw [hrun4, h4']; reg_step; exact hq'
    have hr52 : (R (tailStep + 4)).registers 52 = some (.bits 32 (BitVec.ofNat 32 (4 * (p.kTiles - 1)))) := by
      rw [hrun4, h4']; reg_step; simp
    have hlt4 := MachineState.running_index_before_exit P geometry (coord tid1) profile (memory p) O
      steps (tailStep + 4) hexit hst4
    have hnfL := tick_load_running_of_exit P p profile tid1 O steps (tailStep + 4)
      ⟨.unsigned .w32, .sharedCTA, weakAttrs, 53, ⟨.register 52, 0⟩⟩
      hexit hlt4 hst4 (by rw [hpc4]; rfl)
    obtain ⟨wL, hOL, _⟩ := step_shared_load_reg_backward P p profile tid1 O (R (tailStep + 4))
      weakAttrs (Or.inl rfl) 53 52 (4 * (p.kTiles - 1)) (by omega) (by omega) hst4 (by rw [hpc4]; rfl) hr52 hnfL
    rw [hq4] at hOL
    exact ⟨wL, hOL⟩
  -- Build the oracle function `w : Nat → Word32` for all j < p.kTiles
  have hwAll : ∃ w : Nat → Word32, ∀ j < p.kTiles, O (s + 1 + j) = .scalar (.bits 32 (w j)) := by
    by_cases hk1 : p.kTiles = 1
    · refine ⟨fun _ => w0, fun j hj => ?_⟩
      have hj0 : j = 0 := by omega
      subst hj0; simpa using hOw0
    · by_cases hk2 : p.kTiles = 2
      · have hlt3 : p.kTiles < 3 := by omega
        simp only [hlt3, ↓reduceIte] at hpc5
        have hts : ConsumerTailState p s w0 (R (19 + 3 * s)) := by
          rw [h19eq]; dsimp only [P]
          exact ⟨hpc5, by simp [hlt3, hinst5], by simp [hk1, hk2, hq5], hst5, hr64_5, hr41_5,
            by simp [hk1, hk2, hr59_5], by simp [hk1, hk2, hr55_5], hr58_5⟩
        obtain ⟨w1, hOw1⟩ := extract_tail (19 + 3 * s) w0 hts (by omega)
        refine ⟨fun j => if j = 0 then w0 else w1, fun j hj => ?_⟩
        have hcases : j = 0 ∨ j = 1 := by omega
        rcases hcases with rfl | rfl
        · simpa using hOw0
        · simpa [hk2] using hOw1
      · have hk3 : 3 ≤ p.kTiles := by omega
        have hlt3 : ¬ (p.kTiles < 3) := by omega
        simp only [hlt3, ↓reduceIte] at hpc5
        have h37 := step_mov_imm32 P p profile tid1 O (R (19 + 3 * s)) 59 1#32
          (by rw [h19eq]; exact hst5) (by rw [h19eq, hpc5]; rfl)
        have h20eq : R (20 + 3 * s) = MachineState.tick P geometry (coord tid1) profile (memory p) O (R (19 + 3 * s)) := by
          dsimp only [R]; rw [show 20 + 3 * s = (19 + 3 * s) + 1 by omega]; rfl
        have hs_m1 : ConsumerMainLoopState p s 1 w0 (R (20 + 3 * s)) := by
          rw [h20eq, h37, h19eq]
          exact ⟨by reg_step; rw [hpc5], by reg_step; rw [hinst5]; omega, by reg_step; exact hq5,
            by reg_step; exact hst5, by reg_step; exact hr64_5, by reg_step; exact hr41_5,
            by reg_step, by reg_step; exact hr55_5, by reg_step; exact hr58_5⟩
        -- Induct over main loop iterations m = 0 .. K - 2 to extract O (s + 1 + 1), ..., O (s + 1 + (K - 2))
        have hmain : ∀ m ≤ p.kTiles - 2,
            (∀ j, 1 ≤ j → j ≤ m → ∃ v : Word32, O (s + 1 + j) = .scalar (.bits 32 v)) ∧
            ∃ acc : Word32,
              if m < p.kTiles - 2 then
                ConsumerMainLoopState p s (1 + m) acc (R (20 + 3 * s + 8 * m))
              else
                ConsumerTailState p s acc (R (20 + 3 * s + 8 * m)) := by
          intro m
          induction m with
          | zero =>
            intro _
            refine ⟨fun j h1 h0 => by omega, w0, ?_⟩
            have hlt : 0 < p.kTiles - 2 := by omega
            simp only [hlt, ↓reduceIte]; simpa using hs_m1
          | succ m ihm =>
            intro hm
            obtain ⟨hprev, acc, hstPrev⟩ := ihm (by omega)
            have hltm : m < p.kTiles - 2 := by omega
            simp only [hltm, ↓reduceIte] at hstPrev
            let idx := 1 + m
            have h2val : (2#32 : Word32).toNat = 2 := rfl
            have hshl := ofNat32_shl2 idx (by omega)
            have h0 : runFrom P tid1 profile p O (R (20 + 3 * s + 8 * m)) 0 = R (20 + 3 * s + 8 * m) := rfl
            have h1 := (congrArg T h0).trans (step_shl_w32_imm P p profile tid1 O _ 46 59
              (BitVec.ofNat 32 idx) 2#32 (by decide) hstPrev.status (by rw [hstPrev.pc]; rfl) hstPrev.r59)
            have h2 := (congrArg T h1).trans (step_add_w32 P p profile tid1 O _ 48 (.register 41) (.register 46)
              0#32 (BitVec.ofNat 32 (4 * idx))
              (by reg_step; exact hstPrev.status) (by reg_step; rw [hstPrev.pc]; rfl)
              (by simp only [MachineState.operand]; reg_step; rw [hstPrev.r41])
              (by simp only [MachineState.operand]; reg_step; rw [h2val, hshl]))
            have hrun2 : R (20 + 3 * s + 8 * m + 2) = runFrom P tid1 profile p O (R (20 + 3 * s + 8 * m)) 2 :=
              run_add_eq_runFrom P tid1 profile p O (20 + 3 * s + 8 * m) 2
            have h2' : runFrom P tid1 profile p O (R (20 + 3 * s + 8 * m)) 2 = _ := h2
            have hst2 : (R (20 + 3 * s + 8 * m + 2)).status = .running := by rw [hrun2, h2']; reg_step; exact hstPrev.status
            have hpc2 : (R (20 + 3 * s + 8 * m + 2)).pc = 40 := by rw [hrun2, h2']; reg_step; rw [hstPrev.pc]
            have hq2 : (R (20 + 3 * s + 8 * m + 2)).query = s + 1 + idx := by rw [hrun2, h2']; reg_step; exact hstPrev.query
            have hr48 : (R (20 + 3 * s + 8 * m + 2)).registers 48 = some (.bits 32 (BitVec.ofNat 32 (4 * idx))) := by
              rw [hrun2, h2']; reg_step; simp
            have hlt2 := MachineState.running_index_before_exit P geometry (coord tid1) profile (memory p) O
              steps (20 + 3 * s + 8 * m + 2) hexit hst2
            have hnfM := tick_load_running_of_exit P p profile tid1 O steps (20 + 3 * s + 8 * m + 2)
              ⟨.unsigned .w32, .sharedCTA, weakAttrs, 49, ⟨.register 48, 0⟩⟩
              hexit hlt2 hst2 (by rw [hpc2]; rfl)
            obtain ⟨vm, hOm, _⟩ := step_shared_load_reg_backward P p profile tid1 O (R (20 + 3 * s + 8 * m + 2))
              weakAttrs (Or.inl rfl) 49 48 (4 * idx) (by omega) (by omega) hst2 (by rw [hpc2]; rfl) hr48 hnfM
            rw [hq2] at hOm
            have hstepM := fixed_consumer_main_iter p profile O hkBound s idx (by omega) (by omega)
              acc vm _ hstPrev hOm
            have hrun8 : R (20 + 3 * s + 8 * (m + 1)) = runFrom P tid1 profile p O (R (20 + 3 * s + 8 * m)) 8 := by
              have : 20 + 3 * s + 8 * (m + 1) = (20 + 3 * s + 8 * m) + 8 := by omega
              rw [this]; exact run_add_eq_runFrom P tid1 profile p O (20 + 3 * s + 8 * m) 8
            rcases hstepM with ⟨hpcN, hinstN, hqN, hstN, hr64N, hr41N, hr59N, hr55N, hr58N, _⟩
            refine ⟨fun j hj1 hjm => if h : j ≤ m then hprev j hj1 h else
                ⟨vm, by rw [show j = idx by omega]; exact hOm⟩, acc + vm, ?_⟩
            rw [hrun8]
            by_cases hmNext : m + 1 < p.kTiles - 2
            · have hlt2' : idx + 2 < p.kTiles := by omega
              simp only [hmNext, hlt2', ↓reduceIte] at hpcN ⊢
              exact ⟨hpcN, by rw [hinstN]; omega, by rw [hqN]; omega, hstN, hr64N, hr41N,
                hr59N, hr55N, hr58N⟩
            · have hge2' : ¬ (idx + 2 < p.kTiles) := by omega
              simp only [hmNext, hge2', ↓reduceIte] at hpcN ⊢
              refine ⟨hpcN, ?_, ?_, hstN, hr64N, hr41N, ?_, ?_, hr58N⟩
              · simp only [hlt3, ↓reduceIte]; rw [hinstN]; omega
              · simp only [hk1, ↓reduceIte]; rw [hqN]; omega
              · simp only [hk1, ↓reduceIte]; rw [hr59N]; congr 3; omega
              · simp only [hk1, ↓reduceIte]; rw [hr55N]; congr 3; omega
        obtain ⟨hMid, accTail, hTail⟩ := hmain (p.kTiles - 2) le_rfl
        have hnotlt : ¬ (p.kTiles - 2 < p.kTiles - 2) := by omega
        simp only [hnotlt, ↓reduceIte] at hTail
        obtain ⟨wLast, hOLast⟩ := extract_tail (20 + 3 * s + 8 * (p.kTiles - 2)) accTail hTail (by omega)
        choose f hf using hMid
        refine ⟨fun j => if h0 : j = 0 then w0 else if h : j ≤ p.kTiles - 2 then f j (by omega) h else wLast,
          fun j hj => ?_⟩
        by_cases hj0 : j = 0
        · subst hj0; simpa using hOw0
        · by_cases hjm : j ≤ p.kTiles - 2
          · simp only [hj0, hjm, ↓reduceIte, ↓reduceDIte]; exact hf j (by omega) hjm
          · have hjL : j = p.kTiles - 1 := by omega
            simp only [hj0, hjm, ↓reduceIte, ↓reduceDIte]
            rw [show s + 1 + j = s + p.kTiles by omega]; exact hOLast
  obtain ⟨w, hOw⟩ := hwAll
  have hafter := fixed_consumer_after_spin_forward p profile O outNoWrap outAligned disjoint
    hkPos hkBound s ready w hOw (R (14 + 3 * s)) hpc32 hinst32 hq32 hst32 hr26_32 hr64_32 hr41_32 hev32
  have htotEq : R (consumerTotalSteps s p.kTiles) =
      runFrom P tid1 profile p O (R (14 + 3 * s)) (consumerTotalSteps s p.kTiles - (14 + 3 * s)) := by
    have hsum : consumerTotalSteps s p.kTiles = (14 + 3 * s) + (consumerTotalSteps s p.kTiles - (14 + 3 * s)) := by
      unfold consumerTotalSteps consumerStoreStep; split_ifs <;> omega
    change MachineState.run P geometry (coord tid1) profile (memory p) O (consumerTotalSteps s p.kTiles) = _
    conv_lhs => rw [hsum]
    exact run_add_eq_runFrom P tid1 profile p O (14 + 3 * s) _
  have hprevEq : R (consumerTotalSteps s p.kTiles - 1) =
      runFrom P tid1 profile p O (R (14 + 3 * s)) (consumerTotalSteps s p.kTiles - (14 + 3 * s) - 1) := by
    have hsum : consumerTotalSteps s p.kTiles - 1 = (14 + 3 * s) + (consumerTotalSteps s p.kTiles - (14 + 3 * s) - 1) := by
      unfold consumerTotalSteps consumerStoreStep; split_ifs <;> omega
    change MachineState.run P geometry (coord tid1) profile (memory p) O (consumerTotalSteps s p.kTiles - 1) = _
    conv_lhs => rw [hsum]
    exact run_add_eq_runFrom P tid1 profile p O (14 + 3 * s) _
  have hrunPrev : (R (consumerTotalSteps s p.kTiles - 1)).status = .running := by
    rw [hprevEq]; exact hafter.2.1
  have hltSteps := MachineState.running_index_before_exit P geometry (coord tid1) profile (memory p) O
    steps (consumerTotalSteps s p.kTiles - 1) hexit hrunPrev
  have hgeSteps : consumerTotalSteps s p.kTiles ≤ steps := by
    unfold consumerTotalSteps consumerStoreStep at hltSteps ⊢; split_ifs at hltSteps ⊢ <;> omega
  have hEx : (R (consumerTotalSteps s p.kTiles)).status = .exited := by
    rw [htotEq]; exact hafter.1
  have hfreeze := MachineState.run_after_exit P geometry (coord tid1) profile (memory p) O
    (consumerTotalSteps s p.kTiles) (steps - consumerTotalSteps s p.kTiles) hEx
  have hsumS : consumerTotalSteps s p.kTiles + (steps - consumerTotalSteps s p.kTiles) = steps := by omega
  rw [hsumS] at hfreeze
  refine ⟨s, ready, w, hready, ?_⟩
  change (MachineState.run P geometry (coord tid1) profile (memory p) O steps).events = _
  rw [hfreeze]
  change (R (consumerTotalSteps s p.kTiles)).events = _
  rw [htotEq]
  exact hafter.2.2

end Cutlass.Bug0018PipelineTail
