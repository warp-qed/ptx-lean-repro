import cutlass.Bug0007CtaReduce.FixedShuffleProof

namespace Cutlass.Bug0007CtaReduce
open PTX.Model
open scoped BigOperators
set_option maxHeartbeats 8000000
set_option maxRecDepth 32768

-- ============================================================================
-- 1. Forward Execution Witness Construction (for any Pre p initial a0 a1)
-- ============================================================================

def fXorLane (l : Fin 32) (mask : Nat) (hm : mask < 32) : Fin 32 :=
  ⟨l.val ^^^ mask, Nat.xor_lt_two_pow (n := 5) l.isLt hm⟩

def fStage0 (a : Tid → ℝ) (w : Fin 2) (l : Fin 32) : ℝ := a (warpTid w l)
def fBfly0 (a : Tid → ℝ) (w : Fin 2) (l : Fin 32) : ℝ := fStage0 a w (fXorLane l 16 (by decide))
def fStage1 (a : Tid → ℝ) (w : Fin 2) (l : Fin 32) : ℝ := fStage0 a w l + fBfly0 a w l
def fBfly1 (a : Tid → ℝ) (w : Fin 2) (l : Fin 32) : ℝ := fStage1 a w (fXorLane l 8 (by decide))
def fStage2 (a : Tid → ℝ) (w : Fin 2) (l : Fin 32) : ℝ := fStage1 a w l + fBfly1 a w l
def fBfly2 (a : Tid → ℝ) (w : Fin 2) (l : Fin 32) : ℝ := fStage2 a w (fXorLane l 4 (by decide))
def fStage3 (a : Tid → ℝ) (w : Fin 2) (l : Fin 32) : ℝ := fStage2 a w l + fBfly2 a w l
def fBfly3 (a : Tid → ℝ) (w : Fin 2) (l : Fin 32) : ℝ := fStage3 a w (fXorLane l 2 (by decide))
def fStage4 (a : Tid → ℝ) (w : Fin 2) (l : Fin 32) : ℝ := fStage3 a w l + fBfly3 a w l
def fBfly4 (a : Tid → ℝ) (w : Fin 2) (l : Fin 32) : ℝ := fStage4 a w (fXorLane l 1 (by decide))
def fStage5 (a : Tid → ℝ) (w : Fin 2) (l : Fin 32) : ℝ := fStage4 a w l + fBfly4 a w l

theorem fStage5_eq_warpSum (a : Tid → ℝ) (w : Fin 2) :
    fStage5 a w ⟨0, by decide⟩ = ∑ l : Fin 32, a (warpTid w l) := by
  have h16 : (∑ l : Fin 32, fStage0 a w l) = ∑ j : Fin 16, fStage1 a w ⟨j.val, by omega⟩ := by
    change ∑ l : Fin (16 + 16), fStage0 a w l = _
    rw [Fin.sum_univ_add, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [fStage1, fBfly0, fXorLane]
    congr 2; apply Fin.ext; fin_cases j <;> decide
  have h8 : (∑ j : Fin 16, fStage1 a w ⟨j.val, by omega⟩) = ∑ j : Fin 8, fStage2 a w ⟨j.val, by omega⟩ := by
    change ∑ j : Fin (8 + 8), fStage1 a w ⟨j.val, by omega⟩ = _
    rw [Fin.sum_univ_add, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    dsimp only [fStage2, fBfly1, fXorLane]; congr 1
    exact congrArg (fun u => fStage1 a w u) (Fin.ext (by fin_cases j <;> decide))
  have h4 : (∑ j : Fin 8, fStage2 a w ⟨j.val, by omega⟩) = ∑ j : Fin 4, fStage3 a w ⟨j.val, by omega⟩ := by
    change ∑ j : Fin (4 + 4), fStage2 a w ⟨j.val, by omega⟩ = _
    rw [Fin.sum_univ_add, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    dsimp only [fStage3, fBfly2, fXorLane]; congr 1
    exact congrArg (fun u => fStage2 a w u) (Fin.ext (by fin_cases j <;> decide))
  have h2 : (∑ j : Fin 4, fStage3 a w ⟨j.val, by omega⟩) = ∑ j : Fin 2, fStage4 a w ⟨j.val, by omega⟩ := by
    change ∑ j : Fin (2 + 2), fStage3 a w ⟨j.val, by omega⟩ = _
    rw [Fin.sum_univ_add, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    dsimp only [fStage4, fBfly3, fXorLane]; congr 1
    exact congrArg (fun u => fStage3 a w u) (Fin.ext (by fin_cases j <;> decide))
  have h1 : (∑ j : Fin 2, fStage4 a w ⟨j.val, by omega⟩) = fStage5 a w ⟨0, by decide⟩ := by
    rw [Fin.sum_univ_two]
    simp [fStage5, fBfly4, fXorLane]
  exact (h16.trans h8 |>.trans h4 |>.trans h2 |>.trans h1).symm

theorem fStage5_warps_sum (a : Tid → ℝ) :
    fStage5 a ⟨0, by decide⟩ ⟨0, by decide⟩ + fStage5 a ⟨1, by decide⟩ ⟨0, by decide⟩ = ctaSum a := by
  rw [fStage5_eq_warpSum, fStage5_eq_warpSum]
  change (∑ l : Fin 32, a (warpTid ⟨0, by decide⟩ l)) + (∑ l : Fin 32, a (warpTid ⟨1, by decide⟩ l)) = ∑ t : Fin (32 + 32), a t
  rw [Fin.sum_univ_add]
  exact congrArg₂ (· + ·)
    (Finset.sum_congr rfl fun l _ => congrArg a (Fin.ext (by simp [warpTid])))
    (Finset.sum_congr rfl fun l _ => congrArg a (Fin.ext (by simp [warpTid]; omega)))

def tidWarp (t : Tid) : Fin 2 := ⟨t.val / 32, by have := t.isLt; omega⟩
def tidLane (t : Tid) : Fin 32 := ⟨t.val % 32, Nat.mod_lt _ (by decide)⟩

theorem warpTid_tid (t : Tid) : warpTid (tidWarp t) (tidLane t) = t :=
  Fin.ext (by simp [warpTid, tidWarp, tidLane]; omega)

theorem tidWarp_warpTid (w : Fin 2) (l : Fin 32) : tidWarp (warpTid w l) = w :=
  Fin.ext (by have := l.isLt; simp [tidWarp, warpTid]; omega)

theorem tidLane_warpTid (w : Fin 2) (l : Fin 32) : tidLane (warpTid w l) = l :=
  Fin.ext (by have := l.isLt; simp [tidLane, warpTid])

def fixedOracle (a0 a1 : Tid → ℝ) (t : Tid) : Oracle := fun q =>
  let w := tidWarp t
  let l := tidLane t
  match q with
  | 0  => .scalar (.real .f32 (a0 t))
  | 1  => .scalar (.real .f32 (fBfly0 a0 w l))
  | 2  => .scalar (.real .f32 (fBfly1 a0 w l))
  | 3  => .scalar (.real .f32 (fBfly2 a0 w l))
  | 4  => .scalar (.real .f32 (fBfly3 a0 w l))
  | 5  => .scalar (.real .f32 (fBfly4 a0 w l))
  | 6  => .scalar (.real .f32 (fStage5 a0 ⟨1, by decide⟩ ⟨0, by decide⟩))
  | 7  => .scalar (.real .f32 (fStage5 a0 ⟨0, by decide⟩ ⟨0, by decide⟩))
  | 8  => .scalar (.real .f32 (ctaSum a0))
  | 9  => .scalar (.real .f32 (a1 t))
  | 10 => .scalar (.real .f32 (fBfly0 a1 w l))
  | 11 => .scalar (.real .f32 (fBfly1 a1 w l))
  | 12 => .scalar (.real .f32 (fBfly2 a1 w l))
  | 13 => .scalar (.real .f32 (fBfly3 a1 w l))
  | 14 => .scalar (.real .f32 (fBfly4 a1 w l))
  | 15 => .scalar (.real .f32 (fStage5 a1 ⟨1, by decide⟩ ⟨0, by decide⟩))
  | 16 => .scalar (.real .f32 (fStage5 a1 ⟨0, by decide⟩ ⟨0, by decide⟩))
  | _  => .scalar (.real .f32 (ctaSum a1))

def fixedSteps (t : Tid) : Nat :=
  if isWarpLeaderF t then 108 else 98

noncomputable def fixedForwardData (p : Params) (noWrap : ∀ b, p.base b + 256 ≤ 2^64)
    (a0 a1 : Tid → ℝ) (t : Tid) : FixedThreadData p noWrap t where
  in0Val := a0 t
  in1Val := a1 t
  b0s := .real .f32 (fBfly0 a0 (tidWarp t) (tidLane t))
  b1s := .real .f32 (fBfly1 a0 (tidWarp t) (tidLane t))
  b2s := .real .f32 (fBfly2 a0 (tidWarp t) (tidLane t))
  b3s := .real .f32 (fBfly3 a0 (tidWarp t) (tidLane t))
  b4s := .real .f32 (fBfly4 a0 (tidWarp t) (tidLane t))
  b0 := fBfly0 a0 (tidWarp t) (tidLane t)
  b1 := fBfly1 a0 (tidWarp t) (tidLane t)
  b2 := fBfly2 a0 (tidWarp t) (tidLane t)
  b3 := fBfly3 a0 (tidWarp t) (tidLane t)
  b4 := fBfly4 a0 (tidWarp t) (tidLane t)
  hb0 := rfl
  hb1 := rfl
  hb2 := rfl
  hb3 := rfl
  hb4 := rfl
  s0_1 := fStage5 a0 ⟨1, by decide⟩ ⟨0, by decide⟩
  s0_0 := fStage5 a0 ⟨0, by decide⟩ ⟨0, by decide⟩
  sh0_out := ctaSum a0
  sh0_outS := .real .f32 (ctaSum a0)
  hsh0 := rfl
  c0s := .real .f32 (fBfly0 a1 (tidWarp t) (tidLane t))
  c1s := .real .f32 (fBfly1 a1 (tidWarp t) (tidLane t))
  c2s := .real .f32 (fBfly2 a1 (tidWarp t) (tidLane t))
  c3s := .real .f32 (fBfly3 a1 (tidWarp t) (tidLane t))
  c4s := .real .f32 (fBfly4 a1 (tidWarp t) (tidLane t))
  c0 := fBfly0 a1 (tidWarp t) (tidLane t)
  c1 := fBfly1 a1 (tidWarp t) (tidLane t)
  c2 := fBfly2 a1 (tidWarp t) (tidLane t)
  c3 := fBfly3 a1 (tidWarp t) (tidLane t)
  c4 := fBfly4 a1 (tidWarp t) (tidLane t)
  hc0 := rfl
  hc1 := rfl
  hc2 := rfl
  hc3 := rfl
  hc4 := rfl
  s1_1 := fStage5 a1 ⟨1, by decide⟩ ⟨0, by decide⟩
  s1_0 := fStage5 a1 ⟨0, by decide⟩ ⟨0, by decide⟩
  sh1_out := ctaSum a1
  sh1_outS := .real .f32 (ctaSum a1)
  hsh1 := rfl

private theorem fData_warpSum0 {p : Params} {noWrap : ∀ b, p.base b + 256 ≤ 2^64}
    {a0 a1 : Tid → ℝ} {t : Tid} :
    (fixedForwardData p noWrap a0 a1 t).warpSum0 =
      fStage5 a0 (tidWarp t) (tidLane t) := by
  simp [FixedThreadData.warpSum0, fixedForwardData, fStage5, fStage4, fStage3, fStage2, fStage1, fStage0, warpTid_tid]

private theorem fData_warpSum1 {p : Params} {noWrap : ∀ b, p.base b + 256 ≤ 2^64}
    {a0 a1 : Tid → ℝ} {t : Tid} :
    (fixedForwardData p noWrap a0 a1 t).warpSum1 =
      fStage5 a1 (tidWarp t) (tidLane t) := by
  simp [FixedThreadData.warpSum1, fixedForwardData, fStage5, fStage4, fStage3, fStage2, fStage1, fStage0, warpTid_tid]

private theorem fixed_fwd_phase1c (p : Params) (noWrap : ∀ b, p.base b + 256 ≤ 2^64)
    (aligned : ∀ b, p.base b % 4 = 0)
    (disjoint : ∀ a b, a ≠ b → p.base a + 256 ≤ p.base b ∨ p.base b + 256 ≤ p.base a)
    (profile : MachineProfile) (a0 a1 : Tid → ℝ) (t : Tid) (s9 : MachineState)
    (hs : s9.status = .running) (hpc : s9.pc = 9) (hi : s9.instruction = 10) (hq : s9.query = 0)
    (hr122 : s9.registers 122 = some (.bits 64 (BitVec.ofNat 64 (p.base .in0 + 4 * t.val)))) :
    ∃ s14 : MachineState,
      (MachineState.tick fixedProgram geometry (coord t) profile (memory p) (fixedOracle a0 a1 t))^[5] s9 = s14 ∧
      s14.status = .running ∧
      s14.pc = 14 ∧ s14.instruction = 15 ∧ s14.query = 1 ∧
      s14.events = s9.events ++ [fMemLoadEvent t 10 (fixedGlobalAccess p .in0 t (noWrap .in0) (a0 t))] ∧
      s14.registers 20 = some (.real .f32 (a0 t)) ∧
      s14.registers 55 = some (.real .f32 (a0 t)) ∧
      s14.registers 56 = some (.bits 32 31) ∧
      s14.registers 57 = some (.bits 32 16) ∧
      s14.registers 58 = some (.bits 32 (BitVec.ofInt 32 (-1))) ∧
      (∀ r, r ≠ 20 → r ≠ 55 → r ≠ 56 → r ≠ 57 → r ≠ 58 → s14.registers r = s9.registers r) := by
  let O := fixedOracle a0 a1 t
  let tick := MachineState.tick fixedProgram geometry (coord t) profile (memory p) O
  have hp9 := f_mp_reg64 s9 t 122 (BitVec.ofNat 64 (p.base .in0 + 4 * t.val)) hr122
  have ha9 := global_f32_access p t .in0 noWrap (aligned .in0) disjoint t (a0 t)
  have ht9 := step_ld_f32 fixedProgram p profile t .global (.inr rfl) (by decide) O s9 20 ⟨.register 122, 0⟩
    _ (a0 t) (fixedGlobalAccess p .in0 t (noWrap .in0) (a0 t)) hs (by rw [hpc]; rfl) hp9 (by simp [O, hq, fixedOracle]) ha9
  let s10 := ({(s9.emitMemory geometry (coord t)
      ⟨.gpuThread (thread t), .load, ⟨.weak, none, .generic⟩, some (fixedGlobalAccess p .in0 t (noWrap .in0) (a0 t)), none⟩).advance
      with query := s9.query + 1}).write 20 (.real .f32 (a0 t))
  have ht10 := step_mov_b32_real fixedProgram p profile t O s10 55 20 (a0 t)
    (by simp [s10, MachineState.write, MachineState.advance, MachineState.emitMemory, hs])
    (by simp [s10, MachineState.write, MachineState.advance, MachineState.emitMemory, hpc]; rfl)
    (by simp [s10, MachineState.write, PTX.put])
  let s11 := s10.advance.write 55 (.real .f32 (a0 t))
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
  refine ⟨s14, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change tick (tick (tick (tick (tick s9)))) = s14; dsimp only [tick]; rw [ht9, ht10, ht11, ht12, ht13]
  · simp [s14, s13, s12, s11, s10, MachineState.write, MachineState.advance, MachineState.emitMemory, hs]
  · simp [s14, s13, s12, s11, s10, MachineState.write, MachineState.advance, MachineState.emitMemory, hpc]
  · simp [s14, s13, s12, s11, s10, MachineState.write, MachineState.advance, MachineState.emitMemory, hi]
  · simp [s14, s13, s12, s11, s10, MachineState.write, MachineState.advance, MachineState.emitMemory, hq]
  · simp [s14, s13, s12, s11, s10, MachineState.write, MachineState.advance, MachineState.emitMemory, hi, fMemLoadEvent, thread]
  · simp [s14, s13, s12, s11, s10, MachineState.write, MachineState.advance, PTX.put]
  · simp [s14, s13, s12, s11, MachineState.write, MachineState.advance, PTX.put]
  · simp [s14, s13, s12, MachineState.write, MachineState.advance, PTX.put]
  · simp [s14, s13, MachineState.write, MachineState.advance, PTX.put]
  · simp [s14, MachineState.write, PTX.put]
  · intro r h20 h55 h56 h57 h58
    simp [s14, s13, s12, s11, s10, MachineState.write, MachineState.advance, MachineState.emitMemory, PTX.put, h20, h55, h56, h57, h58]

private theorem fixed_fwd_phase1a (p : Params) (profile : MachineProfile) (t : Tid) (O : Oracle) :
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
  have ht0 := step_ld_param fixedProgram p profile t O s0 0 119 rfl rfl
  let s1 := parameterResult s0 t 0 119 (parameterPointer p 0)
  have ht1 := step_ld_param fixedProgram p profile t O s1 1 116 rfl rfl
  let s2 := parameterResult s1 t 1 116 (parameterPointer p 1)
  have ht2 := step_ld_param fixedProgram p profile t O s2 2 117 rfl rfl
  let s3 := parameterResult s2 t 2 117 (parameterPointer p 2)
  have ht3 := step_ld_param fixedProgram p profile t O s3 3 118 rfl rfl
  let s4 := parameterResult s3 t 3 118 (parameterPointer p 3)
  have hrun : runF p profile t O 4 = s4 := by
    change tick (tick (tick (tick s0))) = s4
    dsimp only [tick]
    erw [ht0, ht1, ht2, ht3]
    rfl
  refine ⟨s4, hrun, rfl, rfl, ?_, rfl, ?_, ?_, ?_, ?_, ?_⟩
  · simp [s4, s3, s2, s1, s0, parameterResult, MachineState.write, MachineState.advance,
      MachineState.emitMemory, MachineState.initial]
  · simp [s4, s3, s2, s1, s0, parameterResult, MachineState.write, MachineState.advance, MachineState.emitMemory,
      MachineState.initial, fStartEvent, fMemLoadEvent, fixedParamAccess, thread]
  all_goals simp [s4, s3, s2, s1, parameterResult, MachineState.write, MachineState.advance,
    MachineState.emitMemory, MachineState.initial, PTX.put]

private theorem fixed_fwd_phase1b (p : Params) (noWrap : p.base .in0 + 256 ≤ 2^64)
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

private theorem fixed_fwd_bfly_stage_prep (p : Params) (profile : MachineProfile) (t : Tid)
    (O : Oracle) (s : MachineState)
    (rShfl pDst rIn rOff rClamp rMask rOther rAcc rCur rNextRaw rNextOff : Register)
    (x y : ℝ) (offVal nextOffVal : BitVec 32)
    (hne_cur : rCur ≠ rShfl) (hne_cur_p : rCur ≠ pDst) (hne_cur_o : rCur ≠ rOther)
    (hne_shfl_p : rShfl ≠ pDst)
    (hne_next : rNextRaw ≠ rNextOff) (hne_acc : rAcc ≠ rNextRaw) (hne_acc2 : rAcc ≠ rNextOff)
    (hs : s.status = .running)
    (hf0 : fixedProgram[s.pc]? = some ⟨none, .shuffle ⟨.butterfly, rShfl, some pDst, .register rIn, .register rOff, .register rClamp, .register rMask⟩⟩)
    (hf1 : fixedProgram[s.pc + 1]? = some ⟨none, .scalar (.move (.raw .w32) rOther (.register rShfl))⟩)
    (hf2 : fixedProgram[s.pc + 2]? = some ⟨none, .scalar (.realBinary .add .f32 ⟨none, .precise, false, false⟩ rAcc (.register rCur) (.register rOther))⟩)
    (hf3 : fixedProgram[s.pc + 3]? = some ⟨none, .scalar (.move (.raw .w32) rNextRaw (.register rAcc))⟩)
    (hf4 : fixedProgram[s.pc + 4]? = some ⟨none, .scalar (.move (.unsigned .w32) rNextOff (.immediate (.bits 32 nextOffVal)))⟩)
    (hin : s.registers rIn = some (.real .f32 x))
    (hcur : s.registers rCur = some (.real .f32 x))
    (hoff : s.registers rOff = some (.bits 32 offVal))
    (hcl : s.registers rClamp = some (.bits 32 31))
    (hmem : s.registers rMask = some (.bits 32 (BitVec.ofInt 32 (-1))))
    (ho : O s.query = .scalar (.real .f32 y)) :
    ∃ s' : MachineState,
      (MachineState.tick fixedProgram geometry (coord t) profile (memory p) O)^[5] s = s' ∧
      s'.status = .running ∧
      s'.pc = s.pc + 5 ∧ s'.instruction = s.instruction + 5 ∧ s'.query = s.query + 1 ∧
      s'.events = s.events ++ [fShflBflyEvent t s.instruction offVal x (.real .f32 y)] ∧
      s'.registers rAcc = some (.real .f32 (x + y)) ∧
      s'.registers rNextRaw = some (.real .f32 (x + y)) ∧
      s'.registers rNextOff = some (.bits 32 nextOffVal) ∧
      (∀ r, r ≠ rShfl → r ≠ pDst → r ≠ rOther → r ≠ rAcc → r ≠ rNextRaw → r ≠ rNextOff → s'.registers r = s.registers r) := by
  let tick := MachineState.tick fixedProgram geometry (coord t) profile (memory p) O
  have ht3 := step_bfly_triple fixedProgram p profile t O s rShfl pDst rIn rOff rClamp rMask rOther rAcc rCur
    x y offVal 31 (BitVec.ofInt 32 (-1)) hne_cur hne_cur_p hne_cur_o hne_shfl_p hs hf0 hf1 hf2 hin hcur hoff hcl hmem ho
  dsimp only at ht3
  let ev := fShflBflyEvent t s.instruction offVal x (.real .f32 y)
  let s1 := (({ s.advance with query := s.query + 1, events := s.events ++ [ev] }.write
    rShfl (.real .f32 y)).write pDst (.predicate (shufflePartner .butterfly (thread t).lane ⟨offVal, 31, BitVec.ofInt 32 (-1)⟩).2))
  let s2 := s1.advance.write rOther (.real .f32 y)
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
  refine ⟨s5, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change tick (tick (tick (tick (tick s)))) = s5
    have h3' : tick (tick (tick s)) = s3 := ht3
    dsimp only [tick] at h3' ⊢
    rw [h3', ht4, ht5]
  · simp [s5, s4, s3, s2, s1, MachineState.write, MachineState.advance, hs]
  · simp [s5, s4, s3, s2, s1, MachineState.write, MachineState.advance]
  · simp [s5, s4, s3, s2, s1, MachineState.write, MachineState.advance]
  · simp [s5, s4, s3, s2, s1, MachineState.write, MachineState.advance]
  · simp [s5, s4, s3, s2, s1, MachineState.write, MachineState.advance, ev, fShflBflyEvent]
  · simp [s5, s4, s3, MachineState.write, MachineState.advance, PTX.put, hne_acc, hne_acc2]
  · simp [s5, s4, MachineState.write, MachineState.advance, PTX.put, hne_next]
  · simp [s5, MachineState.write, PTX.put]
  · intro r h1 h2 h3 h4 h5 h6
    simp [s5, s4, s3, s2, s1, MachineState.write, MachineState.advance, PTX.put, h1, h2, h3, h4, h5, h6]

private theorem fixed_fwd_phase2 (p : Params) (noWrap : ∀ b, p.base b + 256 ≤ 2^64)
    (profile : MachineProfile) (a0 a1 : Tid → ℝ) (t : Tid) (s14 : MachineState)
    (hs : s14.status = .running) (hpc : s14.pc = 14) (hi : s14.instruction = 15) (hq : s14.query = 1)
    (h20 : s14.registers 20 = some (.real .f32 (a0 t)))
    (h55 : s14.registers 55 = some (.real .f32 (a0 t)))
    (h56 : s14.registers 56 = some (.bits 32 31))
    (h57 : s14.registers 57 = some (.bits 32 16))
    (h58 : s14.registers 58 = some (.bits 32 (BitVec.ofInt 32 (-1)))) :
    let w := tidWarp t; let l := tidLane t
    let d := fixedForwardData p noWrap a0 a1 t
    ∃ s37 : MachineState,
      (MachineState.tick fixedProgram geometry (coord t) profile (memory p) (fixedOracle a0 a1 t))^[23] s14 = s37 ∧
      s37.status = .running ∧
      s37.pc = 37 ∧ s37.instruction = 38 ∧ s37.query = 6 ∧
      s37.events = s14.events ++
        [ fShflBflyEvent t 15 16 d.in0Val d.b0s
        , fShflBflyEvent t 20 8 (d.in0Val + d.b0) d.b1s
        , fShflBflyEvent t 25 4 ((d.in0Val + d.b0) + d.b1) d.b2s
        , fShflBflyEvent t 30 2 (((d.in0Val + d.b0) + d.b1) + d.b2) d.b3s
        , fShflBflyEvent t 35 1 ((((d.in0Val + d.b0) + d.b1) + d.b2) + d.b3) d.b4s ] ∧
      s37.registers 18 = some (.real .f32 (fStage5 a0 w l)) ∧
      s37.registers 56 = some (.bits 32 31) ∧
      s37.registers 57 = some (.bits 32 16) ∧
      s37.registers 58 = some (.bits 32 (BitVec.ofInt 32 (-1))) ∧
      s37.registers 61 = some (.bits 32 8) ∧
      s37.registers 64 = some (.bits 32 4) ∧
      s37.registers 67 = some (.bits 32 2) ∧
      s37.registers 70 = some (.bits 32 1) ∧
      (∀ r, r ∈ [116, 117, 118, 115, 54] → s37.registers r = s14.registers r) := by
  let O := fixedOracle a0 a1 t
  let tick := MachineState.tick fixedProgram geometry (coord t) profile (memory p) O
  let w := tidWarp t; let l := tidLane t
  have hst0 : fStage0 a0 w l = a0 t := by simp [w, l, fStage0, warpTid_tid]
  rw [← hst0] at h20 h55
  obtain ⟨s19, ht19, hs19, pc19, i19, q19, e19, r22, r60, r61, f19⟩ :=
    fixed_fwd_bfly_stage_prep p profile t O s14 59 1 55 57 56 58 21 22 20 60 61
      (fStage0 a0 w l) (fBfly0 a0 w l) 16 8
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      hs (by rw [hpc]; rfl) (by rw [hpc]; rfl) (by rw [hpc]; rfl) (by rw [hpc]; rfl) (by rw [hpc]; rfl)
      h55 h20 h57 h56 h58 (by simp [O, w, l, hq, fixedOracle])
  have hpc19 : s19.pc = 19 := by omega
  have hi19 : s19.instruction = 20 := by omega
  have hq19 : s19.query = 2 := by omega
  obtain ⟨s24, ht24, hs24, pc24, i24, q24, e24, r24, r63, r64, f24⟩ :=
    fixed_fwd_bfly_stage_prep p profile t O s19 62 2 60 61 56 58 23 24 22 63 64
      (fStage1 a0 w l) (fBfly1 a0 w l) 8 4
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      hs19 (by rw [hpc19]; rfl) (by rw [hpc19]; rfl) (by rw [hpc19]; rfl) (by rw [hpc19]; rfl) (by rw [hpc19]; rfl)
      r60 r22 r61 (by rw [f19 56 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h56)
      (by rw [f19 58 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h58)
      (by simp [O, w, l, hq19, fixedOracle])
  have hpc24 : s24.pc = 24 := by omega
  have hi24 : s24.instruction = 25 := by omega
  have hq24 : s24.query = 3 := by omega
  obtain ⟨s29, ht29, hs29, pc29, i29, q29, e29, r26, r66, r67, f29⟩ :=
    fixed_fwd_bfly_stage_prep p profile t O s24 65 3 63 64 56 58 25 26 24 66 67
      (fStage2 a0 w l) (fBfly2 a0 w l) 4 2
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      hs24 (by rw [hpc24]; rfl) (by rw [hpc24]; rfl) (by rw [hpc24]; rfl) (by rw [hpc24]; rfl) (by rw [hpc24]; rfl)
      r63 r24 r64 (by rw [f24 56 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        f19 56 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h56)
      (by rw [f24 58 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        f19 58 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h58)
      (by simp [O, w, l, hq24, fixedOracle])
  have hpc29 : s29.pc = 29 := by omega
  have hi29 : s29.instruction = 30 := by omega
  have hq29 : s29.query = 4 := by omega
  obtain ⟨s34, ht34, hs34, pc34, i34, q34, e34, r28, r69, r70, f34⟩ :=
    fixed_fwd_bfly_stage_prep p profile t O s29 68 4 66 67 56 58 27 28 26 69 70
      (fStage3 a0 w l) (fBfly3 a0 w l) 2 1
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      hs29 (by rw [hpc29]; rfl) (by rw [hpc29]; rfl) (by rw [hpc29]; rfl) (by rw [hpc29]; rfl) (by rw [hpc29]; rfl)
      r66 r26 r67 (by rw [f29 56 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        f24 56 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        f19 56 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h56)
      (by rw [f29 58 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        f24 58 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        f19 58 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h58)
      (by simp [O, w, l, hq29, fixedOracle])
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
  have ht37 := step_bfly_triple fixedProgram p profile t O s34 71 5 69 70 56 58 29 18 28
    (fStage4 a0 w l) (fBfly4 a0 w l) 1 31 (BitVec.ofInt 32 (-1))
    (by decide) (by decide) (by decide) (by decide) hs34
    (by rw [hpc34]; rfl) (by rw [hpc34]; rfl) (by rw [hpc34]; rfl)
    r69 r28 r70 h56_34 h58_34 (by simp [O, w, l, hq34, fixedOracle])
  dsimp only at ht37
  let ev34 := fShflBflyEvent t s34.instruction 1 (fStage4 a0 w l) (.real .f32 (fBfly4 a0 w l))
  let s35 := (({ s34.advance with query := s34.query + 1, events := s34.events ++ [ev34] }.write
    71 (.real .f32 (fBfly4 a0 w l))).write 5 (.predicate (shufflePartner .butterfly (thread t).lane ⟨1, 31, BitVec.ofInt 32 (-1)⟩).2))
  let s36 := s35.advance.write 29 (.real .f32 (fBfly4 a0 w l))
  let s37 := s36.advance.write 18 (.real .f32 (fStage5 a0 w l))
  have hrun23 : tick^[23] s14 = s37 := by
    rw [show (23 : Nat) = 3 + 20 from rfl, Function.iterate_add_apply,
        show (20 : Nat) = 5 + 15 from rfl, Function.iterate_add_apply,
        show (15 : Nat) = 5 + 10 from rfl, Function.iterate_add_apply,
        show (10 : Nat) = 5 + 5 from rfl, Function.iterate_add_apply]
    dsimp only [tick] at ht19 ht24 ht29 ht34 ht37 ⊢
    rw [ht19, ht24, ht29, ht34]
    exact ht37
  refine ⟨s37, hrun23, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [s37, s36, s35, MachineState.write, MachineState.advance, hs34]
  · simp [s37, s36, s35, MachineState.write, MachineState.advance, hpc34]
  · simp [s37, s36, s35, MachineState.write, MachineState.advance, hi34]
  · simp [s37, s36, s35, MachineState.write, MachineState.advance, hq34]
  · simp [s37, s36, s35, MachineState.write, MachineState.advance, ev34, e34, e29, e24, e19,
      hi34, hi29, hi24, hi19, hi, w, l, fixedForwardData, fShflBflyEvent, fStage0, fStage1, fStage2, fStage3, fStage4,
      warpTid_tid, List.append_assoc]
  · simp [s37, MachineState.write, PTX.put, w, l]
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
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    have hn : ∀ x ∈ ([71, 5, 29, 18, 68, 4, 27, 28, 69, 70, 65, 3, 25, 26, 66, 67,
        62, 2, 23, 24, 63, 64, 59, 1, 21, 22, 60, 61] : List Register), r ≠ x := by
      rcases hr with rfl | rfl | rfl | rfl | rfl <;> decide
    simp only [s37, s36, s35, MachineState.write, MachineState.advance, PTX.put,
      hn 18 (by decide), hn 29 (by decide), hn 5 (by decide), hn 71 (by decide), ite_false]
    rw [f34 r (hn 68 (by decide)) (hn 4 (by decide)) (hn 27 (by decide)) (hn 28 (by decide)) (hn 69 (by decide)) (hn 70 (by decide)),
        f29 r (hn 65 (by decide)) (hn 3 (by decide)) (hn 25 (by decide)) (hn 26 (by decide)) (hn 66 (by decide)) (hn 67 (by decide)),
        f24 r (hn 62 (by decide)) (hn 2 (by decide)) (hn 23 (by decide)) (hn 24 (by decide)) (hn 63 (by decide)) (hn 64 (by decide)),
        f19 r (hn 59 (by decide)) (hn 1 (by decide)) (hn 21 (by decide)) (hn 22 (by decide)) (hn 60 (by decide)) (hn 61 (by decide))]

private theorem fixed_fwd_phase3 (p : Params) (profile : MachineProfile) (t : Tid)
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
    have ht44 := step_st_f32 (O := O) fixedProgram p profile t .sharedCTA (.inl rfl) s44 (.register 18) ⟨.register 76, 0⟩ _ warpSum0 acc44
      (by simp [s44, s43, s42, s41, s40, s39, s38, MachineState.write, MachineState.advance, hs])
      (by simp [s44, s43, s42, s41, s40, s39, s38, MachineState.write, MachineState.advance, hpc]; rfl)
      hp44 (by simp [MachineState.operand, s44, s43, s42, s41, s40, s39, s38, MachineState.write, MachineState.advance, PTX.put, h18])
      ha44 (by simp [acc44, fixedSharedAccess, ordinaryStoreWritable])
      (f_check_entry_param_shared p t acc44.footprint rfl)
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
    · simp [s49, s48, s47, s46, s45, s44, s43, s42, s41, s40, s39, s38, MachineState.emitKinds, MachineState.write, MachineState.advance, MachineState.emitMemory, hs]
    · simp [s49, s48, s47, s46, s45, s44, s43, s42, s41, s40, s39, s38, MachineState.emitKinds, MachineState.write, MachineState.advance, MachineState.emitMemory, hpc]
    · simp [s49, s48, s47, s46, s45, s44, s43, s42, s41, s40, s39, s38, MachineState.emitKinds, MachineState.write, MachineState.advance, MachineState.emitMemory, hi]
    · simp [s49, s48, s47, s46, s45, s44, s43, s42, s41, s40, s39, s38, MachineState.emitKinds, MachineState.write, MachineState.advance, MachineState.emitMemory, hq]
    · simp [s49, s48, s47, s46, s45, s44, s43, s42, s41, s40, s39, s38, MachineState.emitKinds, MachineState.write, MachineState.advance, MachineState.emitMemory, hi,
        fMemStoreEvent, fBarArriveEvent, fBarReturnEvent, acc44, thread, List.append_assoc]
    · simp [s49, s48, s47, s46, s45, s44, s43, s42, s41, s40, s39, s38, MachineState.emitKinds, MachineState.write, MachineState.advance, MachineState.emitMemory, PTX.put, hl]
    · simp [s49, s48, s47, s46, s45, MachineState.emitKinds, MachineState.write, MachineState.advance, MachineState.emitMemory, PTX.put]
    · simp [s49, s48, s47, MachineState.emitKinds, MachineState.write, MachineState.advance, MachineState.emitMemory, PTX.put]
    · simp [s49, s48, MachineState.emitKinds, MachineState.write, MachineState.advance, MachineState.emitMemory, PTX.put]
    · intro r hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      have hn : ∀ x ∈ ([80, 81, 8, 76, 75, 74, 73, 6, 53] : List Register), r ≠ x := by
        rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      simp [s49, s48, s47, s46, s45, s44, s43, s42, s41, s40, s39, s38, MachineState.emitKinds,
        MachineState.write, MachineState.advance, MachineState.emitMemory, PTX.put,
        hn 80 (by decide), hn 81 (by decide), hn 8 (by decide), hn 76 (by decide), hn 75 (by decide),
        hn 74 (by decide), hn 73 (by decide), hn 6 (by decide), hn 53 (by decide)]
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
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      have hn : ∀ x ∈ ([80, 81, 8, 6, 53] : List Register), r ≠ x := by
        rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      simp [s49, s48, s47, s46, s45, s39, s38, MachineState.emitKinds,
        MachineState.write, MachineState.advance, PTX.put,
        hn 80 (by decide), hn 81 (by decide), hn 8 (by decide), hn 6 (by decide), hn 53 (by decide)]

private theorem fixed_fwd_shfl_idx_bar_add (p : Params) (profile : MachineProfile) (t : Tid)
    (O : Oracle) (s : MachineState)
    (rShfl pDst rIn rIdx rClamp rMask rOther rAcc rBar rCap : Register)
    (x y : ℝ)
    (hne_shfl_p : rShfl ≠ pDst)
    (hne_bar_s : rBar ≠ rShfl) (hne_bar_p : rBar ≠ pDst) (hne_bar_o : rBar ≠ rOther)
    (hne_cap_s : rCap ≠ rShfl) (hne_cap_p : rCap ≠ pDst) (hne_cap_o : rCap ≠ rOther)
    (hs : s.status = .running)
    (hf0 : fixedProgram[s.pc]? = some ⟨none, .shuffle ⟨.index, rShfl, some pDst, .register rIn, .register rIdx, .register rClamp, .register rMask⟩⟩)
    (hf1 : fixedProgram[s.pc + 1]? = some ⟨none, .scalar (.move (.raw .w32) rOther (.register rShfl))⟩)
    (hf2 : fixedProgram[s.pc + 2]? = some ⟨none, .barrier ⟨.sync, .register rBar, some (.register rCap), true⟩⟩)
    (hf3 : fixedProgram[s.pc + 3]? = some ⟨none, .scalar (.realBinary .add .f32 ⟨none, .precise, false, false⟩ rAcc (.register rOther) (.immediate (.real .f32 0)))⟩)
    (hin : s.registers rIn = some (.real .f32 x))
    (hidx : s.registers rIdx = some (.bits 32 0))
    (hcl : s.registers rClamp = some (.bits 32 31))
    (hmem : s.registers rMask = some (.bits 32 (BitVec.ofInt 32 (-1))))
    (hbar : s.registers rBar = some (.bits 32 1))
    (hcap : s.registers rCap = some (.bits 32 64))
    (ho : O s.query = .scalar (.real .f32 y)) :
    let ev : Event SymbolicByte := ⟨.program ⟨thread t, s.instruction, 0, 0⟩,
      .shuffle ⟨.index, ⟨0, 31, BitVec.ofInt 32 (-1)⟩, .real .f32 x, .real .f32 y⟩⟩
    let s1 := (({ s.advance with query := s.query + 1, events := s.events ++ [ev] }.write rShfl (.real .f32 y)).write
      pDst (.predicate (shufflePartner .index (thread t).lane ⟨0, 31, BitVec.ofInt 32 (-1)⟩).2))
    let s2 := s1.advance.write rOther (.real .f32 y)
    let s3 := (s2.emitKinds geometry (coord t) [.barrierArrive ⟨1, some 64, true⟩, .barrierReturn ⟨1, some 64, true⟩]).advance
    (MachineState.tick fixedProgram geometry (coord t) profile (memory p) O)^[4] s =
      s3.advance.write rAcc (.real .f32 y) := by
  let tick := MachineState.tick fixedProgram geometry (coord t) profile (memory p) O
  have ht0 := step_shfl_real fixedProgram p profile t O s .index rShfl pDst rIn rIdx rClamp rMask x y 0 31 (BitVec.ofInt 32 (-1))
    hs hf0 hin hidx hcl hmem ho
  dsimp only at ht0
  let ev : Event SymbolicByte := ⟨.program ⟨thread t, s.instruction, 0, 0⟩,
    .shuffle ⟨.index, ⟨0, 31, BitVec.ofInt 32 (-1)⟩, .real .f32 x, .real .f32 y⟩⟩
  let s1 := (({ s.advance with query := s.query + 1, events := s.events ++ [ev] }.write rShfl (.real .f32 y)).write
    pDst (.predicate (shufflePartner .index (thread t).lane ⟨0, 31, BitVec.ofInt 32 (-1)⟩).2))
  have ht1 := step_mov_b32_real fixedProgram p profile t O s1 rOther rShfl y
    (by simp [s1, MachineState.write, MachineState.advance, hs])
    (by simp [s1, MachineState.write, MachineState.advance]; exact hf1)
    (by simp [s1, MachineState.write, PTX.put, hne_shfl_p])
  let s2 := s1.advance.write rOther (.real .f32 y)
  have ht2 := step_bar_sync fixedProgram p profile t O s2 rBar rCap
    (by simp [s2, s1, MachineState.write, MachineState.advance, hs])
    (by simp [s2, s1, MachineState.write, MachineState.advance, Nat.add_assoc, hf2])
    (by simp [s2, s1, MachineState.write, MachineState.advance, PTX.put, hne_bar_s, hne_bar_p, hne_bar_o, hbar])
    (by simp [s2, s1, MachineState.write, MachineState.advance, PTX.put, hne_cap_s, hne_cap_p, hne_cap_o, hcap])
  let s3 := (s2.emitKinds geometry (coord t) [.barrierArrive ⟨1, some 64, true⟩, .barrierReturn ⟨1, some 64, true⟩]).advance
  have ht3 := step_add_f32_zero fixedProgram p profile t O s3 rAcc rOther y
    (by simp [s3, s2, s1, MachineState.emitKinds, MachineState.write, MachineState.advance, hs])
    (by simp [s3, s2, s1, MachineState.emitKinds, MachineState.write, MachineState.advance, Nat.add_assoc, hf3])
    (by simp [s3, s2, s1, MachineState.emitKinds, MachineState.write, MachineState.advance, PTX.put])
  change tick (tick (tick (tick s))) = _
  dsimp only [tick] at ht0 ht1 ht2 ht3 ⊢
  rw [ht0, ht1, ht2, ht3]

private theorem fixed_fwd_phase4 (p : Params) (noWrap : ∀ b, p.base b + 256 ≤ 2^64)
    (aligned : ∀ b, p.base b % 4 = 0)
    (disjoint : ∀ a b, a ≠ b → p.base a + 256 ≤ p.base b ∨ p.base b + 256 ≤ p.base a)
    (profile : MachineProfile) (a0 a1 : Tid → ℝ) (t : Tid) (s49 : MachineState)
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
    let d := fixedForwardData p noWrap a0 a1 t
    ∃ s64 : MachineState,
      (MachineState.tick fixedProgram geometry (coord t) profile (memory p) (fixedOracle a0 a1 t))^[15] s49 = s64 ∧
      s64.status = .running ∧
      s64.pc = 64 ∧ s64.instruction = s49.instruction + 15 ∧ s64.query = 9 ∧
      s64.events = s49.events ++
        [ fMemLoadEvent t s49.instruction (fixedSharedAccess 4 (by decide) d.s0_1)
        , fMemLoadEvent t (s49.instruction + 1) (fixedSharedAccess 0 (by decide) d.s0_0)
        , fShflIdxEvent t (s49.instruction + 5) (if isWarpLeaderF t then d.s0_0 + d.s0_1 else d.s0_0) d.sh0_outS
        , fBarArriveEvent t (s49.instruction + 7)
        , fBarReturnEvent t (s49.instruction + 7)
        , fMemStoreEvent t (s49.instruction + 12) (fixedGlobalAccess p .out0 t (noWrap .out0) d.sh0_out) ] ∧
      s64.registers 127 = some (.bits 64 (BitVec.ofNat 64 (p.base .in1 + 4 * t.val))) ∧
      s64.registers 124 = some (.bits 64 (BitVec.ofNat 64 (4 * t.val))) ∧
      (∀ r, r ∈ [6, 8, 54, 56, 57, 58, 61, 64, 67, 70, 80, 81, 118] → s64.registers r = s49.registers r) := by
  let O := fixedOracle a0 a1 t
  let tick := MachineState.tick fixedProgram geometry (coord t) profile (memory p) O
  let d := fixedForwardData p noWrap a0 a1 t
  let s0_1 := d.s0_1; let s0_0 := d.s0_0; let sh0_out := d.sh0_out
  have ht49 := step_ld_f32 fixedProgram p profile t .sharedCTA (.inl rfl) (by decide) O s49
    30 ⟨.immediate (.bits 32 0), 4⟩ 4 s0_1 (fixedSharedAccess 4 (by decide) s0_1)
    hs (by rw [hpc]; rfl) (f_mp_imm32_off s49 t 4) (by simp [O, hq, fixedOracle, s0_1, d, fixedForwardData])
    (shared_store_f32_access p t 4 (by decide) (by decide) s0_1)
  let s50 := ({(s49.emitMemory geometry (coord t)
      ⟨.gpuThread (thread t), .load, ⟨.weak, none, .generic⟩, some (fixedSharedAccess 4 (by decide) s0_1), none⟩).advance
      with query := s49.query + 1}).write 30 (.real .f32 s0_1)
  have ht50 := step_ld_f32 fixedProgram p profile t .sharedCTA (.inl rfl) (by decide) O s50
    31 ⟨.immediate (.bits 32 0), 0⟩ 0 s0_0 (fixedSharedAccess 0 (by decide) s0_0)
    (by simp [s50, MachineState.write, MachineState.advance, MachineState.emitMemory, hs])
    (by simp [s50, MachineState.write, MachineState.advance, MachineState.emitMemory, hpc]; rfl)
    (f_mp_imm32_off s50 t 0)
    (by simp [s50, MachineState.write, MachineState.advance, MachineState.emitMemory, O, hq, fixedOracle, s0_0, d, fixedForwardData])
    (shared_store_f32_access p t 0 (by decide) (by decide) s0_0)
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
  have ht54_57 := fixed_fwd_shfl_idx_bar_add p profile t O s54
    86 9 83 81 56 58 34 35 70 80 sh0_in sh0_out
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by simp [s54, s53, s52, s51, s50, MachineState.write, MachineState.advance, MachineState.emitMemory, hs])
    (by simp [s54, s53, s52, s51, s50, MachineState.write, MachineState.advance, MachineState.emitMemory, hpc]; rfl)
    (by simp [s54, s53, s52, s51, s50, MachineState.write, MachineState.advance, MachineState.emitMemory, hpc]; rfl)
    (by simp [s54, s53, s52, s51, s50, MachineState.write, MachineState.advance, MachineState.emitMemory, hpc]; rfl)
    (by simp [s54, s53, s52, s51, s50, MachineState.write, MachineState.advance, MachineState.emitMemory, hpc]; rfl)
    (by simp [s54, MachineState.write, PTX.put])
    (by simp [s54, s53, s52, s51, s50, MachineState.write, MachineState.advance, MachineState.emitMemory, PTX.put, h81])
    (by simp [s54, s53, s52, s51, s50, MachineState.write, MachineState.advance, MachineState.emitMemory, PTX.put, h56])
    (by simp [s54, s53, s52, s51, s50, MachineState.write, MachineState.advance, MachineState.emitMemory, PTX.put, h58])
    (by simp [s54, s53, s52, s51, s50, MachineState.write, MachineState.advance, MachineState.emitMemory, PTX.put, h70])
    (by simp [s54, s53, s52, s51, s50, MachineState.write, MachineState.advance, MachineState.emitMemory, PTX.put, h80])
    (by simp [s54, s53, s52, s51, s50, MachineState.write, MachineState.advance, MachineState.emitMemory, O, hq, fixedOracle, sh0_out, d, fixedForwardData])
  dsimp only at ht54_57
  let s58 := (((({ s54.advance with query := s54.query + 1, events := s54.events ++ [fShflIdxEvent t s54.instruction sh0_in d.sh0_outS] }.write
      86 d.sh0_outS).write 9 (.predicate (shufflePartner .index (thread t).lane ⟨0, 31, BitVec.ofInt 32 (-1)⟩).2)).advance.write
      34 d.sh0_outS).emitKinds geometry (coord t) [.barrierArrive ⟨1, some 64, true⟩, .barrierReturn ⟨1, some 64, true⟩]).advance.advance.write 35 (.real .f32 sh0_out)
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
    hp61 (by simp [MachineState.operand, s61, s60, s59, s58, MachineState.write, MachineState.advance, PTX.put])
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
  have hrun15 : tick^[15] s49 = s64 := by
    rw [show (15 : Nat) = 6 + 4 + 5 from by decide, Function.iterate_add_apply, Function.iterate_add_apply]
    have h5 : tick^[5] s49 = s54 := by
      change tick (tick (tick (tick (tick s49)))) = s54; dsimp only [tick]; rw [ht49, ht50, ht51, ht52, ht53]
    rw [h5]
    have h4 : tick^[4] s54 = s58 := by
      simpa [tick, s58, sh0_out, d, fixedForwardData, fShflIdxEvent] using ht54_57
    rw [h4]
    change tick (tick (tick (tick (tick (tick s58))))) = s64; dsimp only [tick]; rw [ht58, ht59, ht60, ht61, ht62, ht63]
  refine ⟨s64, hrun15, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [s64, s63, s62, s61, s60, s59, s58, s54, s53, s52, s51, s50, MachineState.emitKinds, MachineState.write, MachineState.advance, MachineState.emitMemory, hs]
  · simp [s64, s63, s62, s61, s60, s59, s58, s54, s53, s52, s51, s50, MachineState.emitKinds, MachineState.write, MachineState.advance, MachineState.emitMemory, hpc]
  · simp [s64, s63, s62, s61, s60, s59, s58, s54, s53, s52, s51, s50, MachineState.emitKinds, MachineState.write, MachineState.advance, MachineState.emitMemory]
  · simp [s64, s63, s62, s61, s60, s59, s58, s54, s53, s52, s51, s50, MachineState.emitKinds, MachineState.write, MachineState.advance, MachineState.emitMemory, hq]
  · simp [s64, s63, s62, s61, s60, s59, s58, s54, s53, s52, s51, s50, MachineState.emitKinds, MachineState.write, MachineState.advance, MachineState.emitMemory,
      fMemLoadEvent, fShflIdxEvent, fBarArriveEvent, fBarReturnEvent, fMemStoreEvent, sh0_in, acc61, thread, s0_1, s0_0, sh0_out, d, fixedForwardData, List.append_assoc]
  · simp [s64, MachineState.write, PTX.put]
  · simp [s64, s63, s62, s61, s60, MachineState.write, MachineState.advance, MachineState.emitMemory, PTX.put]
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    have hn : ∀ x ∈ ([127, 126, 125, 124, 123, 35, 34, 9, 86, 83, 33, 32, 31, 30] : List Register), r ≠ x := by
      rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    simp [s64, s63, s62, s61, s60, s59, s58, s54, s53, s52, s51, s50, MachineState.emitKinds, MachineState.write, MachineState.advance, MachineState.emitMemory, PTX.put,
      hn 127 (by decide), hn 126 (by decide), hn 125 (by decide), hn 124 (by decide), hn 123 (by decide), hn 35 (by decide),
      hn 34 (by decide), hn 9 (by decide), hn 86 (by decide), hn 83 (by decide), hn 33 (by decide), hn 32 (by decide), hn 31 (by decide), hn 30 (by decide)]

private theorem fixed_fwd_bfly_r1_prep_triple (p : Params) (profile : MachineProfile) (t : Tid)
    (O : Oracle) (s : MachineState)
    (rIn rCur rShfl pDst rOff rClamp rMask rOther rAcc : Register)
    (x y : ℝ) (offVal : BitVec 32)
    (hne_cur : rCur ≠ rIn) (hne_cur_s : rCur ≠ rShfl) (hne_cur_p : rCur ≠ pDst) (hne_cur_o : rCur ≠ rOther)
    (_hne_in_s : rIn ≠ rShfl) (_hne_in_p : rIn ≠ pDst)
    (hne_shfl_p : rShfl ≠ pDst)
    (hne_off_in : rOff ≠ rIn) (hne_cl_in : rClamp ≠ rIn) (hne_mask_in : rMask ≠ rIn)
    (hs : s.status = .running)
    (hf0 : fixedProgram[s.pc]? = some ⟨none, .scalar (.move (.raw .w32) rIn (.register rCur))⟩)
    (hf1 : fixedProgram[s.pc + 1]? = some ⟨none, .shuffle ⟨.butterfly, rShfl, some pDst, .register rIn, .register rOff, .register rClamp, .register rMask⟩⟩)
    (hf2 : fixedProgram[s.pc + 2]? = some ⟨none, .scalar (.move (.raw .w32) rOther (.register rShfl))⟩)
    (hf3 : fixedProgram[s.pc + 3]? = some ⟨none, .scalar (.realBinary .add .f32 ⟨none, .precise, false, false⟩ rAcc (.register rCur) (.register rOther))⟩)
    (hcur : s.registers rCur = some (.real .f32 x))
    (hoff : s.registers rOff = some (.bits 32 offVal))
    (hcl : s.registers rClamp = some (.bits 32 31))
    (hmem : s.registers rMask = some (.bits 32 (BitVec.ofInt 32 (-1))))
    (ho : O s.query = .scalar (.real .f32 y)) :
    ∃ s' : MachineState,
      (MachineState.tick fixedProgram geometry (coord t) profile (memory p) O)^[4] s = s' ∧
      s'.status = .running ∧
      s'.pc = s.pc + 4 ∧ s'.instruction = s.instruction + 4 ∧ s'.query = s.query + 1 ∧
      s'.events = s.events ++ [fShflBflyEvent t (s.instruction + 1) offVal x (.real .f32 y)] ∧
      s'.registers rAcc = some (.real .f32 (x + y)) ∧
      (∀ r, r ≠ rIn → r ≠ rShfl → r ≠ pDst → r ≠ rOther → r ≠ rAcc → s'.registers r = s.registers r) := by
  let tick := MachineState.tick fixedProgram geometry (coord t) profile (memory p) O
  have ht0 := step_mov_b32_real fixedProgram p profile t O s rIn rCur x hs hf0 hcur
  let s1 := s.advance.write rIn (.real .f32 x)
  have ht3 := step_bfly_triple fixedProgram p profile t O s1 rShfl pDst rIn rOff rClamp rMask rOther rAcc rCur
    x y offVal 31 (BitVec.ofInt 32 (-1)) hne_cur_s hne_cur_p hne_cur_o hne_shfl_p
    (by simp [s1, MachineState.write, MachineState.advance, hs])
    (by simp [s1, MachineState.write, MachineState.advance]; exact hf1)
    (by simp [s1, MachineState.write, MachineState.advance, Nat.add_assoc]; exact hf2)
    (by simp [s1, MachineState.write, MachineState.advance, Nat.add_assoc]; exact hf3)
    (by simp [s1, MachineState.write, PTX.put])
    (by simp [s1, MachineState.write, MachineState.advance, PTX.put, hne_cur, hcur])
    (by simp [s1, MachineState.write, MachineState.advance, PTX.put, hne_off_in, hoff])
    (by simp [s1, MachineState.write, MachineState.advance, PTX.put, hne_cl_in, hcl])
    (by simp [s1, MachineState.write, MachineState.advance, PTX.put, hne_mask_in, hmem])
    (by simp [s1, MachineState.write, MachineState.advance]; exact ho)
  dsimp only at ht3
  let ev := fShflBflyEvent t (s.instruction + 1) offVal x (.real .f32 y)
  let s2 := (({ s1.advance with query := s1.query + 1, events := s1.events ++ [ev] }.write
    rShfl (.real .f32 y)).write pDst (.predicate (shufflePartner .butterfly (thread t).lane ⟨offVal, 31, BitVec.ofInt 32 (-1)⟩).2))
  let s3 := s2.advance.write rOther (.real .f32 y)
  let s4 := s3.advance.write rAcc (.real .f32 (x + y))
  refine ⟨s4, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change tick (tick (tick (tick s))) = s4
    dsimp only [tick] at ht0 ⊢
    rw [ht0]
    exact ht3
  · simp [s4, s3, s2, s1, MachineState.write, MachineState.advance, hs]
  · simp [s4, s3, s2, s1, MachineState.write, MachineState.advance]
  · simp [s4, s3, s2, s1, MachineState.write, MachineState.advance]
  · simp [s4, s3, s2, s1, MachineState.write, MachineState.advance]
  · simp [s4, s3, s2, s1, MachineState.write, MachineState.advance, ev, fShflBflyEvent]
  · simp [s4, MachineState.write, PTX.put]
  · intro r h1 h2 h3 h4 h5
    simp [s4, s3, s2, s1, MachineState.write, MachineState.advance, PTX.put, h1, h2, h3, h4, h5]

private theorem fixed_fwd_phase5 (p : Params) (noWrap : ∀ b, p.base b + 256 ≤ 2^64)
    (aligned : ∀ b, p.base b % 4 = 0)
    (disjoint : ∀ a b, a ≠ b → p.base a + 256 ≤ p.base b ∨ p.base b + 256 ≤ p.base a)
    (profile : MachineProfile) (a0 a1 : Tid → ℝ) (t : Tid) (s64 : MachineState)
    (hs : s64.status = .running) (hpc : s64.pc = 64) (hq : s64.query = 9)
    (h127 : s64.registers 127 = some (.bits 64 (BitVec.ofNat 64 (p.base .in1 + 4 * t.val))))
    (h56 : s64.registers 56 = some (.bits 32 31))
    (h57 : s64.registers 57 = some (.bits 32 16))
    (h58 : s64.registers 58 = some (.bits 32 (BitVec.ofInt 32 (-1))))
    (h61 : s64.registers 61 = some (.bits 32 8))
    (h64r : s64.registers 64 = some (.bits 32 4))
    (h67 : s64.registers 67 = some (.bits 32 2))
    (h70 : s64.registers 70 = some (.bits 32 1)) :
    let w := tidWarp t; let l := tidLane t
    let d := fixedForwardData p noWrap a0 a1 t
    ∃ s85 : MachineState,
      (MachineState.tick fixedProgram geometry (coord t) profile (memory p) (fixedOracle a0 a1 t))^[21] s64 = s85 ∧
      s85.status = .running ∧
      s85.pc = 85 ∧ s85.instruction = s64.instruction + 21 ∧ s85.query = 15 ∧
      s85.events = s64.events ++
        [ fMemLoadEvent t s64.instruction (fixedGlobalAccess p .in1 t (noWrap .in1) d.in1Val)
        , fShflBflyEvent t (s64.instruction + 2) 16 d.in1Val d.c0s
        , fShflBflyEvent t (s64.instruction + 6) 8 (d.in1Val + d.c0) d.c1s
        , fShflBflyEvent t (s64.instruction + 10) 4 ((d.in1Val + d.c0) + d.c1) d.c2s
        , fShflBflyEvent t (s64.instruction + 14) 2 (((d.in1Val + d.c0) + d.c1) + d.c2) d.c3s
        , fShflBflyEvent t (s64.instruction + 18) 1 ((((d.in1Val + d.c0) + d.c1) + d.c2) + d.c3) d.c4s ] ∧
      s85.registers 19 = some (.real .f32 (fStage5 a1 w l)) ∧
      (∀ r, r ∈ [6, 8, 54, 80, 81, 118, 124] → s85.registers r = s64.registers r) := by
  let O := fixedOracle a0 a1 t
  let tick := MachineState.tick fixedProgram geometry (coord t) profile (memory p) O
  let w := tidWarp t; let l := tidLane t
  have hst0 : fStage0 a1 w l = a1 t := by simp [w, l, fStage0, warpTid_tid]
  have hp64 := f_mp_reg64 s64 t 127 (BitVec.ofNat 64 (p.base .in1 + 4 * t.val)) h127
  have ha64 := global_f32_access p t .in1 noWrap (aligned .in1) disjoint t (fStage0 a1 w l)
  have ht64 := step_ld_f32 fixedProgram p profile t .global (.inr rfl) (by decide) O s64 36 ⟨.register 127, 0⟩
    _ (fStage0 a1 w l) (fixedGlobalAccess p .in1 t (noWrap .in1) (fStage0 a1 w l)) hs (by rw [hpc]; rfl) hp64
    (by simp [O, hq, fixedOracle, hst0]) ha64
  let s65 := ({(s64.emitMemory geometry (coord t)
      ⟨.gpuThread (thread t), .load, ⟨.weak, none, .generic⟩, some (fixedGlobalAccess p .in1 t (noWrap .in1) (fStage0 a1 w l)), none⟩).advance
      with query := s64.query + 1}).write 36 (.real .f32 (fStage0 a1 w l))
  obtain ⟨s69, ht69, hs69, pc69, i69, q69, e69, r38, f69⟩ :=
    fixed_fwd_bfly_r1_prep_triple p profile t O s65 87 36 89 10 57 56 58 37 38 (fStage0 a1 w l) (fBfly0 a1 w l) 16
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
      (by simp [s65, MachineState.write, MachineState.advance, MachineState.emitMemory, hs])
      (by simp [s65, MachineState.write, MachineState.advance, MachineState.emitMemory, hpc]; rfl)
      (by simp [s65, MachineState.write, MachineState.advance, MachineState.emitMemory, hpc]; rfl)
      (by simp [s65, MachineState.write, MachineState.advance, MachineState.emitMemory, hpc]; rfl)
      (by simp [s65, MachineState.write, MachineState.advance, MachineState.emitMemory, hpc]; rfl)
      (by simp [s65, MachineState.write, PTX.put])
      (by simp [s65, MachineState.write, MachineState.advance, MachineState.emitMemory, PTX.put, h57])
      (by simp [s65, MachineState.write, MachineState.advance, MachineState.emitMemory, PTX.put, h56])
      (by simp [s65, MachineState.write, MachineState.advance, MachineState.emitMemory, PTX.put, h58])
      (by simp [s65, MachineState.write, O, w, l, hq, fixedOracle])
  have hpc69 : s69.pc = 69 := by simp [pc69, s65, MachineState.write, MachineState.advance, MachineState.emitMemory, hpc]
  obtain ⟨s73, ht73, hs73, pc73, i73, q73, e73, r40, f73⟩ :=
    fixed_fwd_bfly_r1_prep_triple p profile t O s69 90 38 92 11 61 56 58 39 40 (fStage1 a1 w l) (fBfly1 a1 w l) 8
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
      hs69 (by rw [hpc69]; rfl) (by rw [hpc69]; rfl) (by rw [hpc69]; rfl) (by rw [hpc69]; rfl) r38
      (by rw [f69 61 (by decide) (by decide) (by decide) (by decide) (by decide)]; simp [s65, MachineState.write, MachineState.advance, MachineState.emitMemory, PTX.put, h61])
      (by rw [f69 56 (by decide) (by decide) (by decide) (by decide) (by decide)]; simp [s65, MachineState.write, MachineState.advance, MachineState.emitMemory, PTX.put, h56])
      (by rw [f69 58 (by decide) (by decide) (by decide) (by decide) (by decide)]; simp [s65, MachineState.write, MachineState.advance, MachineState.emitMemory, PTX.put, h58])
      (by rw [q69]; simp [s65, MachineState.write, O, w, l, hq, fixedOracle])
  have hpc73 : s73.pc = 73 := by omega
  obtain ⟨s77, ht77, hs77, pc73_, i77, q77, e77, r42, f77⟩ :=
    fixed_fwd_bfly_r1_prep_triple p profile t O s73 93 40 94 12 64 56 58 41 42 (fStage2 a1 w l) (fBfly2 a1 w l) 4
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
      hs73 (by rw [hpc73]; rfl) (by rw [hpc73]; rfl) (by rw [hpc73]; rfl) (by rw [hpc73]; rfl) r40
      (by rw [f73 64 (by decide) (by decide) (by decide) (by decide) (by decide),
              f69 64 (by decide) (by decide) (by decide) (by decide) (by decide)]; simp [s65, MachineState.write, MachineState.advance, MachineState.emitMemory, PTX.put, h64r])
      (by rw [f73 56 (by decide) (by decide) (by decide) (by decide) (by decide),
              f69 56 (by decide) (by decide) (by decide) (by decide) (by decide)]; simp [s65, MachineState.write, MachineState.advance, MachineState.emitMemory, PTX.put, h56])
      (by rw [f73 58 (by decide) (by decide) (by decide) (by decide) (by decide),
              f69 58 (by decide) (by decide) (by decide) (by decide) (by decide)]; simp [s65, MachineState.write, MachineState.advance, MachineState.emitMemory, PTX.put, h58])
      (by rw [q73, q69]; simp [s65, MachineState.write, O, w, l, hq, fixedOracle])
  have hpc77 : s77.pc = 77 := by omega
  obtain ⟨s81, ht81, hs81, pc81, i81, q81, e81, r44, f81⟩ :=
    fixed_fwd_bfly_r1_prep_triple p profile t O s77 95 42 97 13 67 56 58 43 44 (fStage3 a1 w l) (fBfly3 a1 w l) 2
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
      hs77 (by rw [hpc77]; rfl) (by rw [hpc77]; rfl) (by rw [hpc77]; rfl) (by rw [hpc77]; rfl) r42
      (by rw [f77 67 (by decide) (by decide) (by decide) (by decide) (by decide),
              f73 67 (by decide) (by decide) (by decide) (by decide) (by decide),
              f69 67 (by decide) (by decide) (by decide) (by decide) (by decide)]; simp [s65, MachineState.write, MachineState.advance, MachineState.emitMemory, PTX.put, h67])
      (by rw [f77 56 (by decide) (by decide) (by decide) (by decide) (by decide),
              f73 56 (by decide) (by decide) (by decide) (by decide) (by decide),
              f69 56 (by decide) (by decide) (by decide) (by decide) (by decide)]; simp [s65, MachineState.write, MachineState.advance, MachineState.emitMemory, PTX.put, h56])
      (by rw [f77 58 (by decide) (by decide) (by decide) (by decide) (by decide),
              f73 58 (by decide) (by decide) (by decide) (by decide) (by decide),
              f69 58 (by decide) (by decide) (by decide) (by decide) (by decide)]; simp [s65, MachineState.write, MachineState.advance, MachineState.emitMemory, PTX.put, h58])
      (by rw [q77, q73, q69]; simp [s65, MachineState.write, O, w, l, hq, fixedOracle])
  have hpc81 : s81.pc = 81 := by omega
  obtain ⟨s85, ht85, hs85, pc85, i85, q85, e85, r19, f85⟩ :=
    fixed_fwd_bfly_r1_prep_triple p profile t O s81 98 44 99 14 70 56 58 45 19 (fStage4 a1 w l) (fBfly4 a1 w l) 1
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
      hs81 (by rw [hpc81]; rfl) (by rw [hpc81]; rfl) (by rw [hpc81]; rfl) (by rw [hpc81]; rfl) r44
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
      (by rw [q81, q77, q73, q69]; simp [s65, MachineState.write, O, w, l, hq, fixedOracle])
  have hrun21 : tick^[21] s64 = s85 := by
    have h1 : tick^[1] s64 = s65 := by simpa [s65, tick] using ht64
    rw [show (21 : Nat) = 4 + (4 + (4 + (4 + (4 + 1)))) from rfl,
      Function.iterate_add_apply, Function.iterate_add_apply, Function.iterate_add_apply,
      Function.iterate_add_apply, Function.iterate_add_apply]
    dsimp only [tick] at ht69 ht73 ht77 ht81 ht85 ⊢
    rw [h1, ht69, ht73, ht77, ht81, ht85]
  refine ⟨s85, hrun21, hs85, by omega, ?_, ?_, ?_, r19, ?_⟩
  · simp [i85, i81, i77, i73, i69, s65, MachineState.write, MachineState.advance, MachineState.emitMemory]
  · simp [q85, q81, q77, q73, q69, s65, MachineState.write, MachineState.advance, MachineState.emitMemory, hq]
  · simp [e85, e81, e77, e73, e69, i81, i77, i73, i69, s65, MachineState.write, MachineState.advance, MachineState.emitMemory,
      w, l, fixedForwardData, fMemLoadEvent, fShflBflyEvent, fStage0, fStage1, fStage2, fStage3, fStage4, warpTid_tid,
      thread, List.append_assoc]
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    have hn : ∀ x ∈ ([98, 99, 14, 45, 19, 95, 97, 13, 43, 44, 93, 94, 12, 41, 42,
        90, 92, 11, 39, 40, 87, 89, 10, 37, 38, 36] : List Register), r ≠ x := by
      rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    rw [f85 r (hn 98 (by decide)) (hn 99 (by decide)) (hn 14 (by decide)) (hn 45 (by decide)) (hn 19 (by decide)),
        f81 r (hn 95 (by decide)) (hn 97 (by decide)) (hn 13 (by decide)) (hn 43 (by decide)) (hn 44 (by decide)),
        f77 r (hn 93 (by decide)) (hn 94 (by decide)) (hn 12 (by decide)) (hn 41 (by decide)) (hn 42 (by decide)),
        f73 r (hn 90 (by decide)) (hn 92 (by decide)) (hn 11 (by decide)) (hn 39 (by decide)) (hn 40 (by decide)),
        f69 r (hn 87 (by decide)) (hn 89 (by decide)) (hn 10 (by decide)) (hn 37 (by decide)) (hn 38 (by decide))]
    simp [s65, MachineState.write, MachineState.advance, MachineState.emitMemory, PTX.put, hn 36 (by decide)]

private theorem fixed_fwd_phase6 (p : Params) (noWrap : ∀ b, p.base b + 256 ≤ 2^64)
    (aligned : ∀ b, p.base b % 4 = 0)
    (disjoint : ∀ a b, a ≠ b → p.base a + 256 ≤ p.base b ∨ p.base b + 256 ≤ p.base a)
    (profile : MachineProfile) (a0 a1 : Tid → ℝ) (t : Tid) (warpSum1 : ℝ)
    (s85 : MachineState)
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
    let fd := fixedForwardData p noWrap a0 a1 t
    ∃ sEnd : MachineState,
      (MachineState.tick fixedProgram geometry (coord t) profile (memory p) (fixedOracle a0 a1 t))^[18 + d] s85 = sEnd ∧
      sEnd.status = .exited ∧
      sEnd.events = s85.events ++
        (if isWarpLeaderF t then
          [fMemStoreEvent t (s85.instruction + 5) (fixedSharedAccess (if t.val < 32 then 0 else 4) (by split_ifs <;> omega) warpSum1)]
         else []) ++
        [ fBarArriveEvent t (s85.instruction + 2 + d)
        , fBarReturnEvent t (s85.instruction + 2 + d)
        , fMemLoadEvent t (s85.instruction + 3 + d) (fixedSharedAccess 4 (by decide) fd.s1_1)
        , fMemLoadEvent t (s85.instruction + 4 + d) (fixedSharedAccess 0 (by decide) fd.s1_0)
        , fShflIdxEvent t (s85.instruction + 10 + d) (if isWarpLeaderF t then fd.s1_0 + fd.s1_1 else fd.s1_0) fd.sh1_outS
        , fBarArriveEvent t (s85.instruction + 12 + d)
        , fBarReturnEvent t (s85.instruction + 12 + d)
        , fMemStoreEvent t (s85.instruction + 16 + d) (fixedGlobalAccess p .out1 t (noWrap .out1) fd.sh1_out)
        , fExitEvent t (s85.instruction + 17 + d) ] := by
  let O := fixedOracle a0 a1 t
  let tick := MachineState.tick fixedProgram geometry (coord t) profile (memory p) O
  let fd := fixedForwardData p noWrap a0 a1 t
  let s1_1 := fd.s1_1; let s1_0 := fd.s1_0; let sh1_out := fd.sh1_out
  have ht85 := step_bra_pred fixedProgram p profile t O s85 6 91 (!isWarpLeaderF t) hs (by rw [hpc]; rfl) h6
  have postStep : ∀ (sMid : MachineState),
      sMid.status = .running → sMid.pc = 91 → sMid.query = 15 →
      sMid.registers 8 = some (.predicate (isWarpLeaderF t)) →
      sMid.registers 80 = some (.bits 32 64) →
      sMid.registers 81 = some (.bits 32 0) →
      sMid.registers 118 = some (.bits 64 (parameterPointer p 3)) →
      sMid.registers 124 = some (.bits 64 (BitVec.ofNat 64 (4 * t.val))) →
      ∃ sEnd : MachineState,
        tick^[17] sMid = sEnd ∧
        sEnd.status = .exited ∧
        sEnd.events = sMid.events ++
          [ fBarArriveEvent t (sMid.instruction + 1)
          , fBarReturnEvent t (sMid.instruction + 1)
          , fMemLoadEvent t (sMid.instruction + 2) (fixedSharedAccess 4 (by decide) s1_1)
          , fMemLoadEvent t (sMid.instruction + 3) (fixedSharedAccess 0 (by decide) s1_0)
          , fShflIdxEvent t (sMid.instruction + 9) (if isWarpLeaderF t then s1_0 + s1_1 else s1_0) fd.sh1_outS
          , fBarArriveEvent t (sMid.instruction + 11)
          , fBarReturnEvent t (sMid.instruction + 11)
          , fMemStoreEvent t (sMid.instruction + 15) (fixedGlobalAccess p .out1 t (noWrap .out1) sh1_out)
          , fExitEvent t (sMid.instruction + 16) ] := by
    intro sMid hsMid pcMid qMid m8 m80 m81 m118 m124
    have ht91 := step_mov_u32_imm fixedProgram p profile t O sMid 107 1 hsMid (by rw [pcMid]; rfl)
    let s92 := sMid.advance.write 107 (.bits 32 1)
    have ht92 := step_bar_sync fixedProgram p profile t O s92 107 80
      (by simp [s92, MachineState.write, MachineState.advance, hsMid])
      (by simp [s92, MachineState.write, MachineState.advance, pcMid]; rfl)
      (by simp [s92, MachineState.write, PTX.put])
      (by simp [s92, MachineState.write, MachineState.advance, PTX.put, m80])
    let s93 := (s92.emitKinds geometry (coord t) [.barrierArrive ⟨1, some 64, true⟩, .barrierReturn ⟨1, some 64, true⟩]).advance
    have ht93 := step_ld_f32 fixedProgram p profile t .sharedCTA (.inl rfl) (by decide) O s93
      46 ⟨.immediate (.bits 32 0), 4⟩ 4 s1_1 (fixedSharedAccess 4 (by decide) s1_1)
      (by simp [s93, s92, MachineState.emitKinds, MachineState.write, MachineState.advance, hsMid])
      (by simp [s93, s92, MachineState.emitKinds, MachineState.write, MachineState.advance, pcMid]; rfl)
      (f_mp_imm32_off s93 t 4)
      (by simp [s93, s92, MachineState.emitKinds, MachineState.write, MachineState.advance, O, qMid, fixedOracle, s1_1, fd, fixedForwardData])
      (shared_store_f32_access p t 4 (by decide) (by decide) s1_1)
    let s94 := ({(s93.emitMemory geometry (coord t)
        ⟨.gpuThread (thread t), .load, ⟨.weak, none, .generic⟩, some (fixedSharedAccess 4 (by decide) s1_1), none⟩).advance
        with query := s93.query + 1}).write 46 (.real .f32 s1_1)
    have ht94 := step_ld_f32 fixedProgram p profile t .sharedCTA (.inl rfl) (by decide) O s94
      47 ⟨.immediate (.bits 32 0), 0⟩ 0 s1_0 (fixedSharedAccess 0 (by decide) s1_0)
      (by simp [s94, s93, s92, MachineState.emitKinds, MachineState.write, MachineState.advance, MachineState.emitMemory, hsMid])
      (by simp [s94, s93, s92, MachineState.emitKinds, MachineState.write, MachineState.advance, MachineState.emitMemory, pcMid]; rfl)
      (f_mp_imm32_off s94 t 0)
      (by simp [s94, s93, s92, MachineState.emitKinds, MachineState.write, MachineState.advance, MachineState.emitMemory, O, qMid, fixedOracle, s1_0, fd, fixedForwardData])
      (shared_store_f32_access p t 0 (by decide) (by decide) s1_0)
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
    have ht100_103 := fixed_fwd_shfl_idx_bar_add p profile t O s100
      113 16 110 81 111 112 50 51 107 80 sh1_in sh1_out
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by simp [s100, s99, s98, s97, s96, s95, s94, s93, s92, MachineState.emitKinds, MachineState.write, MachineState.advance, MachineState.emitMemory, hsMid])
      (by simp [s100, s99, s98, s97, s96, s95, s94, s93, s92, MachineState.emitKinds, MachineState.write, MachineState.advance, MachineState.emitMemory, pcMid]; rfl)
      (by simp [s100, s99, s98, s97, s96, s95, s94, s93, s92, MachineState.emitKinds, MachineState.write, MachineState.advance, MachineState.emitMemory, pcMid]; rfl)
      (by simp [s100, s99, s98, s97, s96, s95, s94, s93, s92, MachineState.emitKinds, MachineState.write, MachineState.advance, MachineState.emitMemory, pcMid]; rfl)
      (by simp [s100, s99, s98, s97, s96, s95, s94, s93, s92, MachineState.emitKinds, MachineState.write, MachineState.advance, MachineState.emitMemory, pcMid]; rfl)
      (by simp [s100, s99, s98, MachineState.write, MachineState.advance, PTX.put])
      (by simp [s100, s99, s98, s97, s96, s95, s94, s93, s92, MachineState.emitKinds, MachineState.write, MachineState.advance, MachineState.emitMemory, PTX.put, m81])
      (by simp [s100, s99, MachineState.write, MachineState.advance, PTX.put])
      (by simp [s100, MachineState.write, PTX.put])
      (by simp [s100, s99, s98, s97, s96, s95, s94, s93, s92, MachineState.emitKinds, MachineState.write, MachineState.advance, MachineState.emitMemory, PTX.put])
      (by simp [s100, s99, s98, s97, s96, s95, s94, s93, s92, MachineState.emitKinds, MachineState.write, MachineState.advance, MachineState.emitMemory, PTX.put, m80])
      (by simp [s100, s99, s98, s97, s96, s95, s94, s93, s92, MachineState.emitKinds, MachineState.write, MachineState.advance, MachineState.emitMemory, O, qMid, fixedOracle, sh1_out, fd, fixedForwardData])
    dsimp only at ht100_103
    let s104 := (((({ s100.advance with query := s100.query + 1, events := s100.events ++ [fShflIdxEvent t s100.instruction sh1_in fd.sh1_outS] }.write
        113 fd.sh1_outS).write 16 (.predicate (shufflePartner .index (thread t).lane ⟨0, 31, BitVec.ofInt 32 (-1)⟩).2)).advance.write
        50 fd.sh1_outS).emitKinds geometry (coord t) [.barrierArrive ⟨1, some 64, true⟩, .barrierReturn ⟨1, some 64, true⟩]).advance.advance.write 51 (.real .f32 sh1_out)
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
      hp106 (by simp [MachineState.operand, s106, s105, s104, MachineState.write, MachineState.advance, PTX.put])
      ha106 rfl (f_check_entry_param_global p t acc106.footprint rfl)
    let s107 := (s106.emitMemory geometry (coord t)
        ⟨.gpuThread (thread t), .store, ⟨.weak, none, .generic⟩, none, some acc106⟩).advance
    have ht107 := step_exit fixedProgram p profile t O s107
      (by simp [s107, s106, s105, s104, s100, s99, s98, s97, s96, s95, s94, s93, s92, MachineState.emitKinds, MachineState.write, MachineState.advance, MachineState.emitMemory, hsMid])
      (by simp [s107, s106, s105, s104, s100, s99, s98, s97, s96, s95, s94, s93, s92, MachineState.emitKinds, MachineState.write, MachineState.advance, MachineState.emitMemory, pcMid]; rfl)
    let sEnd := { s107.advance with status := .exited, events := s107.events ++ [fExitEvent t s107.instruction] }
    have hrun17 : tick^[17] sMid = sEnd := by
      rw [show (17 : Nat) = 4 + 4 + 9 from by decide, Function.iterate_add_apply, Function.iterate_add_apply]
      have h9 : tick^[9] sMid = s100 := by
        change tick (tick (tick (tick (tick (tick (tick (tick (tick sMid)))))))) = s100
        dsimp only [tick]; rw [ht91, ht92, ht93, ht94, ht95, ht96, ht97, ht98, ht99]
      rw [h9]
      have h4 : tick^[4] s100 = s104 := by
        simpa [tick, s104, sh1_out, fd, fixedForwardData, fShflIdxEvent] using ht100_103
      rw [h4]
      change tick (tick (tick (tick s104))) = sEnd
      dsimp only [tick]; rw [ht104, ht105, ht106, ht107]
      rfl
    refine ⟨sEnd, hrun17, rfl, ?_⟩
    simp [sEnd, s107, s106, s105, s104, s100, s99, s98, s97, s96, s95, s94, s93, s92,
      MachineState.emitKinds, MachineState.write, MachineState.advance, MachineState.emitMemory,
      fBarArriveEvent, fBarReturnEvent, fMemLoadEvent, fShflIdxEvent, fMemStoreEvent, fExitEvent,
      sh1_in, acc106, thread, s1_1, s1_0, sh1_out, fd, fixedForwardData, List.append_assoc]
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
    obtain ⟨sEnd, h17, hsEnd, heEnd⟩ := postStep s91
      (by simp [s91, s90, s89, s88, s87, s86, MachineState.write, MachineState.advance, MachineState.emitMemory, hs])
      (by simp [s91, s90, s89, s88, s87, s86, MachineState.write, MachineState.advance, MachineState.emitMemory, hpc])
      (by simp [s91, s90, s89, s88, s87, s86, MachineState.write, MachineState.advance, MachineState.emitMemory, hq])
      (by simp [s91, s90, s89, s88, s87, s86, MachineState.write, MachineState.advance, MachineState.emitMemory, PTX.put, h8])
      (by simp [s91, s90, s89, s88, s87, s86, MachineState.write, MachineState.advance, MachineState.emitMemory, PTX.put, h80])
      (by simp [s91, s90, s89, s88, s87, s86, MachineState.write, MachineState.advance, MachineState.emitMemory, PTX.put, h81])
      (by simp [s91, s90, s89, s88, s87, s86, MachineState.write, MachineState.advance, MachineState.emitMemory, PTX.put, h118])
      (by simp [s91, s90, s89, s88, s87, s86, MachineState.write, MachineState.advance, MachineState.emitMemory, PTX.put, h124])
    refine ⟨sEnd, ?_, hsEnd, ?_⟩
    · rw [show (18 + 5 : Nat) = 17 + 6 from by decide, Function.iterate_add_apply]
      have h6' : tick^[6] s85 = s91 := by
        change tick (tick (tick (tick (tick (tick s85))))) = s91; dsimp only [tick]; rw [ht85, ht86, ht87, ht88, ht89, ht90]
      rw [h6']; exact h17
    · simp [heEnd, s91, s90, s89, s88, s87, s86, MachineState.write, MachineState.advance, MachineState.emitMemory,
        fMemStoreEvent, acc90, thread, s1_1, s1_0, sh1_out, fd, hl, Nat.add_assoc]
  · have hfl : isWarpLeaderF t = false := Bool.eq_false_iff.mpr hl
    simp only [hfl, Bool.not_false, Bool.false_eq_true, ite_false, ite_true, Nat.add_zero] at ht85 ⊢
    let s91 := { s85 with pc := 91, instruction := s85.instruction + 1 }
    obtain ⟨sEnd, h17, hsEnd, heEnd⟩ := postStep s91
      (by simp [s91, hs]) (by simp [s91]) (by simp [s91, hq]) (by simp [s91, h8])
      (by simp [s91, h80]) (by simp [s91, h81]) (by simp [s91, h118]) (by simp [s91, h124])
    refine ⟨sEnd, ?_, hsEnd, ?_⟩
    · rw [show (18 : Nat) = 17 + 1 from by decide, Function.iterate_add_apply]
      have h1' : tick s85 = s91 := ht85
      rw [show tick^[1] s85 = s91 from h1']; exact h17
    · simp [heEnd, s91, s1_1, s1_0, sh1_out, fd, hfl, Nat.add_assoc]

theorem fixed_forward_run (p : Params) (initial : InitialMemory) (a0 a1 : Tid → ℝ)
    (hpre : Pre p initial a0 a1) (profile : MachineProfile) (t : Tid) :
    (runF p profile t (fixedOracle a0 a1 t) (fixedSteps t)).status = .exited ∧
    (runF p profile t (fixedOracle a0 a1 t) (fixedSteps t)).events =
      (fixedForwardData p hpre.noWrap a0 a1 t).threadEvents := by
  let O := fixedOracle a0 a1 t
  obtain ⟨s4, hr4, hs4, pc4, hi4, hq4, ev4, r119, r116, r117, r118⟩ :=
    fixed_fwd_phase1a p profile t O
  obtain ⟨s9, ht9, hs9, pc9, hi9, hq9, ev9, r122, r115, r54, f9⟩ :=
    fixed_fwd_phase1b p (hpre.noWrap .in0) profile t O s4 hs4 pc4 r119
  have hr9 : runF p profile t O 9 = s9 := by rw [show (9 : Nat) = 4 + 5 from rfl, runF_split, hr4]; exact ht9
  obtain ⟨s14, ht14, hs14, pc14, hi14, hq14, ev14, r20, r55, r56, r57, r58, f14⟩ :=
    fixed_fwd_phase1c p hpre.noWrap hpre.aligned hpre.disjoint profile a0 a1 t s9 hs9 pc9
      (by omega) (hq9.trans hq4) r122
  have hr14 : runF p profile t O 14 = s14 := by rw [show (14 : Nat) = 9 + 5 from rfl, runF_split, hr9]; exact ht14
  obtain ⟨s37, ht37, hs37, pc37, hi37, hq37, ev37, r18, r56_37, r57_37, r58_37, r61_37, r64_37, r67_37, r70_37, f37⟩ :=
    fixed_fwd_phase2 p hpre.noWrap profile a0 a1 t s14 hs14 pc14 hi14 hq14 r20 r55 r56 r57 r58
  have hr37 : runF p profile t O 37 = s37 := by rw [show (37 : Nat) = 14 + 23 from rfl, runF_split, hr14]; exact ht37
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
  obtain ⟨s49, ht49, hs49, pc49, hi49, hq49, ev49, r6_49, r8_49, r81_49, r80_49, f49⟩ :=
    fixed_fwd_phase3 p profile t O (fStage5 a0 (tidWarp t) (tidLane t)) s37 hs37 pc37 hi37 hq37 h54_37 r18 r70_37
  let idx49 := 37 + if isWarpLeaderF t then 12 else 7
  have hr49 : runF p profile t O idx49 = s49 := by rw [runF_split, hr37]; exact ht49
  obtain ⟨s64, ht64, hs64, pc64, hi64, hq64, ev64, r127, r124, f64⟩ :=
    fixed_fwd_phase4 p hpre.noWrap hpre.aligned hpre.disjoint profile a0 a1 t s49 hs49 pc49 hq49
      r8_49 r81_49 r80_49
      (by rw [f49 56 (by decide)]; exact r56_37)
      (by rw [f49 58 (by decide)]; exact r58_37)
      (by rw [f49 70 (by decide)]; exact r70_37)
      (by rw [f49 115 (by decide)]; exact h115_37)
      (by rw [f49 116 (by decide)]; exact h116_37)
      (by rw [f49 117 (by decide)]; exact h117_37)
  have hr64 : runF p profile t O (idx49 + 15) = s64 := by rw [runF_split, hr49]; exact ht64
  obtain ⟨s85, ht85, hs85, pc85, hi85, hq85, ev85, r19, f85⟩ :=
    fixed_fwd_phase5 p hpre.noWrap hpre.aligned hpre.disjoint profile a0 a1 t s64 hs64 pc64 hq64
      r127
      (by rw [f64 56 (by decide), f49 56 (by decide)]; exact r56_37)
      (by rw [f64 57 (by decide), f49 57 (by decide)]; exact r57_37)
      (by rw [f64 58 (by decide), f49 58 (by decide)]; exact r58_37)
      (by rw [f64 61 (by decide), f49 61 (by decide)]; exact r61_37)
      (by rw [f64 64 (by decide), f49 64 (by decide)]; exact r64_37)
      (by rw [f64 67 (by decide), f49 67 (by decide)]; exact r67_37)
      (by rw [f64 70 (by decide), f49 70 (by decide)]; exact r70_37)
  have hr85 : runF p profile t O (idx49 + 15 + 21) = s85 := by rw [runF_split, hr64]; exact ht85
  obtain ⟨sEnd, htEnd, hsEnd, evEnd⟩ :=
    fixed_fwd_phase6 p hpre.noWrap hpre.aligned hpre.disjoint profile a0 a1 t (fStage5 a1 (tidWarp t) (tidLane t))
      s85 hs85 pc85 hq85
      (by rw [f85 6 (by decide), f64 6 (by decide)]; exact r6_49)
      (by rw [f85 8 (by decide), f64 8 (by decide)]; exact r8_49)
      (by rw [f85 54 (by decide), f64 54 (by decide), f49 54 (by decide)]; exact h54_37)
      (by rw [f85 80 (by decide), f64 80 (by decide)]; exact r80_49)
      (by rw [f85 81 (by decide), f64 81 (by decide)]; exact r81_49)
      r19
      (by rw [f85 118 (by decide), f64 118 (by decide), f49 118 (by decide)]; exact h118_37)
      (by rw [f85 124 (by decide)]; exact r124)
  have hsteps : fixedSteps t = (idx49 + 15 + 21) + (18 + if isWarpLeaderF t then 5 else 0) := by
    dsimp only [fixedSteps, idx49]; split_ifs <;> omega
  have hrEnd : runF p profile t O (fixedSteps t) = sEnd := by
    rw [hsteps, runF_split, hr85]; exact htEnd
  rw [hrEnd]
  refine ⟨hsEnd, ?_⟩
  rw [evEnd, ev85, ev64, ev49, ev37, ev14, ev9, ev4]
  by_cases hl : isWarpLeaderF t = true
  all_goals
    simp [fixedForwardData, FixedThreadData.threadEvents, FixedThreadData.warpSum0, FixedThreadData.warpSum1,
      hl, hi64, hi85, hi49, fStage5, fStage4, fStage3, fStage2, fStage1, fStage0, warpTid_tid]

noncomputable def fixedCandidate (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a0 a1 : Tid → ℝ) : ExecutionCandidate (fixedKernel p profile initial) where
  oracle := fun th => fixedOracle a0 a1 th.localThread.x
  steps := fun th => fixedSteps th.localThread.x

theorem fixed_complete (p : Params) (initial : InitialMemory) (a0 a1 : Tid → ℝ)
    (hpre : Pre p initial a0 a1) (profile : MachineProfile) :
    (fixedCandidate p profile initial a0 a1).Complete := by
  intro th
  dsimp only [ExecutionCandidate.Complete, ExecutionCandidate.finalState, fixedCandidate]
  rw [← f_coord_localX th]
  exact (fixed_forward_run p initial a0 a1 hpre profile th.localThread.x).1

theorem fixed_threadEvents_eq (p : Params) (initial : InitialMemory) (a0 a1 : Tid → ℝ)
    (hpre : Pre p initial a0 a1) (profile : MachineProfile) (t : Tid) :
    (fixedCandidate p profile initial a0 a1).threadEvents (coord t) =
      (fixedForwardData p hpre.noWrap a0 a1 t).threadEvents := by
  change (runF p profile t (fixedOracle a0 a1 t) (fixedSteps t)).events =
    (fixedForwardData p hpre.noWrap a0 a1 t).threadEvents
  exact (fixed_forward_run p initial a0 a1 hpre profile t).2

end Cutlass.Bug0007CtaReduce
