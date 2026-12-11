import cutlass.Bug0050SparseSplitK.StepRules

namespace Cutlass.Bug0050SparseSplitK
open PTX.Model
set_option maxHeartbeats 400000

local macro "reg_step" : tactic =>
  `(tactic| (simp only [MachineState.write, MachineState.advance, MachineState.emitMemory,
    put_self, put_ne, ne_eq, Nat.reduceEqDiff, not_false_eq_true]; try rfl))

/-! ### Bitvector Offset Lemmas -/

def eIndex (eShift : Word32) (k : Tid) : Nat :=
  ((BitVec.ofNat 32 k.val * 16#32) >>> eShift.toNat).toNat

theorem eIndex_fixed (k : Tid) : eIndex 4#32 k = k.val := by fin_cases k <;> decide
theorem eIndex_buggy (k : Tid) : eIndex 1#32 k = 8 * k.val := by fin_cases k <;> decide
theorem eIndex_lt16_fixed (k : Tid) : eIndex 4#32 k < 16 := by rw [eIndex_fixed]; omega
theorem eIndex_lt16_buggy (k : Tid) : eIndex 1#32 k < 16 := by rw [eIndex_buggy]; omega

private theorem wide_mul4_add (base idx : Nat) (hidx : idx < 2^30) (hnoWrap : base + 4 * idx < 2^64) :
    BitVec.ofNat 64 base +
      (BitVec.ofNat 32 idx).zeroExtend 64 * (4#32 : Word32).zeroExtend 64 =
      BitVec.ofNat 64 (base + 4 * idx) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega : base < 2^64),
      Nat.mod_eq_of_lt (by omega : idx < 2^32),
      Nat.mod_eq_of_lt (by omega : idx < 2^64),
      Nat.mod_eq_of_lt (by omega : 4 < 2^32),
      Nat.mod_eq_of_lt (by omega : 4 < 2^64),
      Nat.mod_eq_of_lt (by omega : idx * 4 < 2^64),
      Nat.mod_eq_of_lt (by omega : base + idx * 4 < 2^64),
      Nat.mod_eq_of_lt (by omega : base + 4 * idx < 2^64)]
  omega

private theorem wide_mul4_eq (x : Word32) (hx : x.toNat < 2^30) :
    x.zeroExtend 64 * (4#32 : Word32).zeroExtend 64 = BitVec.ofNat 64 (4 * x.toNat) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_mul, BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega : x.toNat < 2^64),
      Nat.mod_eq_of_lt (by omega : 4 < 2^32),
      Nat.mod_eq_of_lt (by omega : 4 < 2^64),
      Nat.mod_eq_of_lt (by omega : x.toNat * 4 < 2^64),
      Nat.mod_eq_of_lt (by omega : 4 * x.toNat < 2^64)]
  omega

private theorem add_ofNat64 (base off : Nat) (h : base + off < 2^64) :
    BitVec.ofNat 64 base + BitVec.ofNat 64 off = BitVec.ofNat 64 (base + off) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega : base < 2^64),
      Nat.mod_eq_of_lt (by omega : off < 2^64),
      Nat.mod_eq_of_lt (by omega : base + off < 2^64)]

private theorem shl1_tid (k : Tid) : (BitVec.ofNat 32 k.val) <<< 1 = BitVec.ofNat 32 (2 * k.val) := by
  fin_cases k <;> decide

private theorem shl2_tid (k : Tid) : (BitVec.ofNat 32 k.val) <<< 2 = BitVec.ofNat 32 (4 * k.val) := by
  fin_cases k <;> decide

private theorem add_sel0 (k : Tid) (m : Word32) :
    BitVec.ofNat 32 (4 * k.val) + (m &&& 3#32) = BitVec.ofNat 32 (4 * k.val + (sel0 m).val) := by
  apply BitVec.eq_of_toNat_eq
  have hs := (sel0 m).isLt; have hk := k.isLt
  change (BitVec.ofNat 32 (4 * k.val) + (m &&& 3#32)).toNat = (BitVec.ofNat 32 (4 * k.val + (m &&& 3#32).toNat)).toNat
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega : 4 * k.val < 2^32)]

private theorem add_sel1 (k : Tid) (m : Word32) :
    BitVec.ofNat 32 (4 * k.val) + ((m >>> 2) &&& 3#32) = BitVec.ofNat 32 (4 * k.val + (sel1 m).val) := by
  apply BitVec.eq_of_toNat_eq
  have hs := (sel1 m).isLt; have hk := k.isLt
  change (BitVec.ofNat 32 (4 * k.val) + ((m >>> 2) &&& 3#32)).toNat =
    (BitVec.ofNat 32 (4 * k.val + ((m >>> 2) &&& 3#32).toNat)).toNat
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega : 4 * k.val < 2^32)]

private theorem partial_comm (a0 a1 b0 b1 : Word32) :
    b1 * a1 + b0 * a0 = a0 * b0 + a1 * b1 := by
  rw [BitVec.mul_comm b1 a1, BitVec.mul_comm b0 a0, BitVec.add_comm]

/-! ### `runFrom` Helper for Compositional Phased Traces -/

noncomputable def runFrom (P : List Instruction) (k : Tid) (profile : MachineProfile)
    (p : Params) (O : Oracle) (s : MachineState) : Nat → MachineState
  | 0 => s
  | n + 1 => MachineState.tick P geometry (coord k) profile (memory p) O (runFrom P k profile p O s n)

theorem run_eq_runFrom (P : List Instruction) (k : Tid) (profile : MachineProfile)
    (p : Params) (O : Oracle) (n : Nat) :
    MachineState.run P geometry (coord k) profile (memory p) O n =
      runFrom P k profile p O (MachineState.initial geometry (coord k)) n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [MachineState.run, runFrom, ih]

theorem runFrom_add (P : List Instruction) (k : Tid) (profile : MachineProfile)
    (p : Params) (O : Oracle) (s : MachineState) (a b : Nat) :
    runFrom P k profile p O s (a + b) = runFrom P k profile p O (runFrom P k profile p O s a) b := by
  induction b with
  | zero => simp [runFrom]
  | succ b ih => exact congrArg (MachineState.tick P geometry (coord k) profile (memory p) O) ih

/-! ### Thread Event Sequence Definition -/

def threadEvents (p : Params) (eShift : Word32) (k : Tid)
    (heIdx : eIndex eShift k < 16)
    (noWrap : ∀ b : Buffer, p.base b + b.bytes ≤ 2^64)
    (m a0 a1 b0 b1 oldC : Word32) : List (Event SymbolicByte) :=
  [ startEvent k
  , param64Event p k ⟨0, by decide⟩
  , param64Event p k ⟨1, by decide⟩
  , param64Event p k ⟨2, by decide⟩
  , param64Event p k ⟨3, by decide⟩
  , param32Event p k
  , loadGlobalU32Event p k .inE (eIndex eShift k)
      (by have := noWrap .inE; simp [Buffer.bytes] at *; omega) 14 m
  , loadGlobalU32Event p k .inA (2 * k.val)
      (by have := noWrap .inA; simp [Buffer.bytes] at *; omega) 21 a0
  , loadGlobalU32Event p k .inA (2 * k.val + 1)
      (by have := noWrap .inA; simp [Buffer.bytes] at *; omega) 22 a1
  , loadGlobalU32Event p k .inB (4 * k.val + (sel0 m).val)
      (by have := noWrap .inB; have := (sel0 m).isLt; simp [Buffer.bytes] at *; omega) 27 b0
  , loadGlobalU32Event p k .inB (4 * k.val + (sel1 m).val)
      (by have := noWrap .inB; have := (sel1 m).isLt; simp [Buffer.bytes] at *; omega) 31 b1
  , atomicCEvent p k (by have := noWrap .outC; simp [Buffer.bytes] at *; omega) oldC (a0 * b0 + a1 * b1)
  , exitEvent k ]

/-! ### Phase 1a: Steps 0 → 5 (Parameter loads) & Phase 1b: Steps 5 → 13 (`E` address computation) -/

private theorem phase1a_run (eShift : Word32) (p : Params)
    (profile : MachineProfile) (k : Tid) (O : Oracle) :
    let s5 := MachineState.run (sparseProgram eShift) geometry (coord k) profile (memory p) O 5
    s5.status = .running ∧ s5.pc = 5 ∧ s5.instruction = 6 ∧ s5.query = 0 ∧
    s5.registers 24 = some (.bits 64 (BitVec.ofNat 64 (p.base .inA))) ∧
    s5.registers 25 = some (.bits 64 (BitVec.ofNat 64 (p.base .inB))) ∧
    s5.registers 26 = some (.bits 64 (BitVec.ofNat 64 (p.base .inE))) ∧
    s5.registers 23 = some (.bits 64 (BitVec.ofNat 64 (p.base .outC))) ∧
    s5.registers 5 = some (.bits 32 (BitVec.ofNat 32 p.gemmKSize)) ∧
    s5.events =
      [ startEvent k, param64Event p k ⟨0, by decide⟩, param64Event p k ⟨1, by decide⟩,
        param64Event p k ⟨2, by decide⟩, param64Event p k ⟨3, by decide⟩, param32Event p k ] := by
  let P := sparseProgram eShift
  let T := MachineState.tick P geometry (coord k) profile (memory p) O
  have h0 : MachineState.run P geometry (coord k) profile (memory p) O 0 =
      MachineState.initial geometry (coord k) := rfl
  have h1 := (congrArg T h0).trans (step_param64 P p profile k O _ ⟨0, by decide⟩ 24 rfl rfl)
  have h2 := (congrArg T h1).trans (step_param64 P p profile k O _ ⟨1, by decide⟩ 25 rfl rfl)
  have h3 := (congrArg T h2).trans (step_param64 P p profile k O _ ⟨2, by decide⟩ 26 rfl rfl)
  have h4 := (congrArg T h3).trans (step_param64 P p profile k O _ ⟨3, by decide⟩ 23 rfl rfl)
  have h5 := (congrArg T h4).trans (step_param32 P p profile k O _ 5 rfl rfl)
  dsimp only
  rw [show MachineState.run P geometry (coord k) profile (memory p) O 5 = _ from h5]
  refine ⟨rfl, rfl, rfl, rfl, by reg_step, by reg_step, by reg_step, by reg_step, by reg_step, ?_⟩
  simp [MachineState.write, MachineState.advance, MachineState.emitMemory, MachineState.initial,
    startEvent, param64Event, param32Event, thread]

private theorem phase1b_run (eShift : Word32) (hShift : eShift.toNat ≤ 32)
    (p : Params) (hK : p.gemmKSize = 16)
    (noWrap : ∀ b : Buffer, p.base b + b.bytes ≤ 2^64)
    (profile : MachineProfile) (k : Tid) (heIdx : eIndex eShift k < 16) (O : Oracle)
    (s : MachineState)
    (hs : s.status = .running) (hpc : s.pc = 5) (hinst : s.instruction = 6) (hq : s.query = 0)
    (hr24 : s.registers 24 = some (.bits 64 (BitVec.ofNat 64 (p.base .inA))))
    (hr25 : s.registers 25 = some (.bits 64 (BitVec.ofNat 64 (p.base .inB))))
    (hr26 : s.registers 26 = some (.bits 64 (BitVec.ofNat 64 (p.base .inE))))
    (hr23 : s.registers 23 = some (.bits 64 (BitVec.ofNat 64 (p.base .outC))))
    (hr5  : s.registers 5  = some (.bits 32 (BitVec.ofNat 32 p.gemmKSize))) :
    let s13 := runFrom (sparseProgram eShift) k profile p O s 8
    s13.status = .running ∧ s13.pc = 13 ∧ s13.instruction = 14 ∧ s13.query = 0 ∧
    s13.registers 27 = some (.bits 64 (BitVec.ofNat 64 (p.base .inB))) ∧
    s13.registers 28 = some (.bits 64 (BitVec.ofNat 64 (p.base .inA))) ∧
    s13.registers 23 = some (.bits 64 (BitVec.ofNat 64 (p.base .outC))) ∧
    s13.registers 6 = some (.bits 32 (BitVec.ofNat 32 k.val)) ∧
    s13.registers 31 = some (.bits 64 (BitVec.ofNat 64 (p.base .inE + 4 * eIndex eShift k))) ∧
    s13.events = s.events := by
  let P := sparseProgram eShift
  let T := MachineState.tick P geometry (coord k) profile (memory p) O
  have hnwE : p.base .inE + 64 ≤ 2^64 := noWrap .inE
  have h0 : runFrom P k profile p O s 0 = s := rfl
  have h1 := (congrArg T h0).trans (step_cvta_global P p profile k O s 27 25 _ hs (by rw [hpc]; rfl) hr25)
  have h2 := (congrArg T h1).trans (step_cvta_global P p profile k O _ 28 24 _
    (by simp [MachineState.write, MachineState.advance, hs])
    (by simp [MachineState.write, MachineState.advance, hpc]; rfl) (by reg_step; exact hr24))
  have h3 := (congrArg T h2).trans (step_cvta_global P p profile k O _ 29 26 _
    (by simp [MachineState.write, MachineState.advance, hs])
    (by simp [MachineState.write, MachineState.advance, hpc]; rfl) (by reg_step; exact hr26))
  have h4 := (congrArg T h3).trans (step_mov_ctaidZ P p profile k O _ 6
    (by simp [MachineState.write, MachineState.advance, hs])
    (by simp [MachineState.write, MachineState.advance, hpc]; rfl))
  have h5 := (congrArg T h4).trans (step_mul_lo_s32 P p profile k O _ 7 6 5 _ _
    (by simp [MachineState.write, MachineState.advance, hs])
    (by simp [MachineState.write, MachineState.advance, hpc]; rfl)
    (by reg_step) (by reg_step; exact hr5))
  have h6 := (congrArg T h5).trans (step_shr_u32_imm P p profile k O _ 8 7 _ eShift hShift
    (by simp [MachineState.write, MachineState.advance, hs])
    (by simp [MachineState.write, MachineState.advance, hpc]; rfl) (by reg_step))
  have h7 := (congrArg T h6).trans (step_mul_wide_u32_imm P p profile k O _ 30 8 _ 4#32
    (by simp [MachineState.write, MachineState.advance, hs])
    (by simp [MachineState.write, MachineState.advance, hpc]; rfl) (by reg_step))
  have h8 := (congrArg T h7).trans (step_add_s64 P p profile k O _ 31 29 30 _ _
    (by simp [MachineState.write, MachineState.advance, hs])
    (by simp [MachineState.write, MachineState.advance, hpc]; rfl)
    (by reg_step) (by reg_step))
  have hr31 : BitVec.ofNat 64 (p.base .inE) +
      ((BitVec.ofNat 32 k.val * BitVec.ofNat 32 p.gemmKSize) >>> eShift.toNat).zeroExtend 64 *
        (4#32 : Word32).zeroExtend 64 =
      BitVec.ofNat 64 (p.base .inE + 4 * eIndex eShift k) := by
    rw [hK]
    change BitVec.ofNat 64 (p.base .inE) +
      ((BitVec.ofNat 32 k.val * 16#32) >>> eShift.toNat).zeroExtend 64 * (4#32 : Word32).zeroExtend 64 = _
    rw [wide_mul4_eq _ (by change eIndex eShift k < 2^30; omega)]
    exact add_ofNat64 (p.base .inE) (4 * eIndex eShift k) (by omega)
  dsimp only
  rw [show runFrom P k profile p O s 8 = _ from h8]
  refine ⟨by simp [MachineState.write, MachineState.advance, hs],
    by simp [MachineState.write, MachineState.advance, hpc],
    by simp [MachineState.write, MachineState.advance, hinst],
    by simp [MachineState.write, MachineState.advance, hq],
    by reg_step, by reg_step, by reg_step; exact hr23, by reg_step, ?_,
    by simp [MachineState.write, MachineState.advance]⟩
  reg_step; exact congrArg (fun x => some (Scalar.bits 64 x)) hr31

private theorem phase1_run (eShift : Word32) (hShift : eShift.toNat ≤ 32)
    (p : Params) (hK : p.gemmKSize = 16)
    (noWrap : ∀ b : Buffer, p.base b + b.bytes ≤ 2^64)
    (profile : MachineProfile) (k : Tid) (heIdx : eIndex eShift k < 16) (O : Oracle) :
    let s13 := MachineState.run (sparseProgram eShift) geometry (coord k) profile (memory p) O 13
    s13.status = .running ∧ s13.pc = 13 ∧ s13.instruction = 14 ∧ s13.query = 0 ∧
    s13.registers 27 = some (.bits 64 (BitVec.ofNat 64 (p.base .inB))) ∧
    s13.registers 28 = some (.bits 64 (BitVec.ofNat 64 (p.base .inA))) ∧
    s13.registers 23 = some (.bits 64 (BitVec.ofNat 64 (p.base .outC))) ∧
    s13.registers 6 = some (.bits 32 (BitVec.ofNat 32 k.val)) ∧
    s13.registers 31 = some (.bits 64 (BitVec.ofNat 64 (p.base .inE + 4 * eIndex eShift k))) ∧
    s13.events =
      [ startEvent k, param64Event p k ⟨0, by decide⟩, param64Event p k ⟨1, by decide⟩,
        param64Event p k ⟨2, by decide⟩, param64Event p k ⟨3, by decide⟩, param32Event p k ] := by
  obtain ⟨hs5, hpc5, hi5, hq5, h24, h25, h26, h23, h5, hev5⟩ := phase1a_run eShift p profile k O
  have h13eq : MachineState.run (sparseProgram eShift) geometry (coord k) profile (memory p) O 13 =
      runFrom (sparseProgram eShift) k profile p O
        (MachineState.run (sparseProgram eShift) geometry (coord k) profile (memory p) O 5) 8 := by
    rw [run_eq_runFrom, show (13 : Nat) = 5 + 8 from rfl, runFrom_add, ← run_eq_runFrom]
  have hb := phase1b_run eShift hShift p hK noWrap profile k heIdx O _ hs5 hpc5 hi5 hq5 h24 h25 h26 h23 h5
  dsimp only at hb ⊢
  rw [h13eq]
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10⟩ := hb
  exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10.trans hev5⟩

/-! ### Phase 2: Steps 14 → 20 (Selector decode + `A` address computation) -/

private theorem phase2_run (eShift : Word32) (p : Params)
    (noWrap : ∀ b : Buffer, p.base b + b.bytes ≤ 2^64)
    (profile : MachineProfile) (k : Tid) (O : Oracle) (s : MachineState) (m : Word32)
    (hs : s.status = .running) (hpc : s.pc = 14) (hinst : s.instruction = 15) (hq : s.query = 1)
    (hr27 : s.registers 27 = some (.bits 64 (BitVec.ofNat 64 (p.base .inB))))
    (hr28 : s.registers 28 = some (.bits 64 (BitVec.ofNat 64 (p.base .inA))))
    (hr23 : s.registers 23 = some (.bits 64 (BitVec.ofNat 64 (p.base .outC))))
    (hr6  : s.registers 6  = some (.bits 32 (BitVec.ofNat 32 k.val)))
    (hr9  : s.registers 9  = some (.bits 32 m)) :
    let s20 := runFrom (sparseProgram eShift) k profile p O s 6
    s20.status = .running ∧ s20.pc = 20 ∧ s20.instruction = 21 ∧ s20.query = 1 ∧
    s20.registers 27 = some (.bits 64 (BitVec.ofNat 64 (p.base .inB))) ∧
    s20.registers 23 = some (.bits 64 (BitVec.ofNat 64 (p.base .outC))) ∧
    s20.registers 6 = some (.bits 32 (BitVec.ofNat 32 k.val)) ∧
    s20.registers 10 = some (.bits 32 (m &&& 3#32)) ∧
    s20.registers 12 = some (.bits 32 ((m >>> 2) &&& 3#32)) ∧
    s20.registers 33 = some (.bits 64 (BitVec.ofNat 64 (p.base .inA + 4 * (2 * k.val)))) ∧
    s20.events = s.events := by
  let P := sparseProgram eShift
  let T := MachineState.tick P geometry (coord k) profile (memory p) O
  have hnwA : p.base .inA + 16 ≤ 2^64 := noWrap .inA
  have h0 : runFrom P k profile p O s 0 = s := rfl
  have h1 := (congrArg T h0).trans (step_and_b32_imm P p profile k O s 10 9 m 3#32 hs (by rw [hpc]; rfl) hr9)
  have h2 := (congrArg T h1).trans (step_shr_u32_imm P p profile k O _ 11 9 m 2#32 (by decide)
    (by simp [MachineState.write, MachineState.advance, hs])
    (by simp [MachineState.write, MachineState.advance, hpc]; rfl) (by reg_step; exact hr9))
  have h3 := (congrArg T h2).trans (step_and_b32_imm P p profile k O _ 12 11 _ 3#32
    (by simp [MachineState.write, MachineState.advance, hs])
    (by simp [MachineState.write, MachineState.advance, hpc]; rfl) (by reg_step))
  have h4 := (congrArg T h3).trans (step_shl_b32_imm P p profile k O _ 13 6 _ 1#32 (by decide)
    (by simp [MachineState.write, MachineState.advance, hs])
    (by simp [MachineState.write, MachineState.advance, hpc]; rfl) (by reg_step; exact hr6))
  have h5 := (congrArg T h4).trans (step_mul_wide_u32_imm P p profile k O _ 32 13 _ 4#32
    (by simp [MachineState.write, MachineState.advance, hs])
    (by simp [MachineState.write, MachineState.advance, hpc]; rfl) (by reg_step))
  have h6 := (congrArg T h5).trans (step_add_s64 P p profile k O _ 33 28 32 _ _
    (by simp [MachineState.write, MachineState.advance, hs])
    (by simp [MachineState.write, MachineState.advance, hpc]; rfl)
    (by reg_step; exact hr28) (by reg_step))
  have hr33 : BitVec.ofNat 64 (p.base .inA) +
      ((BitVec.ofNat 32 k.val) <<< 1).zeroExtend 64 * (4#32 : Word32).zeroExtend 64 =
      BitVec.ofNat 64 (p.base .inA + 4 * (2 * k.val)) := by
    rw [shl1_tid k]
    exact wide_mul4_add (p.base .inA) (2 * k.val) (by omega) (by omega)
  dsimp only
  rw [show runFrom P k profile p O s 6 = _ from h6]
  refine ⟨by simp [MachineState.write, MachineState.advance, hs],
    by simp [MachineState.write, MachineState.advance, hpc],
    by simp [MachineState.write, MachineState.advance, hinst],
    by simp [MachineState.write, MachineState.advance, hq],
    by reg_step; exact hr27, by reg_step; exact hr23, by reg_step; exact hr6,
    by reg_step, by reg_step, ?_, by simp [MachineState.write, MachineState.advance]⟩
  reg_step; exact congrArg (fun x => some (Scalar.bits 64 x)) hr33

/-! ### Phase 3: Steps 22 → 26 (`B[4k + sel0]` address computation) -/

private theorem phase3_run (eShift : Word32) (p : Params)
    (noWrap : ∀ b : Buffer, p.base b + b.bytes ≤ 2^64)
    (profile : MachineProfile) (k : Tid) (O : Oracle) (s : MachineState) (m a0 a1 : Word32)
    (hs : s.status = .running) (hpc : s.pc = 22) (hinst : s.instruction = 23) (hq : s.query = 3)
    (hr27 : s.registers 27 = some (.bits 64 (BitVec.ofNat 64 (p.base .inB))))
    (hr23 : s.registers 23 = some (.bits 64 (BitVec.ofNat 64 (p.base .outC))))
    (hr6  : s.registers 6  = some (.bits 32 (BitVec.ofNat 32 k.val)))
    (hr10 : s.registers 10 = some (.bits 32 (m &&& 3#32)))
    (hr12 : s.registers 12 = some (.bits 32 ((m >>> 2) &&& 3#32)))
    (hr14 : s.registers 14 = some (.bits 32 a0))
    (hr15 : s.registers 15 = some (.bits 32 a1)) :
    let s26 := runFrom (sparseProgram eShift) k profile p O s 4
    s26.status = .running ∧ s26.pc = 26 ∧ s26.instruction = 27 ∧ s26.query = 3 ∧
    s26.registers 27 = some (.bits 64 (BitVec.ofNat 64 (p.base .inB))) ∧
    s26.registers 23 = some (.bits 64 (BitVec.ofNat 64 (p.base .outC))) ∧
    s26.registers 1 = some (.bits 32 (BitVec.ofNat 32 (4 * k.val))) ∧
    s26.registers 12 = some (.bits 32 ((m >>> 2) &&& 3#32)) ∧
    s26.registers 14 = some (.bits 32 a0) ∧
    s26.registers 15 = some (.bits 32 a1) ∧
    s26.registers 35 = some (.bits 64 (BitVec.ofNat 64 (p.base .inB + 4 * (4 * k.val + (sel0 m).val)))) ∧
    s26.events = s.events := by
  let P := sparseProgram eShift
  let T := MachineState.tick P geometry (coord k) profile (memory p) O
  have hnwB : p.base .inB + 32 ≤ 2^64 := noWrap .inB
  have h0 : runFrom P k profile p O s 0 = s := rfl
  have h1 := (congrArg T h0).trans (step_shl_b32_imm P p profile k O s 1 6 _ 2#32 (by decide) hs (by rw [hpc]; rfl) hr6)
  have h2 := (congrArg T h1).trans (step_add_s32 P p profile k O _ 16 1 10 _ _
    (by simp [MachineState.write, MachineState.advance, hs])
    (by simp [MachineState.write, MachineState.advance, hpc]; rfl)
    (by reg_step) (by reg_step; exact hr10))
  have h3 := (congrArg T h2).trans (step_mul_wide_u32_imm P p profile k O _ 34 16 _ 4#32
    (by simp [MachineState.write, MachineState.advance, hs])
    (by simp [MachineState.write, MachineState.advance, hpc]; rfl) (by reg_step))
  have h4 := (congrArg T h3).trans (step_add_s64 P p profile k O _ 35 27 34 _ _
    (by simp [MachineState.write, MachineState.advance, hs])
    (by simp [MachineState.write, MachineState.advance, hpc]; rfl)
    (by reg_step; exact hr27) (by reg_step))
  have hr35 : BitVec.ofNat 64 (p.base .inB) +
      ((BitVec.ofNat 32 k.val) <<< 2 + (m &&& 3#32)).zeroExtend 64 * (4#32 : Word32).zeroExtend 64 =
      BitVec.ofNat 64 (p.base .inB + 4 * (4 * k.val + (sel0 m).val)) := by
    rw [shl2_tid k, add_sel0 k m]
    have := (sel0 m).isLt
    exact wide_mul4_add (p.base .inB) (4 * k.val + (sel0 m).val) (by omega) (by omega)
  dsimp only
  rw [show runFrom P k profile p O s 4 = _ from h4]
  refine ⟨by simp [MachineState.write, MachineState.advance, hs],
    by simp [MachineState.write, MachineState.advance, hpc],
    by simp [MachineState.write, MachineState.advance, hinst],
    by simp [MachineState.write, MachineState.advance, hq],
    by reg_step; exact hr27, by reg_step; exact hr23,
    by reg_step; exact congrArg (fun x => some (Scalar.bits 32 x)) (shl2_tid k),
    by reg_step; exact hr12, by reg_step; exact hr14, by reg_step; exact hr15,
    ?_, by simp [MachineState.write, MachineState.advance]⟩
  reg_step; exact congrArg (fun x => some (Scalar.bits 64 x)) hr35

/-! ### Phase 4: Steps 27 → 30 (`B[4k + sel1]` address computation) -/

private theorem phase4_run (eShift : Word32) (p : Params)
    (noWrap : ∀ b : Buffer, p.base b + b.bytes ≤ 2^64)
    (profile : MachineProfile) (k : Tid) (O : Oracle) (s : MachineState) (m a0 a1 b0 : Word32)
    (hs : s.status = .running) (hpc : s.pc = 27) (hinst : s.instruction = 28) (hq : s.query = 4)
    (hr27 : s.registers 27 = some (.bits 64 (BitVec.ofNat 64 (p.base .inB))))
    (hr23 : s.registers 23 = some (.bits 64 (BitVec.ofNat 64 (p.base .outC))))
    (hr1  : s.registers 1  = some (.bits 32 (BitVec.ofNat 32 (4 * k.val))))
    (hr12 : s.registers 12 = some (.bits 32 ((m >>> 2) &&& 3#32)))
    (hr14 : s.registers 14 = some (.bits 32 a0))
    (hr15 : s.registers 15 = some (.bits 32 a1))
    (hr17 : s.registers 17 = some (.bits 32 b0)) :
    let s30 := runFrom (sparseProgram eShift) k profile p O s 3
    s30.status = .running ∧ s30.pc = 30 ∧ s30.instruction = 31 ∧ s30.query = 4 ∧
    s30.registers 23 = some (.bits 64 (BitVec.ofNat 64 (p.base .outC))) ∧
    s30.registers 14 = some (.bits 32 a0) ∧
    s30.registers 15 = some (.bits 32 a1) ∧
    s30.registers 17 = some (.bits 32 b0) ∧
    s30.registers 37 = some (.bits 64 (BitVec.ofNat 64 (p.base .inB + 4 * (4 * k.val + (sel1 m).val)))) ∧
    s30.events = s.events := by
  let P := sparseProgram eShift
  let T := MachineState.tick P geometry (coord k) profile (memory p) O
  have hnwB : p.base .inB + 32 ≤ 2^64 := noWrap .inB
  have h0 : runFrom P k profile p O s 0 = s := rfl
  have h1 := (congrArg T h0).trans (step_add_s32 P p profile k O s 18 1 12 _ _ hs (by rw [hpc]; rfl) hr1 hr12)
  have h2 := (congrArg T h1).trans (step_mul_wide_u32_imm P p profile k O _ 36 18 _ 4#32
    (by simp [MachineState.write, MachineState.advance, hs])
    (by simp [MachineState.write, MachineState.advance, hpc]; rfl) (by reg_step))
  have h3 := (congrArg T h2).trans (step_add_s64 P p profile k O _ 37 27 36 _ _
    (by simp [MachineState.write, MachineState.advance, hs])
    (by simp [MachineState.write, MachineState.advance, hpc]; rfl)
    (by reg_step; exact hr27) (by reg_step))
  have hr37 : BitVec.ofNat 64 (p.base .inB) +
      (BitVec.ofNat 32 (4 * k.val) + ((m >>> 2) &&& 3#32)).zeroExtend 64 * (4#32 : Word32).zeroExtend 64 =
      BitVec.ofNat 64 (p.base .inB + 4 * (4 * k.val + (sel1 m).val)) := by
    rw [add_sel1 k m]
    have := (sel1 m).isLt
    exact wide_mul4_add (p.base .inB) (4 * k.val + (sel1 m).val) (by omega) (by omega)
  dsimp only
  rw [show runFrom P k profile p O s 3 = _ from h3]
  refine ⟨by simp [MachineState.write, MachineState.advance, hs],
    by simp [MachineState.write, MachineState.advance, hpc],
    by simp [MachineState.write, MachineState.advance, hinst],
    by simp [MachineState.write, MachineState.advance, hq],
    by reg_step; exact hr23, by reg_step; exact hr14, by reg_step; exact hr15, by reg_step; exact hr17,
    ?_, by simp [MachineState.write, MachineState.advance]⟩
  reg_step; exact congrArg (fun x => some (Scalar.bits 64 x)) hr37

/-! ### Phase 5: Steps 31 → 34 (`mul` + `mad` + `cvta C`) -/

private theorem phase5_run (eShift : Word32) (p : Params)
    (profile : MachineProfile) (k : Tid) (O : Oracle) (s : MachineState) (a0 a1 b0 b1 : Word32)
    (hs : s.status = .running) (hpc : s.pc = 31) (hinst : s.instruction = 32) (hq : s.query = 5)
    (hr23 : s.registers 23 = some (.bits 64 (BitVec.ofNat 64 (p.base .outC))))
    (hr14 : s.registers 14 = some (.bits 32 a0))
    (hr15 : s.registers 15 = some (.bits 32 a1))
    (hr17 : s.registers 17 = some (.bits 32 b0))
    (hr19 : s.registers 19 = some (.bits 32 b1)) :
    let s34 := runFrom (sparseProgram eShift) k profile p O s 3
    s34.status = .running ∧ s34.pc = 34 ∧ s34.instruction = 35 ∧ s34.query = 5 ∧
    s34.registers 22 = some (.bits 64 (BitVec.ofNat 64 (p.base .outC))) ∧
    s34.registers 4 = some (.bits 32 (a0 * b0 + a1 * b1)) ∧
    s34.events = s.events := by
  let P := sparseProgram eShift
  let T := MachineState.tick P geometry (coord k) profile (memory p) O
  have h0 : runFrom P k profile p O s 0 = s := rfl
  have h1 := (congrArg T h0).trans (step_mul_lo_s32 P p profile k O s 20 17 14 b0 a0 hs (by rw [hpc]; rfl) hr17 hr14)
  have h2 := (congrArg T h1).trans (step_mad_lo_s32 P p profile k O _ 4 19 15 20 b1 a1 (b0 * a0)
    (by simp [MachineState.write, MachineState.advance, hs])
    (by simp [MachineState.write, MachineState.advance, hpc]; rfl)
    (by reg_step; exact hr19) (by reg_step; exact hr15) (by reg_step))
  have h3 := (congrArg T h2).trans (step_cvta_global P p profile k O _ 22 23 _
    (by simp [MachineState.write, MachineState.advance, hs])
    (by simp [MachineState.write, MachineState.advance, hpc]; rfl) (by reg_step; exact hr23))
  dsimp only
  rw [show runFrom P k profile p O s 3 = _ from h3]
  refine ⟨by simp [MachineState.write, MachineState.advance, hs],
    by simp [MachineState.write, MachineState.advance, hpc],
    by simp [MachineState.write, MachineState.advance, hinst],
    by simp [MachineState.write, MachineState.advance, hq],
    by reg_step,
    by reg_step; rw [partial_comm],
    by simp [MachineState.write, MachineState.advance]⟩

/-! ### Forward 36-Step Execution -/

theorem sparse_run_forward (eShift : Word32) (hShift : eShift.toNat ≤ 32)
    (p : Params) (hK : p.gemmKSize = 16)
    (noWrap : ∀ b : Buffer, p.base b + b.bytes ≤ 2^64)
    (aligned : ∀ b : Buffer, p.base b % 4 = 0)
    (disjoint : ∀ b1 b2 : Buffer, b1 ≠ b2 →
      p.base b1 + b1.bytes ≤ p.base b2 ∨ p.base b2 + b2.bytes ≤ p.base b1)
    (profile : MachineProfile) (k : Tid) (heIdx : eIndex eShift k < 16)
    (O : Oracle) (m a0 a1 b0 b1 oldC : Word32)
    (hO0 : O 0 = .scalar (.bits 32 m))
    (hO1 : O 1 = .scalar (.bits 32 a0))
    (hO2 : O 2 = .scalar (.bits 32 a1))
    (hO3 : O 3 = .scalar (.bits 32 b0))
    (hO4 : O 4 = .scalar (.bits 32 b1))
    (hO5 : O 5 = .scalar (.bits 32 oldC)) :
    let sf := MachineState.run (sparseProgram eShift) geometry (coord k) profile (memory p) O 36
    sf.status = .exited ∧
    sf.events = threadEvents p eShift k heIdx noWrap m a0 a1 b0 b1 oldC := by
  let P := sparseProgram eShift
  let R := MachineState.run P geometry (coord k) profile (memory p) O
  have hp1 := phase1_run eShift hShift p hK noWrap profile k heIdx O
  obtain ⟨hs13, hpc13, hi13, hq13, h27_13, h28_13, h23_13, h6_13, h31_13, hev13⟩ := hp1
  change (R 13).status = .running at hs13
  change (R 13).pc = 13 at hpc13
  change (R 13).instruction = 14 at hi13
  change (R 13).query = 0 at hq13
  change (R 13).events = _ at hev13
  have h14 := step_global_load_u32_forward P p profile k O (R 13) .inE (eIndex eShift k) 0 9 31 m
    (by simp [Buffer.bytes]; omega) (by decide) noWrap aligned disjoint hs13 (by rw [hpc13]; rfl) h31_13 (by rw [hq13]; exact hO0)
  change R 14 = _ at h14
  have h20eq : R 20 = runFrom P k profile p O (R 14) 6 := by
    dsimp only [R]; rw [run_eq_runFrom, show (20 : Nat) = 14 + 6 from rfl, runFrom_add, ← run_eq_runFrom]
  have hp2 := phase2_run eShift p noWrap profile k O (R 14) m
    (by rw [h14]; simp [MachineState.write, MachineState.advance, MachineState.emitMemory, hs13])
    (by rw [h14]; simp [MachineState.write, MachineState.advance, MachineState.emitMemory, hpc13])
    (by rw [h14]; simp [MachineState.write, MachineState.advance, MachineState.emitMemory, hi13])
    (by rw [h14]; simp [MachineState.write, MachineState.advance, MachineState.emitMemory, hq13])
    (by rw [h14]; reg_step; exact h27_13) (by rw [h14]; reg_step; exact h28_13)
    (by rw [h14]; reg_step; exact h23_13) (by rw [h14]; reg_step; exact h6_13)
    (by rw [h14]; reg_step)
  rw [← h20eq] at hp2
  obtain ⟨hs20, hpc20, hi20, hq20, h27_20, h23_20, h6_20, h10_20, h12_20, h33_20, hev20⟩ := hp2
  have h21 := step_global_load_u32_forward P p profile k O (R 20) .inA (2 * k.val) 0 14 33 a0
    (by simp [Buffer.bytes]; omega) (by decide) noWrap aligned disjoint hs20 (by rw [hpc20]; rfl) h33_20 (by rw [hq20]; exact hO1)
  change R 21 = _ at h21
  have h22 := step_global_load_u32_forward P p profile k O (R 21) .inA (2 * k.val) 1 15 33 a1
    (by simp [Buffer.bytes]; omega) (by decide) noWrap aligned disjoint
    (by rw [h21]; simp [MachineState.write, MachineState.advance, MachineState.emitMemory, hs20])
    (by rw [h21]; simp [MachineState.write, MachineState.advance, MachineState.emitMemory, hpc20]; rfl)
    (by rw [h21]; reg_step; exact h33_20)
    (by rw [h21]; simp [MachineState.write, MachineState.advance, MachineState.emitMemory, hq20]; exact hO2)
  change R 22 = _ at h22
  have h26eq : R 26 = runFrom P k profile p O (R 22) 4 := by
    dsimp only [R]; rw [run_eq_runFrom, show (26 : Nat) = 22 + 4 from rfl, runFrom_add, ← run_eq_runFrom]
  have hp3 := phase3_run eShift p noWrap profile k O (R 22) m a0 a1
    (by rw [h22, h21]; simp [MachineState.write, MachineState.advance, MachineState.emitMemory, hs20])
    (by rw [h22, h21]; simp [MachineState.write, MachineState.advance, MachineState.emitMemory, hpc20])
    (by rw [h22, h21]; simp [MachineState.write, MachineState.advance, MachineState.emitMemory, hi20])
    (by rw [h22, h21]; simp [MachineState.write, MachineState.advance, MachineState.emitMemory, hq20])
    (by rw [h22, h21]; reg_step; exact h27_20) (by rw [h22, h21]; reg_step; exact h23_20)
    (by rw [h22, h21]; reg_step; exact h6_20) (by rw [h22, h21]; reg_step; exact h10_20)
    (by rw [h22, h21]; reg_step; exact h12_20) (by rw [h22, h21]; reg_step) (by rw [h22]; reg_step)
  rw [← h26eq] at hp3
  obtain ⟨hs26, hpc26, hi26, hq26, h27_26, h23_26, h1_26, h12_26, h14_26, h15_26, h35_26, hev26⟩ := hp3
  have h27 := step_global_load_u32_forward P p profile k O (R 26) .inB (4 * k.val + (sel0 m).val) 0 17 35 b0
    (by have := (sel0 m).isLt; simp [Buffer.bytes]; omega) (by decide) noWrap aligned disjoint
    hs26 (by rw [hpc26]; rfl) h35_26 (by rw [hq26]; exact hO3)
  change R 27 = _ at h27
  have h30eq : R 30 = runFrom P k profile p O (R 27) 3 := by
    dsimp only [R]; rw [run_eq_runFrom, show (30 : Nat) = 27 + 3 from rfl, runFrom_add, ← run_eq_runFrom]
  have hp4 := phase4_run eShift p noWrap profile k O (R 27) m a0 a1 b0
    (by rw [h27]; simp [MachineState.write, MachineState.advance, MachineState.emitMemory, hs26])
    (by rw [h27]; simp [MachineState.write, MachineState.advance, MachineState.emitMemory, hpc26])
    (by rw [h27]; simp [MachineState.write, MachineState.advance, MachineState.emitMemory, hi26])
    (by rw [h27]; simp [MachineState.write, MachineState.advance, MachineState.emitMemory, hq26])
    (by rw [h27]; reg_step; exact h27_26) (by rw [h27]; reg_step; exact h23_26)
    (by rw [h27]; reg_step; exact h1_26) (by rw [h27]; reg_step; exact h12_26)
    (by rw [h27]; reg_step; exact h14_26) (by rw [h27]; reg_step; exact h15_26) (by rw [h27]; reg_step)
  rw [← h30eq] at hp4
  obtain ⟨hs30, hpc30, hi30, hq30, h23_30, h14_30, h15_30, h17_30, h37_30, hev30⟩ := hp4
  have h31 := step_global_load_u32_forward P p profile k O (R 30) .inB (4 * k.val + (sel1 m).val) 0 19 37 b1
    (by have := (sel1 m).isLt; simp [Buffer.bytes]; omega) (by decide) noWrap aligned disjoint
    hs30 (by rw [hpc30]; rfl) h37_30 (by rw [hq30]; exact hO4)
  change R 31 = _ at h31
  have h34eq : R 34 = runFrom P k profile p O (R 31) 3 := by
    dsimp only [R]; rw [run_eq_runFrom, show (34 : Nat) = 31 + 3 from rfl, runFrom_add, ← run_eq_runFrom]
  have hp5 := phase5_run eShift p profile k O (R 31) a0 a1 b0 b1
    (by rw [h31]; simp [MachineState.write, MachineState.advance, MachineState.emitMemory, hs30])
    (by rw [h31]; simp [MachineState.write, MachineState.advance, MachineState.emitMemory, hpc30])
    (by rw [h31]; simp [MachineState.write, MachineState.advance, MachineState.emitMemory, hi30])
    (by rw [h31]; simp [MachineState.write, MachineState.advance, MachineState.emitMemory, hq30])
    (by rw [h31]; reg_step; exact h23_30) (by rw [h31]; reg_step; exact h14_30)
    (by rw [h31]; reg_step; exact h15_30) (by rw [h31]; reg_step; exact h17_30) (by rw [h31]; reg_step)
  rw [← h34eq] at hp5
  obtain ⟨hs34, hpc34, hi34, hq34, h22_34, h4_34, hev34⟩ := hp5
  have h35 := step_atomic_add_u32_forward P p profile k O (R 34) 3 22 4 oldC (a0 * b0 + a1 * b1)
    noWrap aligned disjoint hs34 (by rw [hpc34]; rfl) h22_34 h4_34 (by rw [hq34]; exact hO5)
  change R 35 = _ at h35
  have h36 := step_exit P p profile k O (R 35)
    (by rw [h35]; simp [MachineState.write, MachineState.advance, MachineState.emitMemory, hs34])
    (by rw [h35]; simp [MachineState.write, MachineState.advance, MachineState.emitMemory, hpc34]; rfl)
  change R 36 = _ at h36
  dsimp only
  refine ⟨by change (R 36).status = .exited; rw [h36], ?_⟩
  change (R 36).events = _
  rw [h36, h35]
  simp only [MachineState.write, MachineState.advance, MachineState.emitMemory, hi34, hev34, h31,
    hi30, hev30, h27, hi26, hev26, h22, h21, hi20, hev20, h14, hi13, hev13,
    threadEvents, loadGlobalU32Event, atomicCEvent, exitEvent, thread,
    List.cons_append, List.nil_append, Nat.add_zero]

/-! ### Backward Extraction from Arbitrary `Complete` Runs -/

private theorem tick_load_running_of_exit (P : List Instruction) (p : Params) (profile : MachineProfile)
    (k : Tid) (O : Oracle) (steps n : Nat) (ld : ScalarLoad)
    (hexit : (MachineState.run P geometry (coord k) profile (memory p) O steps).status = .exited)
    (hlt : n < steps)
    (hr : (MachineState.run P geometry (coord k) profile (memory p) O n).status = .running)
    (hf : P[(MachineState.run P geometry (coord k) profile (memory p) O n).pc]? = some ⟨none, .load ld⟩) :
    (MachineState.tick P geometry (coord k) profile (memory p) O
      (MachineState.run P geometry (coord k) profile (memory p) O n)).status = .running := by
  obtain ⟨next, hev, hnext⟩ := MachineState.run_unconditional_load_success_of_exit
    P geometry (coord k) profile (memory p) O steps n ld hexit hlt hr hf
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hn⟩ :=
    MachineState.evalLoad_data_provenance _ next geometry (coord k) (memory p) O ld hev
  change (MachineState.run P geometry (coord k) profile (memory p) O (n + 1)).status = .running
  rw [hnext, hn]
  simp [MachineState.writeMemoryValue, MachineState.writeInteger16, MachineState.emitMemory,
    MachineState.advance, MachineState.write, hr]
  split <;> simp [MachineState.write, hr]

private theorem tick_atomic_running_of_exit (P : List Instruction) (p : Params) (profile : MachineProfile)
    (k : Tid) (O : Oracle) (steps n : Nat) (at_ : ScalarAtomic)
    (hexit : (MachineState.run P geometry (coord k) profile (memory p) O steps).status = .exited)
    (hlt : n < steps)
    (hr : (MachineState.run P geometry (coord k) profile (memory p) O n).status = .running)
    (hf : P[(MachineState.run P geometry (coord k) profile (memory p) O n).pc]? = some ⟨none, .atomic at_⟩) :
    (MachineState.tick P geometry (coord k) profile (memory p) O
      (MachineState.run P geometry (coord k) profile (memory p) O n)).status = .running := by
  obtain ⟨next, hev, hnext⟩ := MachineState.run_unconditional_opcode_success_of_exit
    P geometry (coord k) profile (memory p) O steps n (.atomic at_) hexit hlt hr hf
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hn⟩ :=
    MachineState.evalAtomic_data_provenance _ next geometry (coord k) (memory p) O at_ hev
  change (MachineState.run P geometry (coord k) profile (memory p) O (n + 1)).status = .running
  rw [hnext, hn]
  simp [MachineState.AtomicData.next, MachineState.writeMemoryValue, MachineState.emitMemory,
    MachineState.advance, MachineState.write, hr]
  split <;> simp [MachineState.write, MachineState.writeMemoryValue, MachineState.writeInteger16, hr]

theorem sparse_run_backward (eShift : Word32) (hShift : eShift.toNat ≤ 32)
    (p : Params) (hK : p.gemmKSize = 16)
    (noWrap : ∀ b : Buffer, p.base b + b.bytes ≤ 2^64)
    (aligned : ∀ b : Buffer, p.base b % 4 = 0)
    (disjoint : ∀ b1 b2 : Buffer, b1 ≠ b2 →
      p.base b1 + b1.bytes ≤ p.base b2 ∨ p.base b2 + b2.bytes ≤ p.base b1)
    (profile : MachineProfile) (k : Tid) (heIdx : eIndex eShift k < 16)
    (O : Oracle) (steps : Nat)
    (hexit : (MachineState.run (sparseProgram eShift) geometry (coord k) profile (memory p) O steps).status = .exited) :
    ∃ m a0 a1 b0 b1 oldC : Word32,
      (MachineState.run (sparseProgram eShift) geometry (coord k) profile (memory p) O steps).events =
        threadEvents p eShift k heIdx noWrap m a0 a1 b0 b1 oldC := by
  let P := sparseProgram eShift
  let R := MachineState.run P geometry (coord k) profile (memory p) O
  have hrun_before : ∀ n, (R n).status = .running → n < steps := by
    intro n hrn
    by_contra hge
    have hle : steps ≤ n := Nat.le_of_not_lt hge
    have : (R n).status = .exited := by
      have := MachineState.run_after_exit P geometry (coord k) profile (memory p) O steps (n - steps) hexit
      rw [Nat.add_sub_of_le hle] at this
      change (MachineState.run P geometry (coord k) profile (memory p) O n).status = .exited
      rw [this]; exact hexit
    rw [hrn] at this; cases this
  have hp1 := phase1_run eShift hShift p hK noWrap profile k heIdx O
  obtain ⟨hs13, hpc13, hi13, hq13, h27_13, h28_13, h23_13, h6_13, h31_13, _⟩ := hp1
  change (R 13).status = .running at hs13
  change (R 13).pc = 13 at hpc13
  change (R 13).instruction = 14 at hi13
  change (R 13).query = 0 at hq13
  have h14_run := tick_load_running_of_exit P p profile k O steps 13 _ hexit
    (hrun_before 13 hs13) hs13 (by rw [hpc13]; rfl)
  obtain ⟨m, hO0, h14⟩ := step_global_load_u32_backward P p profile k O (R 13) .inE (eIndex eShift k) 0 9 31
    (by simp [Buffer.bytes]; omega) (by decide) noWrap aligned disjoint hs13 (by rw [hpc13]; rfl) h31_13 h14_run
  rw [hq13] at hO0
  have h20eq : R 20 = runFrom P k profile p O (R 14) 6 := by
    dsimp only [R]; rw [run_eq_runFrom, show (20 : Nat) = 14 + 6 from rfl, runFrom_add, ← run_eq_runFrom]
  have hp2 := phase2_run eShift p noWrap profile k O (R 14) m
    (by rw [show R 14 = _ from h14]; simp [MachineState.write, MachineState.advance, MachineState.emitMemory, hs13])
    (by rw [show R 14 = _ from h14]; simp [MachineState.write, MachineState.advance, MachineState.emitMemory, hpc13])
    (by rw [show R 14 = _ from h14]; simp [MachineState.write, MachineState.advance, MachineState.emitMemory, hi13])
    (by rw [show R 14 = _ from h14]; simp [MachineState.write, MachineState.advance, MachineState.emitMemory, hq13])
    (by rw [show R 14 = _ from h14]; reg_step; exact h27_13) (by rw [show R 14 = _ from h14]; reg_step; exact h28_13)
    (by rw [show R 14 = _ from h14]; reg_step; exact h23_13) (by rw [show R 14 = _ from h14]; reg_step; exact h6_13)
    (by rw [show R 14 = _ from h14]; reg_step)
  rw [← h20eq] at hp2
  obtain ⟨hs20, hpc20, hi20, hq20, h27_20, h23_20, h6_20, h10_20, h12_20, h33_20, _⟩ := hp2
  have h21_run := tick_load_running_of_exit P p profile k O steps 20 _ hexit
    (hrun_before 20 hs20) hs20 (by rw [hpc20]; rfl)
  obtain ⟨a0, hO1, h21⟩ := step_global_load_u32_backward P p profile k O (R 20) .inA (2 * k.val) 0 14 33
    (by simp [Buffer.bytes]; omega) (by decide) noWrap aligned disjoint hs20 (by rw [hpc20]; rfl) h33_20 h21_run
  rw [hq20] at hO1
  have hs21 : (R 21).status = .running := by
    rw [show R 21 = _ from h21]; simp [MachineState.write, MachineState.advance, MachineState.emitMemory, hs20]
  have hpc21 : (R 21).pc = 21 := by
    rw [show R 21 = _ from h21]; simp [MachineState.write, MachineState.advance, MachineState.emitMemory, hpc20]
  have h22_run := tick_load_running_of_exit P p profile k O steps 21 _ hexit
    (hrun_before 21 hs21) hs21 (by rw [hpc21]; rfl)
  obtain ⟨a1, hO2, h22⟩ := step_global_load_u32_backward P p profile k O (R 21) .inA (2 * k.val) 1 15 33
    (by simp [Buffer.bytes]; omega) (by decide) noWrap aligned disjoint hs21 (by rw [hpc21]; rfl)
    (by rw [show R 21 = _ from h21]; reg_step; exact h33_20) h22_run
  have hO2' : O 2 = .scalar (.bits 32 a1) := by
    rw [show R 21 = _ from h21] at hO2
    simpa [MachineState.write, MachineState.advance, MachineState.emitMemory, hq20] using hO2
  have h26eq : R 26 = runFrom P k profile p O (R 22) 4 := by
    dsimp only [R]; rw [run_eq_runFrom, show (26 : Nat) = 22 + 4 from rfl, runFrom_add, ← run_eq_runFrom]
  have hp3 := phase3_run eShift p noWrap profile k O (R 22) m a0 a1
    (by rw [show R 22 = _ from h22, show R 21 = _ from h21]; simp [MachineState.write, MachineState.advance, MachineState.emitMemory, hs20])
    (by rw [show R 22 = _ from h22, show R 21 = _ from h21]; simp [MachineState.write, MachineState.advance, MachineState.emitMemory, hpc20])
    (by rw [show R 22 = _ from h22, show R 21 = _ from h21]; simp [MachineState.write, MachineState.advance, MachineState.emitMemory, hi20])
    (by rw [show R 22 = _ from h22, show R 21 = _ from h21]; simp [MachineState.write, MachineState.advance, MachineState.emitMemory, hq20])
    (by rw [show R 22 = _ from h22, show R 21 = _ from h21]; reg_step; exact h27_20)
    (by rw [show R 22 = _ from h22, show R 21 = _ from h21]; reg_step; exact h23_20)
    (by rw [show R 22 = _ from h22, show R 21 = _ from h21]; reg_step; exact h6_20)
    (by rw [show R 22 = _ from h22, show R 21 = _ from h21]; reg_step; exact h10_20)
    (by rw [show R 22 = _ from h22, show R 21 = _ from h21]; reg_step; exact h12_20)
    (by rw [show R 22 = _ from h22, show R 21 = _ from h21]; reg_step)
    (by rw [show R 22 = _ from h22]; reg_step)
  rw [← h26eq] at hp3
  obtain ⟨hs26, hpc26, hi26, hq26, h27_26, h23_26, h1_26, h12_26, h14_26, h15_26, h35_26, _⟩ := hp3
  have h27_run := tick_load_running_of_exit P p profile k O steps 26 _ hexit
    (hrun_before 26 hs26) hs26 (by rw [hpc26]; rfl)
  obtain ⟨b0, hO3, h27⟩ := step_global_load_u32_backward P p profile k O (R 26) .inB (4 * k.val + (sel0 m).val) 0 17 35
    (by have := (sel0 m).isLt; simp [Buffer.bytes]; omega) (by decide) noWrap aligned disjoint
    hs26 (by rw [hpc26]; rfl) h35_26 h27_run
  rw [hq26] at hO3
  have h30eq : R 30 = runFrom P k profile p O (R 27) 3 := by
    dsimp only [R]; rw [run_eq_runFrom, show (30 : Nat) = 27 + 3 from rfl, runFrom_add, ← run_eq_runFrom]
  have hp4 := phase4_run eShift p noWrap profile k O (R 27) m a0 a1 b0
    (by rw [show R 27 = _ from h27]; simp [MachineState.write, MachineState.advance, MachineState.emitMemory, hs26])
    (by rw [show R 27 = _ from h27]; simp [MachineState.write, MachineState.advance, MachineState.emitMemory, hpc26])
    (by rw [show R 27 = _ from h27]; simp [MachineState.write, MachineState.advance, MachineState.emitMemory, hi26])
    (by rw [show R 27 = _ from h27]; simp [MachineState.write, MachineState.advance, MachineState.emitMemory, hq26])
    (by rw [show R 27 = _ from h27]; reg_step; exact h27_26) (by rw [show R 27 = _ from h27]; reg_step; exact h23_26)
    (by rw [show R 27 = _ from h27]; reg_step; exact h1_26) (by rw [show R 27 = _ from h27]; reg_step; exact h12_26)
    (by rw [show R 27 = _ from h27]; reg_step; exact h14_26) (by rw [show R 27 = _ from h27]; reg_step; exact h15_26)
    (by rw [show R 27 = _ from h27]; reg_step)
  rw [← h30eq] at hp4
  obtain ⟨hs30, hpc30, hi30, hq30, h23_30, h14_30, h15_30, h17_30, h37_30, _⟩ := hp4
  have h31_run := tick_load_running_of_exit P p profile k O steps 30 _ hexit
    (hrun_before 30 hs30) hs30 (by rw [hpc30]; rfl)
  obtain ⟨b1, hO4, h31⟩ := step_global_load_u32_backward P p profile k O (R 30) .inB (4 * k.val + (sel1 m).val) 0 19 37
    (by have := (sel1 m).isLt; simp [Buffer.bytes]; omega) (by decide) noWrap aligned disjoint
    hs30 (by rw [hpc30]; rfl) h37_30 h31_run
  rw [hq30] at hO4
  have h34eq : R 34 = runFrom P k profile p O (R 31) 3 := by
    dsimp only [R]; rw [run_eq_runFrom, show (34 : Nat) = 31 + 3 from rfl, runFrom_add, ← run_eq_runFrom]
  have hp5 := phase5_run eShift p profile k O (R 31) a0 a1 b0 b1
    (by rw [show R 31 = _ from h31]; simp [MachineState.write, MachineState.advance, MachineState.emitMemory, hs30])
    (by rw [show R 31 = _ from h31]; simp [MachineState.write, MachineState.advance, MachineState.emitMemory, hpc30])
    (by rw [show R 31 = _ from h31]; simp [MachineState.write, MachineState.advance, MachineState.emitMemory, hi30])
    (by rw [show R 31 = _ from h31]; simp [MachineState.write, MachineState.advance, MachineState.emitMemory, hq30])
    (by rw [show R 31 = _ from h31]; reg_step; exact h23_30) (by rw [show R 31 = _ from h31]; reg_step; exact h14_30)
    (by rw [show R 31 = _ from h31]; reg_step; exact h15_30) (by rw [show R 31 = _ from h31]; reg_step; exact h17_30)
    (by rw [show R 31 = _ from h31]; reg_step)
  rw [← h34eq] at hp5
  obtain ⟨hs34, hpc34, _, hq34, h22_34, h4_34, _⟩ := hp5
  have h35_run := tick_atomic_running_of_exit P p profile k O steps 34 _ hexit
    (hrun_before 34 hs34) hs34 (by rw [hpc34]; rfl)
  obtain ⟨oldC, hO5, h35⟩ := step_atomic_add_u32_backward P p profile k O (R 34) 3 22 4 (a0 * b0 + a1 * b1)
    noWrap aligned disjoint hs34 (by rw [hpc34]; rfl) h22_34 h4_34 h35_run
  rw [hq34] at hO5
  have hs35 : (R 35).status = .running := by
    rw [show R 35 = _ from h35]; simp [MachineState.write, MachineState.advance, MachineState.emitMemory, hs34]
  have hge36 : 36 ≤ steps := hrun_before 35 hs35
  have hfwd := sparse_run_forward eShift hShift p hK noWrap aligned disjoint profile k heIdx O
    m a0 a1 b0 b1 oldC hO0 hO1 hO2' hO3 hO4 hO5
  have hstab := MachineState.run_after_exit P geometry (coord k) profile (memory p) O 36 (steps - 36) hfwd.1
  rw [Nat.add_sub_of_le hge36] at hstab
  exact ⟨m, a0, a1, b0, b1, oldC, by change (R steps).events = _; rw [show R steps = R 36 from hstab]; exact hfwd.2⟩

end Cutlass.Bug0050SparseSplitK
