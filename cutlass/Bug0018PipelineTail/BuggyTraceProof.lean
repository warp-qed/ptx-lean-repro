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

def buggyProducerDemoEvents (v0 : Word32) : List (Event SymbolicByte) :=
  [ startEvent tid0,
    param64Event demoParams tid0 0 1,
    param64Event demoParams tid0 1 2,
    param32Event demoParams tid0 3,
    loadGlobalU32Event tid0 demoParams.aBase (by decide) 14 v0,
    storeSharedU32Event tid0 weakAttrs 0 (by decide) 17 v0,
    storeSharedU32Event tid0 relAttrs 64 (by decide) 24 1#32,
    exitEvent tid0 27 ]

def buggyConsumerDemoEvents (a0 stale : Word32) : List (Event SymbolicByte) :=
  [ startEvent tid1,
    param64Event demoParams tid1 0 1,
    param64Event demoParams tid1 1 2,
    param32Event demoParams tid1 3,
    loadSharedU32Event tid1 acqAttrs 64 (by decide) 12 1#32,
    loadSharedU32Event tid1 weakAttrs 0 (by decide) 15 a0,
    loadSharedU32Event tid1 weakAttrs 4 (by decide) 18 stale,
    storeGlobalU32Event tid1 demoParams.outBase (by decide) 21 (stale + a0),
    exitEvent tid1 22 ]

private theorem buggy_prefix (profile : MachineProfile) (t : Tid) (O : Oracle) :
    let s6 := MachineState.run buggyProgram geometry (coord t) profile (memory demoParams) O 6
    s6.status = .running ∧
    s6.pc = (if t.val = 0 then 6 else 24) ∧
    s6.instruction = 7 ∧
    s6.query = 0 ∧
    s6.registers 54 = some (.bits 64 (BitVec.ofNat 64 demoParams.aBase)) ∧
    s6.registers 55 = some (.bits 64 (BitVec.ofNat 64 demoParams.outBase)) ∧
    s6.registers 21 = some (.bits 32 1#32) ∧
    s6.registers 32 = some (.bits 32 (BitVec.ofNat 32 t.val)) ∧
    s6.events = [startEvent t, param64Event demoParams t 0 1, param64Event demoParams t 1 2,
      param32Event demoParams t 3] := by
  let P := buggyProgram
  let T := MachineState.tick P geometry (coord t) profile (memory demoParams) O
  have h0 : MachineState.run P geometry (coord t) profile (memory demoParams) O 0 =
      MachineState.initial geometry (coord t) := rfl
  have h1 := (congrArg T h0).trans (step_param64 P demoParams profile t O _ ⟨0, by decide⟩ 54 rfl rfl)
  have h2 := (congrArg T h1).trans (step_param64 P demoParams profile t O _ ⟨1, by decide⟩ 55 rfl rfl)
  have h3 := (congrArg T h2).trans (step_param32 P demoParams profile t O _ 21 rfl rfl)
  have h4 := (congrArg T h3).trans (step_mov_tidX P demoParams profile t O _ 32 rfl rfl)
  have hcmp : integerCompare .ne true (BitVec.ofNat 32 t.val) 0#32 = decide (t.val ≠ 0) :=
    cmp_ne_s32_zero t.val (by have := t.isLt; omega)
  have h5 := (congrArg T h4).trans (step_cmp_w32 P demoParams profile t O _ .ne true 1 (.register 32)
    (.immediate (.bits 32 0)) (BitVec.ofNat 32 t.val) 0#32 rfl rfl
    (by simp only [MachineState.operand]; reg_step) rfl)
  have h6 := (congrArg T h5).trans (step_branch_guard P demoParams profile t O _ 1 24 (decide (t.val ≠ 0))
    rfl rfl (by reg_simp; rw [hcmp]))
  dsimp only
  rw [show MachineState.run P geometry (coord t) profile (memory demoParams) O 6 = _ from h6]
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

theorem buggy_producer_demo_forward (profile : MachineProfile) (O : Oracle) (v0 : Word32)
    (hO0 : O 0 = .scalar (.bits 32 v0)) :
    let s := MachineState.run buggyProgram geometry (coord tid0) profile (memory demoParams) O 27
    s.status = .exited ∧ s.events = buggyProducerDemoEvents v0 := by
  let P := buggyProgram
  let T := MachineState.tick P geometry (coord tid0) profile (memory demoParams) O
  obtain ⟨hs6, hpc6, hinst6, hq6, hr54, _, hr21, hr32, hev6⟩ := buggy_prefix profile tid0 O
  have hpc6' : (MachineState.run P geometry (coord tid0) profile (memory demoParams) O 6).pc = 6 := hpc6
  have hr32' : (MachineState.run P geometry (coord tid0) profile (memory demoParams) O 6).registers 32 =
      some (.bits 32 0#32) := hr32
  -- Phase A: PC 6..10 (5 steps -> step 11)
  have ha0 : runFrom P tid0 profile demoParams O
      (MachineState.run P geometry (coord tid0) profile (memory demoParams) O 6) 0 =
      MachineState.run P geometry (coord tid0) profile (memory demoParams) O 6 := rfl
  have ha1 := (congrArg T ha0).trans (step_cmp_w32 P demoParams profile tid0 O _ .eq true 2 (.register 21)
    (.immediate (.bits 32 0)) 1#32 0#32 hs6 (by rw [hpc6']; rfl)
    (by simp only [MachineState.operand]; rw [hr21]) rfl)
  have ha2 := (congrArg T ha1).trans (step_branch_guard P demoParams profile tid0 O _ 2 20 false
    (by reg_step; exact hs6) (by reg_step; rw [hpc6']; rfl) (by reg_step))
  have ha3 := (congrArg T ha2).trans (step_cvta_global P demoParams profile tid0 O _ 52 54
    (BitVec.ofNat 64 demoParams.aBase)
    (by reg_step; exact hs6) (by reg_step; rw [hpc6']; rfl) (by reg_step; exact hr54))
  have ha4 := (congrArg T ha3).trans (step_mov_imm32 P demoParams profile tid0 O _ 46 0#32
    (by reg_step; exact hs6) (by reg_step; rw [hpc6']; rfl))
  have ha5 := (congrArg T ha4).trans (step_mov_imm32 P demoParams profile tid0 O _ 27 0#32
    (by reg_step; exact hs6) (by reg_step; rw [hpc6']; rfl))
  have hs11_eq : MachineState.run P geometry (coord tid0) profile (memory demoParams) O 11 =
      runFrom P tid0 profile demoParams O
        (MachineState.run P geometry (coord tid0) profile (memory demoParams) O 6) 5 :=
    run_add_eq_runFrom P tid0 profile demoParams O 6 5
  have hs11_st : (MachineState.run P geometry (coord tid0) profile (memory demoParams) O 11).status = .running := by
    rw [hs11_eq, show runFrom P tid0 profile demoParams O _ 5 = _ from ha5]; reg_step; exact hs6
  have hs11_pc : (MachineState.run P geometry (coord tid0) profile (memory demoParams) O 11).pc = 11 := by
    rw [hs11_eq, show runFrom P tid0 profile demoParams O _ 5 = _ from ha5]; reg_step; rw [hpc6']
  have hs11_inst : (MachineState.run P geometry (coord tid0) profile (memory demoParams) O 11).instruction = 12 := by
    rw [hs11_eq, show runFrom P tid0 profile demoParams O _ 5 = _ from ha5]; reg_step; rw [hinst6]
  have hs11_q : (MachineState.run P geometry (coord tid0) profile (memory demoParams) O 11).query = 0 := by
    rw [hs11_eq, show runFrom P tid0 profile demoParams O _ 5 = _ from ha5]; reg_step; exact hq6
  have hs11_r21 : (MachineState.run P geometry (coord tid0) profile (memory demoParams) O 11).registers 21 =
      some (.bits 32 1#32) := by
    rw [hs11_eq, show runFrom P tid0 profile demoParams O _ 5 = _ from ha5]; reg_step; exact hr21
  have hs11_r32 : (MachineState.run P geometry (coord tid0) profile (memory demoParams) O 11).registers 32 =
      some (.bits 32 0#32) := by
    rw [hs11_eq, show runFrom P tid0 profile demoParams O _ 5 = _ from ha5]; reg_step; exact hr32'
  have hs11_r52 : (MachineState.run P geometry (coord tid0) profile (memory demoParams) O 11).registers 52 =
      some (.bits 64 (BitVec.ofNat 64 demoParams.aBase)) := by
    rw [hs11_eq, show runFrom P tid0 profile demoParams O _ 5 = _ from ha5]; reg_step
  have hs11_r46 : (MachineState.run P geometry (coord tid0) profile (memory demoParams) O 11).registers 46 =
      some (.bits 32 0#32) := by
    rw [hs11_eq, show runFrom P tid0 profile demoParams O _ 5 = _ from ha5]; reg_step
  have hs11_r27 : (MachineState.run P geometry (coord tid0) profile (memory demoParams) O 11).registers 27 =
      some (.bits 32 0#32) := by
    rw [hs11_eq, show runFrom P tid0 profile demoParams O _ 5 = _ from ha5]; reg_step
  have hs11_ev : (MachineState.run P geometry (coord tid0) profile (memory demoParams) O 11).events =
      [startEvent tid0, param64Event demoParams tid0 0 1, param64Event demoParams tid0 1 2,
       param32Event demoParams tid0 3] := by
    rw [hs11_eq, show runFrom P tid0 profile demoParams O _ 5 = _ from ha5]; reg_step; exact hev6
  -- Phase B: PC 11..19 (9 steps -> step 20)
  have hb0 : runFrom P tid0 profile demoParams O
      (MachineState.run P geometry (coord tid0) profile (memory demoParams) O 11) 0 =
      MachineState.run P geometry (coord tid0) profile (memory demoParams) O 11 := rfl
  have hb1 := (congrArg T hb0).trans (step_mul_wide_u32_imm P demoParams profile tid0 O _ 56 46 0#32 4#32
    hs11_st (by rw [hs11_pc]; rfl) hs11_r46)
  have hb2 := (congrArg T hb1).trans (step_add_w64 P demoParams profile tid0 O _ 57 52 56
    (BitVec.ofNat 64 demoParams.aBase) 0#64
    (by reg_step; exact hs11_st) (by reg_step; rw [hs11_pc]; rfl)
    (by reg_step; exact hs11_r52) (by reg_step))
  have hb3 := (congrArg T hb2).trans (step_globalA_load_forward P demoParams profile tid0 O _ 25 57
    (by decide) (by decide) 0 (by decide) v0
    (by reg_step; exact hs11_st) (by reg_step; rw [hs11_pc]; rfl)
    (by reg_step) (by reg_step; rw [hs11_q]; exact hO0))
  have hb4 := (congrArg T hb3).trans (step_shl_w32_imm P demoParams profile tid0 O _ 26 46 0#32 2#32
    (by decide) (by reg_step; exact hs11_st) (by reg_step; rw [hs11_pc]; rfl)
    (by reg_step; exact hs11_r46))
  have hb5 := (congrArg T hb4).trans (step_add_w32 P demoParams profile tid0 O _ 28 (.register 27) (.register 26)
    0#32 0#32 (by reg_step; exact hs11_st) (by reg_step; rw [hs11_pc]; rfl)
    (by simp only [MachineState.operand]; reg_step; rw [hs11_r27])
    (by simp only [MachineState.operand]; reg_step))
  have hb6 := (congrArg T hb5).trans (step_shared_store P demoParams profile tid0 O _ weakAttrs (Or.inl rfl)
    25 28 0 (by decide) (by decide) v0
    (by reg_step; exact hs11_st) (by reg_step; rw [hs11_pc]; rfl)
    (by reg_step) (by reg_step))
  have hb7 := (congrArg T hb6).trans (step_add_w32 P demoParams profile tid0 O _ 46 (.register 46)
    (.immediate (.bits 32 1)) 0#32 1#32 (by reg_step; exact hs11_st) (by reg_step; rw [hs11_pc]; rfl)
    (by simp only [MachineState.operand]; reg_step; rw [hs11_r46]) rfl)
  have hb8 := (congrArg T hb7).trans (step_cmp_w32 P demoParams profile tid0 O _ .lt false 3 (.register 46)
    (.register 21) 1#32 1#32 (by reg_step; exact hs11_st) (by reg_step; rw [hs11_pc]; rfl)
    (by simp only [MachineState.operand]; reg_step)
    (by simp only [MachineState.operand]; reg_step; rw [hs11_r21]))
  have hb9 := (congrArg T hb8).trans (step_branch_guard P demoParams profile tid0 O _ 3 11 false
    (by reg_step; exact hs11_st) (by reg_step; rw [hs11_pc]; rfl) (by reg_step))
  have hs20_eq : MachineState.run P geometry (coord tid0) profile (memory demoParams) O 20 =
      runFrom P tid0 profile demoParams O
        (MachineState.run P geometry (coord tid0) profile (memory demoParams) O 11) 9 :=
    run_add_eq_runFrom P tid0 profile demoParams O 11 9
  have hs20_st : (MachineState.run P geometry (coord tid0) profile (memory demoParams) O 20).status = .running := by
    rw [hs20_eq, show runFrom P tid0 profile demoParams O _ 9 = _ from hb9]; reg_step; exact hs11_st
  have hs20_pc : (MachineState.run P geometry (coord tid0) profile (memory demoParams) O 20).pc = 20 := by
    rw [hs20_eq, show runFrom P tid0 profile demoParams O _ 9 = _ from hb9]; reg_step; rw [hs11_pc]
  have hs20_inst : (MachineState.run P geometry (coord tid0) profile (memory demoParams) O 20).instruction = 21 := by
    rw [hs20_eq, show runFrom P tid0 profile demoParams O _ 9 = _ from hb9]; reg_step; rw [hs11_inst]
  have hs20_r32 : (MachineState.run P geometry (coord tid0) profile (memory demoParams) O 20).registers 32 =
      some (.bits 32 0#32) := by
    rw [hs20_eq, show runFrom P tid0 profile demoParams O _ 9 = _ from hb9]; reg_step; exact hs11_r32
  have hs20_ev : (MachineState.run P geometry (coord tid0) profile (memory demoParams) O 20).events =
      [startEvent tid0, param64Event demoParams tid0 0 1, param64Event demoParams tid0 1 2,
       param32Event demoParams tid0 3,
       loadGlobalU32Event tid0 demoParams.aBase (by decide) 14 v0,
       storeSharedU32Event tid0 weakAttrs 0 (by decide) 17 v0] := by
    rw [hs20_eq, show runFrom P tid0 profile demoParams O _ 9 = _ from hb9]
    simp [MachineState.write, MachineState.advance, MachineState.emitMemory,
      hs11_ev, hs11_inst, loadGlobalU32Event, storeSharedU32Event, thread]
  -- Phase C: PC 20..25, 49 (7 steps -> step 27)
  have hc0 : runFrom P tid0 profile demoParams O
      (MachineState.run P geometry (coord tid0) profile (memory demoParams) O 20) 0 =
      MachineState.run P geometry (coord tid0) profile (memory demoParams) O 20 := rfl
  have hc1 := (congrArg T hc0).trans (step_mov_imm32 P demoParams profile tid0 O _ 31 0#32
    hs20_st (by rw [hs20_pc]; rfl))
  have hc2 := (congrArg T hc1).trans (step_add_w32 P demoParams profile tid0 O _ 29 (.register 31)
    (.immediate (.bits 32 64)) 0#32 64#32 (by reg_step; exact hs20_st) (by reg_step; rw [hs20_pc]; rfl)
    (by simp only [MachineState.operand]; reg_step) rfl)
  have hc3 := (congrArg T hc2).trans (step_mov_imm32 P demoParams profile tid0 O _ 30 1#32
    (by reg_step; exact hs20_st) (by reg_step; rw [hs20_pc]; rfl))
  have hc4 := (congrArg T hc3).trans (step_shared_store P demoParams profile tid0 O _ relAttrs (Or.inr rfl)
    30 29 64 (by decide) (by decide) 1#32 (by reg_step; exact hs20_st) (by reg_step; rw [hs20_pc]; rfl)
    (by reg_step) (by reg_step))
  have hc5 := (congrArg T hc4).trans (step_cmp_w32 P demoParams profile tid0 O _ .eq true 4 (.register 32)
    (.immediate (.bits 32 0)) 0#32 0#32 (by reg_step; exact hs20_st) (by reg_step; rw [hs20_pc]; rfl)
    (by simp only [MachineState.operand]; reg_step; rw [hs20_r32]) rfl)
  have hc6 := (congrArg T hc5).trans (step_branch_guard P demoParams profile tid0 O _ 4 49 true
    (by reg_step; exact hs20_st) (by reg_step; rw [hs20_pc]; rfl) (by reg_step))
  have hc7 := (congrArg T hc6).trans (step_exit P demoParams profile tid0 O _
    (by reg_step; exact hs20_st) (by reg_step))
  dsimp only
  rw [show (27 : Nat) = 20 + 7 from rfl, run_add_eq_runFrom,
    show runFrom P tid0 profile demoParams O _ 7 = _ from hc7]
  refine ⟨rfl, ?_⟩
  simp [MachineState.write, MachineState.advance, MachineState.emitMemory,
    hs20_ev, hs20_inst, buggyProducerDemoEvents, storeSharedU32Event, exitEvent, thread]

theorem buggy_consumer_demo_forward (profile : MachineProfile) (O : Oracle) (a0 stale : Word32)
    (hO0 : O 0 = .scalar (.bits 32 1#32))
    (hO1 : O 1 = .scalar (.bits 32 a0))
    (hO2 : O 2 = .scalar (.bits 32 stale)) :
    let s := MachineState.run buggyProgram geometry (coord tid1) profile (memory demoParams) O 22
    s.status = .exited ∧ s.events = buggyConsumerDemoEvents a0 stale := by
  let P := buggyProgram
  let T := MachineState.tick P geometry (coord tid1) profile (memory demoParams) O
  obtain ⟨hs6, hpc6, hinst6, hq6, _, hr55, hr21, hr32, hev6⟩ := buggy_prefix profile tid1 O
  have hpc6' : (MachineState.run P geometry (coord tid1) profile (memory demoParams) O 6).pc = 24 := hpc6
  have hr32' : (MachineState.run P geometry (coord tid1) profile (memory demoParams) O 6).registers 32 =
      some (.bits 32 1#32) := hr32
  -- Phase A: PC 24..31 (8 steps -> step 14)
  have ha0 : runFrom P tid1 profile demoParams O
      (MachineState.run P geometry (coord tid1) profile (memory demoParams) O 6) 0 =
      MachineState.run P geometry (coord tid1) profile (memory demoParams) O 6 := rfl
  have ha1 := (congrArg T ha0).trans (step_cmp_w32 P demoParams profile tid1 O _ .eq true 4 (.register 32)
    (.immediate (.bits 32 0)) 1#32 0#32 hs6 (by rw [hpc6']; rfl)
    (by simp only [MachineState.operand]; rw [hr32']) rfl)
  have ha2 := (congrArg T ha1).trans (step_branch_guard P demoParams profile tid1 O _ 4 49 false
    (by reg_step; exact hs6) (by reg_step; rw [hpc6']; rfl) (by reg_step))
  have ha3 := (congrArg T ha2).trans (step_cvta_global P demoParams profile tid1 O _ 53 55
    (BitVec.ofNat 64 demoParams.outBase)
    (by reg_step; exact hs6) (by reg_step; rw [hpc6']; rfl) (by reg_step; exact hr55))
  have ha4 := (congrArg T ha3).trans (step_mov_imm32 P demoParams profile tid1 O _ 36 0#32
    (by reg_step; exact hs6) (by reg_step; rw [hpc6']; rfl))
  have ha5 := (congrArg T ha4).trans (step_add_w32 P demoParams profile tid1 O _ 35 (.register 36)
    (.immediate (.bits 32 64)) 0#32 64#32 (by reg_step; exact hs6) (by reg_step; rw [hpc6']; rfl)
    (by simp only [MachineState.operand]; reg_step) rfl)
  have ha6 := (congrArg T ha5).trans (step_shared_load_reg_forward P demoParams profile tid1 O _ acqAttrs
    (Or.inr rfl) 34 35 64 (by decide) (by decide) 1#32
    (by reg_step; exact hs6) (by reg_step; rw [hpc6']; rfl) (by reg_step) (by reg_step; rw [hq6]; exact hO0))
  have ha7 := (congrArg T ha6).trans (step_cmp_w32 P demoParams profile tid1 O _ .eq true 5 (.register 34)
    (.immediate (.bits 32 0)) 1#32 0#32 (by reg_step; exact hs6) (by reg_step; rw [hpc6']; rfl)
    (by simp only [MachineState.operand]; reg_step) rfl)
  have ha8 := (congrArg T ha7).trans (step_branch_guard P demoParams profile tid1 O _ 5 29 false
    (by reg_step; exact hs6) (by reg_step; rw [hpc6']; rfl) (by reg_step))
  have hs14_eq : MachineState.run P geometry (coord tid1) profile (memory demoParams) O 14 =
      runFrom P tid1 profile demoParams O
        (MachineState.run P geometry (coord tid1) profile (memory demoParams) O 6) 8 :=
    run_add_eq_runFrom P tid1 profile demoParams O 6 8
  have hs14_st : (MachineState.run P geometry (coord tid1) profile (memory demoParams) O 14).status = .running := by
    rw [hs14_eq, show runFrom P tid1 profile demoParams O _ 8 = _ from ha8]; reg_step; exact hs6
  have hs14_pc : (MachineState.run P geometry (coord tid1) profile (memory demoParams) O 14).pc = 32 := by
    rw [hs14_eq, show runFrom P tid1 profile demoParams O _ 8 = _ from ha8]; reg_step; rw [hpc6']
  have hs14_inst : (MachineState.run P geometry (coord tid1) profile (memory demoParams) O 14).instruction = 15 := by
    rw [hs14_eq, show runFrom P tid1 profile demoParams O _ 8 = _ from ha8]; reg_step; rw [hinst6]
  have hs14_q : (MachineState.run P geometry (coord tid1) profile (memory demoParams) O 14).query = 1 := by
    rw [hs14_eq, show runFrom P tid1 profile demoParams O _ 8 = _ from ha8]; reg_step; rw [hq6]
  have hs14_r21 : (MachineState.run P geometry (coord tid1) profile (memory demoParams) O 14).registers 21 =
      some (.bits 32 1#32) := by
    rw [hs14_eq, show runFrom P tid1 profile demoParams O _ 8 = _ from ha8]; reg_step; exact hr21
  have hs14_r53 : (MachineState.run P geometry (coord tid1) profile (memory demoParams) O 14).registers 53 =
      some (.bits 64 (BitVec.ofNat 64 demoParams.outBase)) := by
    rw [hs14_eq, show runFrom P tid1 profile demoParams O _ 8 = _ from ha8]; reg_step
  have hs14_ev : (MachineState.run P geometry (coord tid1) profile (memory demoParams) O 14).events =
      [startEvent tid1, param64Event demoParams tid1 0 1, param64Event demoParams tid1 1 2,
       param32Event demoParams tid1 3,
       loadSharedU32Event tid1 acqAttrs 64 (by decide) 12 1#32] := by
    rw [hs14_eq, show runFrom P tid1 profile demoParams O _ 8 = _ from ha8]
    dsimp only [P]
    simp [MachineState.write, MachineState.advance, MachineState.emitMemory,
      hev6, hinst6, loadSharedU32Event, thread]
  -- Phase B: PC 32..37, 48..49 (8 steps -> step 22)
  have hb0 : runFrom P tid1 profile demoParams O
      (MachineState.run P geometry (coord tid1) profile (memory demoParams) O 14) 0 =
      MachineState.run P geometry (coord tid1) profile (memory demoParams) O 14 := rfl
  have hb1 := (congrArg T hb0).trans (step_shared_load_imm_forward P demoParams profile tid1 O _ 37 0
    (by decide) (by decide) a0 hs14_st (by rw [hs14_pc]; rfl) (by rw [hs14_q]; exact hO1))
  have hb2 := (congrArg T hb1).trans (step_add_w32 P demoParams profile tid1 O _ 48 (.register 21)
    (.immediate (.bits 32 4294967295#32)) 1#32 4294967295#32
    (by reg_step; exact hs14_st) (by reg_step; rw [hs14_pc]; rfl)
    (by simp only [MachineState.operand]; reg_step; rw [hs14_r21]) rfl)
  have hdec1 : (1#32 : Word32) + 4294967295#32 = 0#32 := by decide
  have hb3 := (congrArg T hb2).trans (step_cmp_w32 P demoParams profile tid1 O _ .lt false 6 (.register 48)
    (.immediate (.bits 32 2)) 0#32 2#32
    (by reg_step; exact hs14_st) (by reg_step; rw [hs14_pc]; rfl)
    (by simp only [MachineState.operand]; reg_simp; rw [hdec1]) rfl)
  have hb4 := (congrArg T hb3).trans (step_shared_load_imm_forward P demoParams profile tid1 O _ 38 4
    (by decide) (by decide) stale
    (by reg_step; exact hs14_st) (by reg_step; rw [hs14_pc]; rfl) (by reg_step; rw [hs14_q]; exact hO2))
  have hb5 := (congrArg T hb4).trans (step_add_w32 P demoParams profile tid1 O _ 50 (.register 38) (.register 37)
    stale a0 (by reg_step; exact hs14_st) (by reg_step; rw [hs14_pc]; rfl)
    (by simp only [MachineState.operand]; reg_step)
    (by simp only [MachineState.operand]; reg_step))
  have hb6 := (congrArg T hb5).trans (step_branch_guard P demoParams profile tid1 O _ 6 48 true
    (by reg_step; exact hs14_st) (by reg_step; rw [hs14_pc]; rfl) (by reg_step))
  have hb7 := (congrArg T hb6).trans (step_globalOut_store P demoParams profile tid1 O _ 50 53
    (by decide) (by decide) (by decide) (stale + a0)
    (by reg_step; exact hs14_st) (by reg_step)
    (by reg_step) (by reg_step; exact hs14_r53))
  have hb8 := (congrArg T hb7).trans (step_exit P demoParams profile tid1 O _
    (by reg_step; exact hs14_st) (by reg_step))
  dsimp only
  rw [show (22 : Nat) = 14 + 8 from rfl, run_add_eq_runFrom,
    show runFrom P tid1 profile demoParams O _ 8 = _ from hb8]
  refine ⟨rfl, ?_⟩
  simp [MachineState.write, MachineState.advance, MachineState.emitMemory,
    hs14_ev, hs14_inst, buggyConsumerDemoEvents, loadSharedU32Event, storeGlobalU32Event, exitEvent, thread]

end Cutlass.Bug0018PipelineTail
