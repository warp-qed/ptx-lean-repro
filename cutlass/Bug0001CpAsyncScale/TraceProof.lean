import cutlass.Bug0001CpAsyncScale.StepRules

namespace Cutlass.Bug0001CpAsyncScale
open PTX.Model
set_option maxHeartbeats 400000

local macro "reg_step" : tactic =>
  `(tactic| (simp only [write_registers, advance_registers, emitMemory_registers, emitKinds_registers,
    put_self, put_ne, ne_eq, Nat.reduceEqDiff, not_false_eq_true]; try rfl))

theorem tick_of_exited (P : List Instruction) (p : Params) (profile : MachineProfile)
    (t : Tid) (O : Oracle) (s : MachineState) (hs : s.status = .exited) :
    MachineState.tick P geometry (coord t) profile (memory p) O s = s := by
  simp [MachineState.tick, hs]

theorem run_add_of_exited (P : List Instruction) (p : Params) (profile : MachineProfile)
    (t : Tid) (O : Oracle) (n k : Nat)
    (hs : (MachineState.run P geometry (coord t) profile (memory p) O n).status = .exited) :
    MachineState.run P geometry (coord t) profile (memory p) O (n + k) =
      MachineState.run P geometry (coord t) profile (memory p) O n := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change MachineState.tick P geometry (coord t) profile (memory p) O
      (MachineState.run P geometry (coord t) profile (memory p) O (n + k)) = _
    rw [ih]
    exact tick_of_exited P p profile t O _ hs

-- Canonical event constructors
def startEvent (t : Tid) : Event SymbolicByte :=
  ⟨.program ⟨thread t, 0, 0, 0⟩, .threadStart⟩

def paramEvent64 (t : Tid) (inst off : Nat) (hoff : off + 8 ≤ 24) (v : BitVec 64) :
    Event SymbolicByte :=
  ⟨.program ⟨thread t, inst, 0, 0⟩,
   .memory ⟨.gpuThread (thread t), .load, ⟨.weak, none, .generic⟩,
     some (paramAccess64 off hoff v), none⟩⟩

def loadGlobalEvent (p : Params) (t : Tid) (buf : Buffer) (slot : Tid)
    (hb : p.base buf + 16 ≤ 2 ^ 64) (inst : Nat) (v : Word32) : Event SymbolicByte :=
  ⟨.program ⟨thread t, inst, 0, 0⟩,
   .memory ⟨.gpuThread (thread t), .load, ⟨.weak, none, .generic⟩,
     some (globalAccessU32 p buf slot hb v), none⟩⟩

def storeSharedEvent (t slot : Tid) (inst : Nat) (v : Word32) : Event SymbolicByte :=
  ⟨.program ⟨thread t, inst, 0, 0⟩,
   .memory ⟨.gpuThread (thread t), .store, ⟨.weak, none, .generic⟩,
     none, some (sharedAccessU32 slot v)⟩⟩

def cpAsyncIssueEvent (t : Tid) (inst : Nat) : Event SymbolicByte :=
  ⟨.program ⟨thread t, inst, 0, 0⟩, .asyncIssue ⟨⟨thread t, inst, 0⟩, .group .copy⟩⟩

def cpAsyncLoadEvent (p : Params) (t : Tid) (buf : Buffer) (slot : Tid)
    (hb : p.base buf + 16 ≤ 2 ^ 64) (inst : Nat) (bs : Fin 4 → SymbolicByte) : Event SymbolicByte :=
  ⟨.asynchronous (thread t) inst 0 0,
   .memory ⟨.gpuThread (thread t), .load, ⟨.weak, none, .generic⟩,
     some (globalAccessBytes4 p buf slot hb bs), none⟩⟩

def cpAsyncStoreEvent (t slot : Tid) (inst : Nat) (bs : Fin 4 → SymbolicByte) : Event SymbolicByte :=
  ⟨.asynchronous (thread t) inst 0 1,
   .memory ⟨.gpuThread (thread t), .store, ⟨.weak, none, .generic⟩,
     none, some (sharedAccessBytes4 slot bs)⟩⟩

def commitEvent (t : Tid) (inst : Nat) : Event SymbolicByte :=
  ⟨.program ⟨thread t, inst, 0, 0⟩, .asyncCommit .copy⟩

def waitEvent (t : Tid) (inst : Nat) : Event SymbolicByte :=
  ⟨.program ⟨thread t, inst, 0, 0⟩, .asyncWait ⟨.copy, 0, .full⟩⟩

def barArriveEvent (t : Tid) (inst : Nat) : Event SymbolicByte :=
  ⟨.program ⟨thread t, inst, 0, 0⟩, .barrierArrive ⟨0, none, true⟩⟩

def barReturnEvent (t : Tid) (inst : Nat) : Event SymbolicByte :=
  ⟨.program ⟨thread t, inst, 1, 1⟩, .barrierReturn ⟨0, none, true⟩⟩

def loadSharedEvent (t slot : Tid) (inst : Nat) (v : Word32) : Event SymbolicByte :=
  ⟨.program ⟨thread t, inst, 0, 0⟩,
   .memory ⟨.gpuThread (thread t), .load, ⟨.weak, none, .generic⟩,
     some (sharedAccessU32 slot v), none⟩⟩

def storeGlobalEvent (p : Params) (t : Tid) (buf : Buffer) (slot : Tid)
    (hb : p.base buf + 16 ≤ 2 ^ 64) (inst : Nat) (v : Word32) : Event SymbolicByte :=
  ⟨.program ⟨thread t, inst, 0, 0⟩,
   .memory ⟨.gpuThread (thread t), .store, ⟨.weak, none, .generic⟩,
     none, some (globalAccessU32 p buf slot hb v)⟩⟩

def exitEvent (t : Tid) (inst : Nat) : Event SymbolicByte :=
  ⟨.program ⟨thread t, inst, 0, 0⟩, .threadExit⟩

def buggyThreadEvents (p : Params) (noWrap : ∀ buf, p.base buf + 16 ≤ 2 ^ 64)
    (t : Tid) (prevVal : Word32) (cpBytes : Fin 4 → SymbolicByte) (readVal : Word32) :
    List (Event SymbolicByte) :=
  [ startEvent t
  , paramEvent64 t 1 0 (by decide) (BitVec.ofNat 64 p.stage0)
  , paramEvent64 t 2 8 (by decide) (BitVec.ofNat 64 p.prevSmem)
  , paramEvent64 t 3 16 (by decide) (BitVec.ofNat 64 p.out)
  , loadGlobalEvent p t .prevSmem t (noWrap .prevSmem) 9 prevVal
  , storeSharedEvent t t 13 prevVal
  , cpAsyncIssueEvent t 15
  , cpAsyncLoadEvent p t .stage0 t (noWrap .stage0) 15 cpBytes
  , cpAsyncStoreEvent t t 15 cpBytes
  , commitEvent t 16
  , waitEvent t 17
  , barArriveEvent t 18
  , barReturnEvent t 18
  , loadSharedEvent t (peerTid t) 21 readVal
  , storeGlobalEvent p t .out (peerTid t) (noWrap .out) 24 readVal
  , exitEvent t 25 ]

def fixedThreadEventsLow (p : Params) (noWrap : ∀ buf, p.base buf + 16 ≤ 2 ^ 64)
    (t : Tid) (prevVal : Word32) (cpBytes : Fin 4 → SymbolicByte) (readVal : Word32) :
    List (Event SymbolicByte) :=
  [ startEvent t
  , paramEvent64 t 1 0 (by decide) (BitVec.ofNat 64 p.stage0)
  , paramEvent64 t 2 8 (by decide) (BitVec.ofNat 64 p.prevSmem)
  , paramEvent64 t 3 16 (by decide) (BitVec.ofNat 64 p.out)
  , loadGlobalEvent p t .prevSmem t (noWrap .prevSmem) 9 prevVal
  , storeSharedEvent t t 13 prevVal
  , cpAsyncIssueEvent t 21
  , cpAsyncLoadEvent p t .stage0 t (noWrap .stage0) 21 cpBytes
  , cpAsyncStoreEvent t t 21 cpBytes
  , commitEvent t 22
  , waitEvent t 23
  , barArriveEvent t 25
  , barReturnEvent t 25
  , loadSharedEvent t (peerTid t) 29 readVal
  , storeGlobalEvent p t .out (peerTid t) (noWrap .out) 34 readVal
  , exitEvent t 35 ]

def fixedThreadEventsHigh (p : Params) (noWrap : ∀ buf, p.base buf + 16 ≤ 2 ^ 64)
    (t : Tid) (prevVal readVal : Word32) :
    List (Event SymbolicByte) :=
  [ startEvent t
  , paramEvent64 t 1 0 (by decide) (BitVec.ofNat 64 p.stage0)
  , paramEvent64 t 2 8 (by decide) (BitVec.ofNat 64 p.prevSmem)
  , paramEvent64 t 3 16 (by decide) (BitVec.ofNat 64 p.out)
  , loadGlobalEvent p t .prevSmem t (noWrap .prevSmem) 9 prevVal
  , storeSharedEvent t t 13 prevVal
  , barArriveEvent t 17
  , barReturnEvent t 17
  , loadSharedEvent t (peerTid t) 21 readVal
  , storeGlobalEvent p t .out (peerTid t) (noWrap .out) 26 readVal
  , exitEvent t 27 ]

def fixedThreadEvents (p : Params) (noWrap : ∀ buf, p.base buf + 16 ≤ 2 ^ 64)
    (t : Tid) (prevVal : Word32) (cpBytes : Fin 4 → SymbolicByte) (readVal : Word32) :
    List (Event SymbolicByte) :=
  if t.val < 2 then fixedThreadEventsLow p noWrap t prevVal cpBytes readVal
  else fixedThreadEventsHigh p noWrap t prevVal readVal

-- Step-by-step forward execution of `buggyProgram` (25 steps)
theorem buggy_run_forward (p : Params) (profile : MachineProfile)
    (noWrap : ∀ buf, p.base buf + 16 ≤ 2 ^ 64)
    (aligned : ∀ buf, p.base buf % 4 = 0)
    (disjoint : ∀ first last, first ≠ last →
      p.base first + 16 ≤ p.base last ∨ p.base last + 16 ≤ p.base first)
    (t : Tid) (O : Oracle)
    (prevVal : Word32) (cpBytes : Fin 4 → SymbolicByte) (readVal : Word32)
    (hO0 : O 0 = .scalar (.bits 32 prevVal))
    (hO1 : O 1 = .bytes 4 cpBytes)
    (hO2 : O 2 = .scalar (.bits 32 readVal)) :
    let final := MachineState.run buggyProgram geometry (coord t) profile (memory p) O 25
    final.status = .exited ∧
    final.events = buggyThreadEvents p noWrap t prevVal cpBytes readVal := by
  let T := MachineState.tick buggyProgram geometry (coord t) profile (memory p) O
  have h0 : MachineState.run buggyProgram geometry (coord t) profile (memory p) O 0 =
      MachineState.initial geometry (coord t) := rfl
  have h1 := (congrArg T h0).trans (step_param_load buggyProgram p profile t O _ .stage0 11 rfl rfl)
  have h2 := (congrArg T h1).trans (step_param_load buggyProgram p profile t O _ .prevSmem 12 rfl rfl)
  have h3 := (congrArg T h2).trans (step_param_load buggyProgram p profile t O _ .out 13 rfl rfl)
  have h4 := (congrArg T h3).trans (step_cvta_global buggyProgram p profile t O _ 14 13 _ rfl rfl (by reg_step))
  have h5 := (congrArg T h4).trans (step_cvta_global buggyProgram p profile t O _ 15 12 _ rfl rfl (by reg_step))
  have h6 := (congrArg T h5).trans (step_mov_u32_tidX buggyProgram p profile t O _ 2 rfl rfl)
  have h7 := (congrArg T h6).trans (step_mul_wide_u32_imm buggyProgram p profile t O _ 16 2 _ 4 rfl rfl (by reg_step))
  rw [tid_wide_mul_4] at h7
  have h8 := (congrArg T h7).trans (step_add_s64 buggyProgram p profile t O _ 17 15 16 _ _ rfl rfl (by reg_step) (by reg_step))
  rw [base_add_offset] at h8
  have h9 := (congrArg T h8).trans (step_ld_global_u32 buggyProgram p profile noWrap aligned disjoint t O _ 3 17 .prevSmem t prevVal
    rfl rfl (by reg_step) (by simpa [write_query, advance_query, emitMemory_query, MachineState.initial] using hO0))
  have h10 := (congrArg T h9).trans (step_shl_b32_imm buggyProgram p profile t O _ 4 2 _ 2 rfl rfl (by reg_step))
  rw [tid_shl_32_2] at h10
  have h11 := (congrArg T h10).trans (step_mov_u32_imm buggyProgram p profile t O _ 5 0 rfl rfl)
  have h12 := (congrArg T h11).trans (step_add_s32 buggyProgram p profile t O _ 1 5 4 _ _ rfl rfl (by reg_step) (by reg_step))
  rw [tid_zero_add_32] at h12
  have h13 := (congrArg T h12).trans (step_st_shared_u32 buggyProgram p profile t O _ 3 1 t prevVal rfl rfl (by reg_step) (by reg_step))
  have h14 := (congrArg T h13).trans (step_add_s64 buggyProgram p profile t O _ 10 11 16 _ _ rfl rfl (by reg_step) (by reg_step))
  rw [base_add_offset] at h14
  have h15 := (congrArg T h14).trans (step_cp_async_b4 buggyProgram p profile noWrap aligned disjoint t O _ 10 1 .stage0 t cpBytes
    rfl rfl (by reg_step) (by reg_step) (by simpa [write_query, advance_query, emitMemory_query, MachineState.initial] using hO1))
  have h16 := (congrArg T h15).trans (step_async_commit_copy buggyProgram p profile t O _ rfl rfl)
  have h17 := (congrArg T h16).trans (step_async_wait_copy_0 buggyProgram p profile t O _ rfl rfl)
  have h18 := (congrArg T h17).trans (step_bar_sync_0 buggyProgram p profile t O _ rfl rfl)
  have h19 := (congrArg T h18).trans (step_xor_b32_imm buggyProgram p profile t O _ 6 4 _ 8 rfl rfl (by reg_step))
  rw [tid_xor_32_8] at h19
  have h20 := (congrArg T h19).trans (step_add_s32 buggyProgram p profile t O _ 7 5 6 _ _ rfl rfl (by reg_step) (by reg_step))
  rw [tid_zero_add_32] at h20
  have h21 := (congrArg T h20).trans (step_ld_shared_u32 buggyProgram p profile t O _ 8 7 (peerTid t) readVal
    rfl rfl (by reg_step) (by simpa [write_query, advance_query, emitMemory_query, emitKinds_query, MachineState.initial] using hO2))
  have h22 := (congrArg T h21).trans (step_xor_b64_imm buggyProgram p profile t O _ 18 16 _ 8 rfl rfl (by reg_step))
  rw [tid_xor_64_8] at h22
  have h23 := (congrArg T h22).trans (step_add_s64 buggyProgram p profile t O _ 19 14 18 _ _ rfl rfl (by reg_step) (by reg_step))
  rw [base_add_offset] at h23
  have h24 := (congrArg T h23).trans (step_st_global_u32 buggyProgram p profile noWrap aligned disjoint t O _ 8 19 .out (peerTid t) readVal
    rfl rfl (by reg_step) (by reg_step))
  have h25 := (congrArg T h24).trans (step_exit buggyProgram p profile t O _ rfl rfl)
  have h25' : MachineState.run buggyProgram geometry (coord t) profile (memory p) O 25 = _ := h25
  change (MachineState.run buggyProgram geometry (coord t) profile (memory p) O 25).status = .exited ∧
    (MachineState.run buggyProgram geometry (coord t) profile (memory p) O 25).events = _
  rw [h25']
  refine ⟨rfl, ?_⟩
  simp only [write_events, advance_events, emitMemory_events, emitKinds_events_one, emitKinds_events_two,
    write_instruction, advance_instruction, emitMemory_instruction, emitKinds_instruction,
    MachineState.initial, cpAsyncEvents, List.cons_append, List.nil_append,
    buggyThreadEvents, startEvent, paramEvent64, loadGlobalEvent, storeSharedEvent,
    cpAsyncIssueEvent, cpAsyncLoadEvent, cpAsyncStoreEvent, commitEvent, waitEvent,
    barArriveEvent, barReturnEvent, loadSharedEvent, storeGlobalEvent, exitEvent,
    Params.base, Buffer.alloc, thread]

-- Forward execution of `fixedProgram` (35 steps for all threads; `t ≥ 2` exits at step 27 and idles)
theorem fixed_run_forward (p : Params) (profile : MachineProfile)
    (noWrap : ∀ buf, p.base buf + 16 ≤ 2 ^ 64)
    (aligned : ∀ buf, p.base buf % 4 = 0)
    (disjoint : ∀ first last, first ≠ last →
      p.base first + 16 ≤ p.base last ∨ p.base last + 16 ≤ p.base first)
    (t : Tid) (O : Oracle)
    (prevVal : Word32) (cpBytes : Fin 4 → SymbolicByte) (readVal : Word32)
    (hO0 : O 0 = .scalar (.bits 32 prevVal))
    (hOcp : t.val < 2 → O 1 = .bytes 4 cpBytes)
    (hOread : O (if t.val < 2 then 2 else 1) = .scalar (.bits 32 readVal)) :
    let final := MachineState.run fixedProgram geometry (coord t) profile (memory p) O 35
    final.status = .exited ∧
    final.events = fixedThreadEvents p noWrap t prevVal cpBytes readVal := by
  let T := MachineState.tick fixedProgram geometry (coord t) profile (memory p) O
  have h0 : MachineState.run fixedProgram geometry (coord t) profile (memory p) O 0 =
      MachineState.initial geometry (coord t) := rfl
  have h1 := (congrArg T h0).trans (step_param_load fixedProgram p profile t O _ .stage0 20 rfl rfl)
  have h2 := (congrArg T h1).trans (step_param_load fixedProgram p profile t O _ .prevSmem 22 rfl rfl)
  have h3 := (congrArg T h2).trans (step_param_load fixedProgram p profile t O _ .out 21 rfl rfl)
  have h4 := (congrArg T h3).trans (step_mov_u32_tidX fixedProgram p profile t O _ 3 rfl rfl)
  have h5 := (congrArg T h4).trans (step_cvt_u64_u32 fixedProgram p profile t O _ 19 3 _ rfl rfl (by reg_step))
  rw [tid_u32_to_u64] at h5
  have h6 := (congrArg T h5).trans (step_cvta_global fixedProgram p profile t O _ 23 22 _ rfl rfl (by reg_step))
  have h7 := (congrArg T h6).trans (step_mul_wide_u32_imm fixedProgram p profile t O _ 24 3 _ 4 rfl rfl (by reg_step))
  rw [tid_wide_mul_4] at h7
  have h8 := (congrArg T h7).trans (step_add_s64 fixedProgram p profile t O _ 25 23 24 _ _ rfl rfl (by reg_step) (by reg_step))
  rw [base_add_offset] at h8
  have h9 := (congrArg T h8).trans (step_ld_global_u32 fixedProgram p profile noWrap aligned disjoint t O _ 4 25 .prevSmem t prevVal
    rfl rfl (by reg_step) (by simpa [write_query, advance_query, emitMemory_query, MachineState.initial] using hO0))
  have h10 := (congrArg T h9).trans (step_shl_b32_imm fixedProgram p profile t O _ 5 3 _ 2 rfl rfl (by reg_step))
  rw [tid_shl_32_2] at h10
  have h11 := (congrArg T h10).trans (step_mov_u32_imm fixedProgram p profile t O _ 6 0 rfl rfl)
  have h12 := (congrArg T h11).trans (step_add_s32 fixedProgram p profile t O _ 7 6 5 _ _ rfl rfl (by reg_step) (by reg_step))
  rw [tid_zero_add_32] at h12
  have h13 := (congrArg T h12).trans (step_st_shared_u32 fixedProgram p profile t O _ 4 7 t prevVal rfl rfl (by reg_step) (by reg_step))
  have h14 := (congrArg T h13).trans (step_setp_gt_u32_imm fixedProgram p profile t O _ 1 3 _ 1 rfl rfl (by reg_step))
  rw [tid_gt_1_eq] at h14
  by_cases hlow : t.val < 2
  · have hdec : decide (2 ≤ t.val) = false := decide_eq_false (by omega)
    have hO2 : O 2 = .scalar (.bits 32 readVal) := by simpa [hlow] using hOread
    have h15 := (congrArg T h14).trans (step_branch_not_taken fixedProgram p profile t O _ 1 23 rfl rfl (by reg_step; rw [hdec]))
    have h16 := (congrArg T h15).trans (step_cvt_u32_u64 fixedProgram p profile t O _ 9 19 _ rfl rfl (by reg_step))
    rw [tid_u64_to_u32] at h16
    have h17 := (congrArg T h16).trans (step_shl_b32_imm fixedProgram p profile t O _ 10 9 _ 2 rfl rfl (by reg_step))
    rw [tid_shl_32_2] at h17
    have h18 := (congrArg T h17).trans (step_add_s32 fixedProgram p profile t O _ 8 10 6 _ _ rfl rfl (by reg_step) (by reg_step))
    rw [tid_add_zero_32] at h18
    have h19 := (congrArg T h18).trans (step_shl_b64_imm fixedProgram p profile t O _ 27 19 _ 2 rfl rfl (by reg_step))
    rw [tid_shl_64_2] at h19
    have h20 := (congrArg T h19).trans (step_add_s64 fixedProgram p profile t O _ 26 20 27 _ _ rfl rfl (by reg_step) (by reg_step))
    rw [base_add_offset] at h20
    have h21 := (congrArg T h20).trans (step_cp_async_b4 fixedProgram p profile noWrap aligned disjoint t O _ 26 8 .stage0 t cpBytes
      rfl rfl (by reg_step) (by reg_step)
      (by simpa [write_query, advance_query, emitMemory_query, MachineState.initial] using hOcp hlow))
    have h22 := (congrArg T h21).trans (step_async_commit_copy fixedProgram p profile t O _ rfl rfl)
    have h23 := (congrArg T h22).trans (step_async_wait_copy_0 fixedProgram p profile t O _ rfl rfl)
    have h24 := (congrArg T h23).trans (step_cvt_u32_u64 fixedProgram p profile t O _ 12 19 _ rfl rfl (by reg_step))
    rw [tid_u64_to_u32] at h24
    have h25 := (congrArg T h24).trans (step_bar_sync_0 fixedProgram p profile t O _ rfl rfl)
    have h26 := (congrArg T h25).trans (step_shl_b32_imm fixedProgram p profile t O _ 13 12 _ 2 rfl rfl (by reg_step))
    rw [tid_shl_32_2] at h26
    have h27 := (congrArg T h26).trans (step_xor_b32_imm fixedProgram p profile t O _ 14 13 _ 8 rfl rfl (by reg_step))
    rw [tid_xor_32_8] at h27
    have h28 := (congrArg T h27).trans (step_add_s32 fixedProgram p profile t O _ 16 6 14 _ _ rfl rfl (by reg_step) (by reg_step))
    rw [tid_zero_add_32] at h28
    have h29 := (congrArg T h28).trans (step_ld_shared_u32 fixedProgram p profile t O _ 17 16 (peerTid t) readVal
      rfl rfl (by reg_step)
      (by simpa [write_query, advance_query, emitMemory_query, emitKinds_query, MachineState.initial] using hO2))
    have h30 := (congrArg T h29).trans (step_cvta_global fixedProgram p profile t O _ 28 21 _ rfl rfl (by reg_step))
    have h31 := (congrArg T h30).trans (step_mul_wide_u32_imm fixedProgram p profile t O _ 29 12 _ 4 rfl rfl (by reg_step))
    rw [tid_wide_mul_4] at h31
    have h32 := (congrArg T h31).trans (step_xor_b64_imm fixedProgram p profile t O _ 30 29 _ 8 rfl rfl (by reg_step))
    rw [tid_xor_64_8] at h32
    have h33 := (congrArg T h32).trans (step_add_s64 fixedProgram p profile t O _ 31 28 30 _ _ rfl rfl (by reg_step) (by reg_step))
    rw [base_add_offset] at h33
    have h34 := (congrArg T h33).trans (step_st_global_u32 fixedProgram p profile noWrap aligned disjoint t O _ 17 31 .out (peerTid t) readVal
      rfl rfl (by reg_step) (by reg_step))
    have h35 := (congrArg T h34).trans (step_exit fixedProgram p profile t O _ rfl rfl)
    have h35' : MachineState.run fixedProgram geometry (coord t) profile (memory p) O 35 = _ := h35
    change (MachineState.run fixedProgram geometry (coord t) profile (memory p) O 35).status = .exited ∧
      (MachineState.run fixedProgram geometry (coord t) profile (memory p) O 35).events = _
    rw [h35']
    refine ⟨rfl, ?_⟩
    simp only [write_events, advance_events, emitMemory_events, emitKinds_events_one, emitKinds_events_two,
      write_instruction, advance_instruction, emitMemory_instruction, emitKinds_instruction,
      MachineState.initial, cpAsyncEvents, List.cons_append, List.nil_append,
      fixedThreadEvents, hlow, ↓reduceIte, fixedThreadEventsLow, startEvent, paramEvent64,
      loadGlobalEvent, storeSharedEvent, cpAsyncIssueEvent, cpAsyncLoadEvent, cpAsyncStoreEvent,
      commitEvent, waitEvent, barArriveEvent, barReturnEvent, loadSharedEvent, storeGlobalEvent,
      exitEvent, Params.base, Buffer.alloc, thread]
  · have hdec : decide (2 ≤ t.val) = true := decide_eq_true (by omega)
    have hO1 : O 1 = .scalar (.bits 32 readVal) := by simpa [hlow] using hOread
    have h15 := (congrArg T h14).trans (step_branch_taken fixedProgram p profile t O _ 1 23 rfl rfl (by reg_step; rw [hdec]))
    have h16 := (congrArg T h15).trans (step_cvt_u32_u64 fixedProgram p profile t O _ 12 19 _ rfl rfl (by reg_step))
    rw [tid_u64_to_u32] at h16
    have h17 := (congrArg T h16).trans (step_bar_sync_0 fixedProgram p profile t O _ rfl rfl)
    have h18 := (congrArg T h17).trans (step_shl_b32_imm fixedProgram p profile t O _ 13 12 _ 2 rfl rfl (by reg_step))
    rw [tid_shl_32_2] at h18
    have h19 := (congrArg T h18).trans (step_xor_b32_imm fixedProgram p profile t O _ 14 13 _ 8 rfl rfl (by reg_step))
    rw [tid_xor_32_8] at h19
    have h20 := (congrArg T h19).trans (step_add_s32 fixedProgram p profile t O _ 16 6 14 _ _ rfl rfl (by reg_step) (by reg_step))
    rw [tid_zero_add_32] at h20
    have h21 := (congrArg T h20).trans (step_ld_shared_u32 fixedProgram p profile t O _ 17 16 (peerTid t) readVal
      rfl rfl (by reg_step)
      (by simpa [write_query, advance_query, emitMemory_query, emitKinds_query, MachineState.initial] using hO1))
    have h22 := (congrArg T h21).trans (step_cvta_global fixedProgram p profile t O _ 28 21 _ rfl rfl (by reg_step))
    have h23 := (congrArg T h22).trans (step_mul_wide_u32_imm fixedProgram p profile t O _ 29 12 _ 4 rfl rfl (by reg_step))
    rw [tid_wide_mul_4] at h23
    have h24 := (congrArg T h23).trans (step_xor_b64_imm fixedProgram p profile t O _ 30 29 _ 8 rfl rfl (by reg_step))
    rw [tid_xor_64_8] at h24
    have h25 := (congrArg T h24).trans (step_add_s64 fixedProgram p profile t O _ 31 28 30 _ _ rfl rfl (by reg_step) (by reg_step))
    rw [base_add_offset] at h25
    have h26 := (congrArg T h25).trans (step_st_global_u32 fixedProgram p profile noWrap aligned disjoint t O _ 17 31 .out (peerTid t) readVal
      rfl rfl (by reg_step) (by reg_step))
    have h27 := (congrArg T h26).trans (step_exit fixedProgram p profile t O _ rfl rfl)
    have h27' : MachineState.run fixedProgram geometry (coord t) profile (memory p) O 27 = _ := h27
    have h27_ex : (MachineState.run fixedProgram geometry (coord t) profile (memory p) O 27).status = .exited := by
      rw [h27']
    have h35 : MachineState.run fixedProgram geometry (coord t) profile (memory p) O 35 =
        MachineState.run fixedProgram geometry (coord t) profile (memory p) O 27 :=
      run_add_of_exited fixedProgram p profile t O 27 8 h27_ex
    change (MachineState.run fixedProgram geometry (coord t) profile (memory p) O 35).status = .exited ∧
      (MachineState.run fixedProgram geometry (coord t) profile (memory p) O 35).events = _
    rw [h35, h27']
    refine ⟨rfl, ?_⟩
    simp only [write_events, advance_events, emitMemory_events, emitKinds_events_two,
      write_instruction, advance_instruction, emitMemory_instruction, emitKinds_instruction,
      MachineState.initial, List.cons_append, List.nil_append,
      fixedThreadEvents, hlow, ↓reduceIte, fixedThreadEventsHigh, startEvent, paramEvent64,
      loadGlobalEvent, storeSharedEvent, barArriveEvent, barReturnEvent, loadSharedEvent,
      storeGlobalEvent, exitEvent, Params.base, Buffer.alloc, thread]

-- Backward extraction for `fixedProgram`: any `Complete` run recovers exact oracle values and event list
theorem fixed_run_backward (p : Params) (profile : MachineProfile)
    (noWrap : ∀ buf, p.base buf + 16 ≤ 2 ^ 64)
    (aligned : ∀ buf, p.base buf % 4 = 0)
    (disjoint : ∀ first last, first ≠ last →
      p.base first + 16 ≤ p.base last ∨ p.base last + 16 ≤ p.base first)
    (t : Tid) (O : Oracle) (steps : Nat)
    (hex : (MachineState.run fixedProgram geometry (coord t) profile (memory p) O steps).status = .exited) :
    ∃ (prevVal : Word32) (cpBytes : Fin 4 → SymbolicByte) (readVal : Word32),
      O 0 = .scalar (.bits 32 prevVal) ∧
      (t.val < 2 → O 1 = .bytes 4 cpBytes) ∧
      O (if t.val < 2 then 2 else 1) = .scalar (.bits 32 readVal) ∧
      (MachineState.run fixedProgram geometry (coord t) profile (memory p) O steps).events =
        fixedThreadEvents p noWrap t prevVal cpBytes readVal := by
  let T := MachineState.tick fixedProgram geometry (coord t) profile (memory p) O
  have h0 : MachineState.run fixedProgram geometry (coord t) profile (memory p) O 0 =
      MachineState.initial geometry (coord t) := rfl
  have h1 := (congrArg T h0).trans (step_param_load fixedProgram p profile t O _ .stage0 20 rfl rfl)
  have h2 := (congrArg T h1).trans (step_param_load fixedProgram p profile t O _ .prevSmem 22 rfl rfl)
  have h3 := (congrArg T h2).trans (step_param_load fixedProgram p profile t O _ .out 21 rfl rfl)
  have h4 := (congrArg T h3).trans (step_mov_u32_tidX fixedProgram p profile t O _ 3 rfl rfl)
  have h5 := (congrArg T h4).trans (step_cvt_u64_u32 fixedProgram p profile t O _ 19 3 _ rfl rfl (by reg_step))
  rw [tid_u32_to_u64] at h5
  have h6 := (congrArg T h5).trans (step_cvta_global fixedProgram p profile t O _ 23 22 _ rfl rfl (by reg_step))
  have h7 := (congrArg T h6).trans (step_mul_wide_u32_imm fixedProgram p profile t O _ 24 3 _ 4 rfl rfl (by reg_step))
  rw [tid_wide_mul_4] at h7
  have h8 := (congrArg T h7).trans (step_add_s64 fixedProgram p profile t O _ 25 23 24 _ _ rfl rfl (by reg_step) (by reg_step))
  rw [base_add_offset] at h8
  have h8' : MachineState.run fixedProgram geometry (coord t) profile (memory p) O 8 = _ := h8
  have hlt8 : 8 < steps :=
    MachineState.running_index_before_exit fixedProgram geometry (coord t) profile (memory p) O steps 8 hex
      (by rw [h8']; rfl)
  obtain ⟨next9, hev9, _⟩ := MachineState.run_unconditional_load_success_of_exit
    fixedProgram geometry (coord t) profile (memory p) O steps 8
    ⟨.unsigned .w32, .global, ⟨.weak, none, .generic⟩, 4, ⟨.register 25, 0⟩⟩
    hex hlt8 (by rw [h8']; rfl) (by rw [h8']; rfl)
  obtain ⟨prevVal, hO0', _⟩ := ld_global_u32_backward p noWrap aligned disjoint t O _ next9 4 25 .prevSmem t
    (by rw [h8']; reg_step) hev9
  have hO0 : O 0 = .scalar (.bits 32 prevVal) := by
    simpa [h8', write_query, advance_query, emitMemory_query, MachineState.initial] using hO0'
  have h9 := (congrArg T h8).trans (step_ld_global_u32 fixedProgram p profile noWrap aligned disjoint t O _ 4 25 .prevSmem t prevVal
    rfl rfl (by reg_step) (by simpa [write_query, advance_query, emitMemory_query, MachineState.initial] using hO0))
  have h10 := (congrArg T h9).trans (step_shl_b32_imm fixedProgram p profile t O _ 5 3 _ 2 rfl rfl (by reg_step))
  rw [tid_shl_32_2] at h10
  have h11 := (congrArg T h10).trans (step_mov_u32_imm fixedProgram p profile t O _ 6 0 rfl rfl)
  have h12 := (congrArg T h11).trans (step_add_s32 fixedProgram p profile t O _ 7 6 5 _ _ rfl rfl (by reg_step) (by reg_step))
  rw [tid_zero_add_32] at h12
  have h13 := (congrArg T h12).trans (step_st_shared_u32 fixedProgram p profile t O _ 4 7 t prevVal rfl rfl (by reg_step) (by reg_step))
  have h14 := (congrArg T h13).trans (step_setp_gt_u32_imm fixedProgram p profile t O _ 1 3 _ 1 rfl rfl (by reg_step))
  rw [tid_gt_1_eq] at h14
  by_cases hlow : t.val < 2
  · have hdec : decide (2 ≤ t.val) = false := decide_eq_false (by omega)
    have h15 := (congrArg T h14).trans (step_branch_not_taken fixedProgram p profile t O _ 1 23 rfl rfl (by reg_step; rw [hdec]))
    have h16 := (congrArg T h15).trans (step_cvt_u32_u64 fixedProgram p profile t O _ 9 19 _ rfl rfl (by reg_step))
    rw [tid_u64_to_u32] at h16
    have h17 := (congrArg T h16).trans (step_shl_b32_imm fixedProgram p profile t O _ 10 9 _ 2 rfl rfl (by reg_step))
    rw [tid_shl_32_2] at h17
    have h18 := (congrArg T h17).trans (step_add_s32 fixedProgram p profile t O _ 8 10 6 _ _ rfl rfl (by reg_step) (by reg_step))
    rw [tid_add_zero_32] at h18
    have h19 := (congrArg T h18).trans (step_shl_b64_imm fixedProgram p profile t O _ 27 19 _ 2 rfl rfl (by reg_step))
    rw [tid_shl_64_2] at h19
    have h20 := (congrArg T h19).trans (step_add_s64 fixedProgram p profile t O _ 26 20 27 _ _ rfl rfl (by reg_step) (by reg_step))
    rw [base_add_offset] at h20
    have h20' : MachineState.run fixedProgram geometry (coord t) profile (memory p) O 20 = _ := h20
    have hlt20 : 20 < steps :=
      MachineState.running_index_before_exit fixedProgram geometry (coord t) profile (memory p) O steps 20 hex
        (by rw [h20']; rfl)
    obtain ⟨next21, hev21, _⟩ := MachineState.run_unconditional_opcode_success_of_exit
      fixedProgram geometry (coord t) profile (memory p) O steps 20
      (.cpAsync ⟨.b4, .all, ⟨.register 26, 0⟩, ⟨.register 8, 0⟩, .full⟩)
      hex hlt20 (by rw [h20']; rfl) (by rw [h20']; rfl)
    obtain ⟨cpBytes, hO1', _⟩ := cp_async_b4_backward p noWrap aligned disjoint t O _ next21 26 8 .stage0 t
      (by rw [h20']; reg_step) (by rw [h20']; reg_step) hev21
    have hO1 : O 1 = .bytes 4 cpBytes := by
      simpa [h20', write_query, advance_query, emitMemory_query, MachineState.initial] using hO1'
    have h21 := (congrArg T h20).trans (step_cp_async_b4 fixedProgram p profile noWrap aligned disjoint t O _ 26 8 .stage0 t cpBytes
      rfl rfl (by reg_step) (by reg_step)
      (by simpa [write_query, advance_query, emitMemory_query, MachineState.initial] using hO1))
    have h22 := (congrArg T h21).trans (step_async_commit_copy fixedProgram p profile t O _ rfl rfl)
    have h23 := (congrArg T h22).trans (step_async_wait_copy_0 fixedProgram p profile t O _ rfl rfl)
    have h24 := (congrArg T h23).trans (step_cvt_u32_u64 fixedProgram p profile t O _ 12 19 _ rfl rfl (by reg_step))
    rw [tid_u64_to_u32] at h24
    have h25 := (congrArg T h24).trans (step_bar_sync_0 fixedProgram p profile t O _ rfl rfl)
    have h26 := (congrArg T h25).trans (step_shl_b32_imm fixedProgram p profile t O _ 13 12 _ 2 rfl rfl (by reg_step))
    rw [tid_shl_32_2] at h26
    have h27 := (congrArg T h26).trans (step_xor_b32_imm fixedProgram p profile t O _ 14 13 _ 8 rfl rfl (by reg_step))
    rw [tid_xor_32_8] at h27
    have h28 := (congrArg T h27).trans (step_add_s32 fixedProgram p profile t O _ 16 6 14 _ _ rfl rfl (by reg_step) (by reg_step))
    rw [tid_zero_add_32] at h28
    have h28' : MachineState.run fixedProgram geometry (coord t) profile (memory p) O 28 = _ := h28
    have hlt28 : 28 < steps :=
      MachineState.running_index_before_exit fixedProgram geometry (coord t) profile (memory p) O steps 28 hex
        (by rw [h28']; rfl)
    obtain ⟨next29, hev29, _⟩ := MachineState.run_unconditional_load_success_of_exit
      fixedProgram geometry (coord t) profile (memory p) O steps 28
      ⟨.unsigned .w32, .sharedCTA, ⟨.weak, none, .generic⟩, 17, ⟨.register 16, 0⟩⟩
      hex hlt28 (by rw [h28']; rfl) (by rw [h28']; rfl)
    obtain ⟨readVal, hO2', _⟩ := ld_shared_u32_backward p t O _ next29 17 16 (peerTid t)
      (by rw [h28']; reg_step) hev29
    have hO2 : O 2 = .scalar (.bits 32 readVal) := by
      simpa [h28', write_query, advance_query, emitMemory_query, emitKinds_query, MachineState.initial] using hO2'
    have h29 := (congrArg T h28).trans (step_ld_shared_u32 fixedProgram p profile t O _ 17 16 (peerTid t) readVal
      rfl rfl (by reg_step)
      (by simpa [write_query, advance_query, emitMemory_query, emitKinds_query, MachineState.initial] using hO2))
    have h30 := (congrArg T h29).trans (step_cvta_global fixedProgram p profile t O _ 28 21 _ rfl rfl (by reg_step))
    have h31 := (congrArg T h30).trans (step_mul_wide_u32_imm fixedProgram p profile t O _ 29 12 _ 4 rfl rfl (by reg_step))
    rw [tid_wide_mul_4] at h31
    have h32 := (congrArg T h31).trans (step_xor_b64_imm fixedProgram p profile t O _ 30 29 _ 8 rfl rfl (by reg_step))
    rw [tid_xor_64_8] at h32
    have h33 := (congrArg T h32).trans (step_add_s64 fixedProgram p profile t O _ 31 28 30 _ _ rfl rfl (by reg_step) (by reg_step))
    rw [base_add_offset] at h33
    have h34 := (congrArg T h33).trans (step_st_global_u32 fixedProgram p profile noWrap aligned disjoint t O _ 17 31 .out (peerTid t) readVal
      rfl rfl (by reg_step) (by reg_step))
    have h34' : MachineState.run fixedProgram geometry (coord t) profile (memory p) O 34 = _ := h34
    have hlt34 : 34 < steps :=
      MachineState.running_index_before_exit fixedProgram geometry (coord t) profile (memory p) O steps 34 hex
        (by rw [h34']; rfl)
    have hfwd := fixed_run_forward p profile noWrap aligned disjoint t O prevVal cpBytes readVal
      hO0 (fun _ => hO1) (by simpa [hlow] using hO2)
    have heq : MachineState.run fixedProgram geometry (coord t) profile (memory p) O steps =
        MachineState.run fixedProgram geometry (coord t) profile (memory p) O 35 := by
      have hk : steps = 35 + (steps - 35) := by omega
      rw [hk]; exact run_add_of_exited fixedProgram p profile t O 35 (steps - 35) hfwd.1
    exact ⟨prevVal, cpBytes, readVal, hO0, fun _ => hO1, by simpa [hlow] using hO2, by rw [heq]; exact hfwd.2⟩
  · have hdec : decide (2 ≤ t.val) = true := decide_eq_true (by omega)
    have h15 := (congrArg T h14).trans (step_branch_taken fixedProgram p profile t O _ 1 23 rfl rfl (by reg_step; rw [hdec]))
    have h16 := (congrArg T h15).trans (step_cvt_u32_u64 fixedProgram p profile t O _ 12 19 _ rfl rfl (by reg_step))
    rw [tid_u64_to_u32] at h16
    have h17 := (congrArg T h16).trans (step_bar_sync_0 fixedProgram p profile t O _ rfl rfl)
    have h18 := (congrArg T h17).trans (step_shl_b32_imm fixedProgram p profile t O _ 13 12 _ 2 rfl rfl (by reg_step))
    rw [tid_shl_32_2] at h18
    have h19 := (congrArg T h18).trans (step_xor_b32_imm fixedProgram p profile t O _ 14 13 _ 8 rfl rfl (by reg_step))
    rw [tid_xor_32_8] at h19
    have h20 := (congrArg T h19).trans (step_add_s32 fixedProgram p profile t O _ 16 6 14 _ _ rfl rfl (by reg_step) (by reg_step))
    rw [tid_zero_add_32] at h20
    have h20' : MachineState.run fixedProgram geometry (coord t) profile (memory p) O 20 = _ := h20
    have hlt20 : 20 < steps :=
      MachineState.running_index_before_exit fixedProgram geometry (coord t) profile (memory p) O steps 20 hex
        (by rw [h20']; rfl)
    obtain ⟨next21, hev21, _⟩ := MachineState.run_unconditional_load_success_of_exit
      fixedProgram geometry (coord t) profile (memory p) O steps 20
      ⟨.unsigned .w32, .sharedCTA, ⟨.weak, none, .generic⟩, 17, ⟨.register 16, 0⟩⟩
      hex hlt20 (by rw [h20']; rfl) (by rw [h20']; rfl)
    obtain ⟨readVal, hO1', _⟩ := ld_shared_u32_backward p t O _ next21 17 16 (peerTid t)
      (by rw [h20']; reg_step) hev21
    have hO1 : O 1 = .scalar (.bits 32 readVal) := by
      simpa [h20', write_query, advance_query, emitMemory_query, emitKinds_query, MachineState.initial] using hO1'
    have h21 := (congrArg T h20).trans (step_ld_shared_u32 fixedProgram p profile t O _ 17 16 (peerTid t) readVal
      rfl rfl (by reg_step)
      (by simpa [write_query, advance_query, emitMemory_query, emitKinds_query, MachineState.initial] using hO1))
    have h22 := (congrArg T h21).trans (step_cvta_global fixedProgram p profile t O _ 28 21 _ rfl rfl (by reg_step))
    have h23 := (congrArg T h22).trans (step_mul_wide_u32_imm fixedProgram p profile t O _ 29 12 _ 4 rfl rfl (by reg_step))
    rw [tid_wide_mul_4] at h23
    have h24 := (congrArg T h23).trans (step_xor_b64_imm fixedProgram p profile t O _ 30 29 _ 8 rfl rfl (by reg_step))
    rw [tid_xor_64_8] at h24
    have h25 := (congrArg T h24).trans (step_add_s64 fixedProgram p profile t O _ 31 28 30 _ _ rfl rfl (by reg_step) (by reg_step))
    rw [base_add_offset] at h25
    have h26 := (congrArg T h25).trans (step_st_global_u32 fixedProgram p profile noWrap aligned disjoint t O _ 17 31 .out (peerTid t) readVal
      rfl rfl (by reg_step) (by reg_step))
    have h27 := (congrArg T h26).trans (step_exit fixedProgram p profile t O _ rfl rfl)
    have h26' : MachineState.run fixedProgram geometry (coord t) profile (memory p) O 26 = _ := h26
    have h27' : MachineState.run fixedProgram geometry (coord t) profile (memory p) O 27 = _ := h27
    have hlt26 : 26 < steps :=
      MachineState.running_index_before_exit fixedProgram geometry (coord t) profile (memory p) O steps 26 hex
        (by rw [h26']; rfl)
    have h27_ex : (MachineState.run fixedProgram geometry (coord t) profile (memory p) O 27).status = .exited := by
      rw [h27']
    have heq27 : MachineState.run fixedProgram geometry (coord t) profile (memory p) O steps =
        MachineState.run fixedProgram geometry (coord t) profile (memory p) O 27 := by
      have hk : steps = 27 + (steps - 27) := by omega
      rw [hk]; exact run_add_of_exited fixedProgram p profile t O 27 (steps - 27) h27_ex
    have hfwd := fixed_run_forward p profile noWrap aligned disjoint t O prevVal (fun _ => .bits 0) readVal
      hO0 (fun h => absurd h hlow) (by simpa [hlow] using hO1)
    have h35_27 : MachineState.run fixedProgram geometry (coord t) profile (memory p) O 35 =
        MachineState.run fixedProgram geometry (coord t) profile (memory p) O 27 :=
      run_add_of_exited fixedProgram p profile t O 27 8 h27_ex
    exact ⟨prevVal, fun _ => .bits 0, readVal, hO0, fun h => absurd h hlow, by simpa [hlow] using hO1,
      by rw [heq27, ← h35_27]; exact hfwd.2⟩

end Cutlass.Bug0001CpAsyncScale
