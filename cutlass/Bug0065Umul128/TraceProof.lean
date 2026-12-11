import cutlass.Bug0065Umul128.StepRules
import cutlass.Bug0065Umul128.BitVecProof

namespace Cutlass.Bug0065Umul128
open PTX.Model
set_option maxHeartbeats 400000

local macro "reg_step" : tactic =>
  `(tactic| (simp only [MachineState.write, MachineState.advance, MachineState.emitMemory,
    put_self, put_ne, ne_eq, Nat.reduceEqDiff, not_false_eq_true]; try rfl))

def startEvent : Event SymbolicByte :=
  ⟨.program ⟨thread0, 0, 0, 0⟩, .threadStart⟩

def paramEvent (p : Params) (slot : Fin 4) : Event SymbolicByte :=
  ⟨.program ⟨thread0, slot.val + 1, 0, 0⟩,
   .memory ⟨.gpuThread thread0, .load, ⟨.weak, none, .generic⟩,
     some (paramAccess slot (parameterPointer p slot.val)), none⟩⟩

def loadGlobalEvent (p : Params) (buf : Buffer) (hb : p.base buf + 8 ≤ 2^64)
    (inst : Nat) (v : Word64) : Event SymbolicByte :=
  ⟨.program ⟨thread0, inst, 0, 0⟩,
   .memory ⟨.gpuThread thread0, .load, ⟨.weak, none, .generic⟩,
     some (globalAccess p buf hb v), none⟩⟩

def storeGlobalEvent (p : Params) (buf : Buffer) (hb : p.base buf + 8 ≤ 2^64)
    (inst : Nat) (v : Word64) : Event SymbolicByte :=
  ⟨.program ⟨thread0, inst, 0, 0⟩,
   .memory ⟨.gpuThread thread0, .store, ⟨.weak, none, .generic⟩,
     none, some (globalAccess p buf hb v)⟩⟩

def exitEvent (inst : Nat) : Event SymbolicByte :=
  ⟨.program ⟨thread0, inst, 0, 0⟩, .threadExit⟩

def fixedEvents (p : Params) (noWrap : ∀ b, p.base b + 8 ≤ 2^64)
    (a b : Word64) : List (Event SymbolicByte) :=
  let r := fixedUmul128 a b
  [ startEvent
  , paramEvent p ⟨0, by decide⟩
  , paramEvent p ⟨1, by decide⟩
  , paramEvent p ⟨2, by decide⟩
  , paramEvent p ⟨3, by decide⟩
  , loadGlobalEvent p .inA (noWrap .inA) 9 a
  , loadGlobalEvent p .inB (noWrap .inB) 10 b
  , storeGlobalEvent p .outLo (noWrap .outLo) 33 r.1
  , storeGlobalEvent p .outHi (noWrap .outHi) 34 r.2
  , exitEvent 35 ]

def buggyEvents (p : Params) (noWrap : ∀ b, p.base b + 8 ≤ 2^64)
    (a b : Word64) : List (Event SymbolicByte) :=
  let r := buggyUmul128 a b
  [ startEvent
  , paramEvent p ⟨0, by decide⟩
  , paramEvent p ⟨1, by decide⟩
  , paramEvent p ⟨2, by decide⟩
  , paramEvent p ⟨3, by decide⟩
  , loadGlobalEvent p .inA (noWrap .inA) 9 a
  , loadGlobalEvent p .inB (noWrap .inB) 10 b
  , storeGlobalEvent p .outLo (noWrap .outLo) 29 r.1
  , storeGlobalEvent p .outHi (noWrap .outHi) 30 r.2
  , exitEvent 31 ]

private theorem tick_eq_run_succ (P : List Instruction) (p : Params) (profile : MachineProfile)
    (O : Oracle) (k : Nat) :
    MachineState.run P geometry coord0 profile (memory p) O (k + 1) =
      MachineState.tick P geometry coord0 profile (memory p) O
        (MachineState.run P geometry coord0 profile (memory p) O k) := rfl

private theorem load_u64_from_exit (P : List Instruction) (p : Params) (profile : MachineProfile)
    (O : Oracle) (steps idx : Nat) (buf : Buffer) (dst src : Register)
    (noWrap : ∀ b, p.base b + 8 ≤ 2^64) (aligned : ∀ b, p.base b % 8 = 0)
    (disjoint : ∀ first last, first ≠ last →
      p.base first + 8 ≤ p.base last ∨ p.base last + 8 ≤ p.base first)
    (hexit : (MachineState.run P geometry coord0 profile (memory p) O steps).status = .exited)
    (s : MachineState) (hrun : MachineState.run P geometry coord0 profile (memory p) O idx = s)
    (hs : s.status = .running)
    (hf : P[s.pc]? = some ⟨none, .load ⟨.unsigned .w64, .global, ⟨.weak, none, .generic⟩, dst, ⟨.register src, 0⟩⟩⟩)
    (hr : s.registers src = some (.bits 64 (BitVec.ofNat 64 (p.base buf)))) :
    ∃ v : Word64, O s.query = .scalar (.bits 64 v) ∧
      MachineState.run P geometry coord0 profile (memory p) O (idx + 1) =
        ({ (s.emitMemory geometry coord0
            ⟨.gpuThread thread0, .load, ⟨.weak, none, .generic⟩, some (globalAccess p buf (noWrap buf) v), none⟩).advance
          with query := s.query + 1 }).write dst (.bits 64 v) := by
  have hlt : idx < steps :=
    MachineState.running_index_before_exit P geometry coord0 profile (memory p) O steps idx hexit (by simpa [hrun] using hs)
  obtain ⟨next, hev, _⟩ := MachineState.run_unconditional_load_success_of_exit
    P geometry coord0 profile (memory p) O steps idx
    ⟨.unsigned .w64, .global, ⟨.weak, none, .generic⟩, dst, ⟨.register src, 0⟩⟩
    hexit hlt (by simpa [hrun] using hs) (by simpa [hrun] using hf)
  rw [hrun] at hev
  obtain ⟨raw, value, _, _, hptr, hread, htype, _, _, _, _, _, _, _⟩ :=
    MachineState.evalLoad_data_provenance s next geometry coord0 (memory p) O _ hev
  have hp : s.memoryPointer geometry coord0 ⟨.register src, 0⟩ = .ok (BitVec.ofNat 64 (p.base buf)) := by
    simp [MachineState.memoryPointer, MachineState.pointerBits, MachineState.operand, hr,
      bind, Except.bind, pure, Except.pure]
  have hraw : raw = BitVec.ofNat 64 (p.base buf) := by
    have : Except.ok raw = Except.ok (BitVec.ofNat 64 (p.base buf)) := hptr.symm.trans hp
    injection this
  subst hraw
  have ord := global_not_param p (BitVec.ofNat 64 (p.base buf))
  dsimp [thread0] at ord
  have hO := MachineState.readLoadValue_oracle_of_nonparam
    (memory p) (geometry.threadId coord0) O s.query .global (BitVec.ofNat 64 (p.base buf))
    (.unsigned .w64) value (by decide) ord hread
  cases value with
  | bits w v =>
    have hw : w = 64 := by
      simpa [ScalarType.acceptsMemoryRead, ScalarType.accepts, IntegerWidth.bits] using htype
    subst hw
    refine ⟨v, hO, ?_⟩
    rw [tick_eq_run_succ, hrun]
    exact step_global_load_u64_forward P p profile O s buf dst src noWrap aligned disjoint v hs hf hr hO
  | predicate _ | real _ _ | packedReal _ _ _ =>
    simp [ScalarType.acceptsMemoryRead, ScalarType.accepts] at htype

theorem fixed_run_forward (p : Params) (profile : MachineProfile) (O : Oracle)
    (noWrap : ∀ b, p.base b + 8 ≤ 2^64) (aligned : ∀ b, p.base b % 8 = 0)
    (disjoint : ∀ first last, first ≠ last →
      p.base first + 8 ≤ p.base last ∨ p.base last + 8 ≤ p.base first)
    (a b : Word64)
    (hO0 : O 0 = .scalar (.bits 64 a))
    (hO1 : O 1 = .scalar (.bits 64 b)) :
    (MachineState.run fixedProgram geometry coord0 profile (memory p) O 34).status = .running ∧
    (MachineState.run fixedProgram geometry coord0 profile (memory p) O 35).status = .exited ∧
    (MachineState.run fixedProgram geometry coord0 profile (memory p) O 35).events = fixedEvents p noWrap a b := by
  let T := MachineState.tick fixedProgram geometry coord0 profile (memory p) O
  have h0 : MachineState.run fixedProgram geometry coord0 profile (memory p) O 0 =
      MachineState.initial geometry coord0 := rfl
  have h1 := (congrArg T h0).trans (step_param_load fixedProgram p profile O _ ⟨0, by decide⟩ 3 rfl rfl)
  have h2 := (congrArg T h1).trans (step_param_load fixedProgram p profile O _ ⟨1, by decide⟩ 4 rfl rfl)
  have h3 := (congrArg T h2).trans (step_param_load fixedProgram p profile O _ ⟨2, by decide⟩ 5 rfl rfl)
  have h4 := (congrArg T h3).trans (step_param_load fixedProgram p profile O _ ⟨3, by decide⟩ 6 rfl rfl)
  have h5 := (congrArg T h4).trans (step_cvta_global fixedProgram p profile O _ 7 6 _ rfl rfl
    (by reg_step))
  have h6 := (congrArg T h5).trans (step_cvta_global fixedProgram p profile O _ 8 5 _ rfl rfl
    (by reg_step))
  have h7 := (congrArg T h6).trans (step_cvta_global fixedProgram p profile O _ 9 4 _ rfl rfl
    (by reg_step))
  have h8 := (congrArg T h7).trans (step_cvta_global fixedProgram p profile O _ 10 3 _ rfl rfl
    (by reg_step))
  have h9 := (congrArg T h8).trans (step_global_load_u64_forward fixedProgram p profile O _ .inA 11 10 noWrap aligned disjoint a rfl rfl
    (by reg_step)
    (by simpa [MachineState.write, MachineState.advance, MachineState.emitMemory, MachineState.initial] using hO0))
  have h10 := (congrArg T h9).trans (step_global_load_u64_forward fixedProgram p profile O _ .inB 12 9 noWrap aligned disjoint b rfl rfl
    (by reg_step)
    (by simpa [MachineState.write, MachineState.advance, MachineState.emitMemory, MachineState.initial] using hO1))
  have h11 := (congrArg T h10).trans (step_and_b64_imm fixedProgram p profile O _ 13 11 a mask32 rfl rfl
    (by reg_step))
  have h12 := (congrArg T h11).trans (step_shr_u64_32 fixedProgram p profile O _ 14 11 a rfl rfl
    (by reg_step))
  have h13 := (congrArg T h12).trans (step_and_b64_imm fixedProgram p profile O _ 15 12 b mask32 rfl rfl
    (by reg_step))
  have h14 := (congrArg T h13).trans (step_shr_u64_32 fixedProgram p profile O _ 16 12 b rfl rfl
    (by reg_step))
  have h15 := (congrArg T h14).trans (step_mul_lo_s64 fixedProgram p profile O _ 17 15 13 _ _ rfl rfl
    (by reg_step)
    (by reg_step))
  have h16 := (congrArg T h15).trans (step_mul_lo_s64 fixedProgram p profile O _ 18 16 13 _ _ rfl rfl
    (by reg_step)
    (by reg_step))
  have h17 := (congrArg T h16).trans (step_mul_lo_s64 fixedProgram p profile O _ 19 15 14 _ _ rfl rfl
    (by reg_step)
    (by reg_step))
  have h18 := (congrArg T h17).trans (step_mul_lo_s64 fixedProgram p profile O _ 20 16 14 _ _ rfl rfl
    (by reg_step)
    (by reg_step))
  have h19 := (congrArg T h18).trans (step_shr_u64_32 fixedProgram p profile O _ 21 17 _ rfl rfl
    (by reg_step))
  have h20 := (congrArg T h19).trans (step_and_b64_imm fixedProgram p profile O _ 22 18 _ mask32 rfl rfl
    (by reg_step))
  have h21 := (congrArg T h20).trans (step_add_s64 fixedProgram p profile O _ 23 21 22 _ _ rfl rfl
    (by reg_step)
    (by reg_step))
  have h22 := (congrArg T h21).trans (step_and_b64_imm fixedProgram p profile O _ 24 19 _ mask32 rfl rfl
    (by reg_step))
  have h23 := (congrArg T h22).trans (step_add_s64 fixedProgram p profile O _ 25 23 24 _ _ rfl rfl
    (by reg_step)
    (by reg_step))
  have h24 := (congrArg T h23).trans (step_shl_b64_32 fixedProgram p profile O _ 1 25 _ rfl rfl
    (by reg_step))
  have h25 := (congrArg T h24).trans (step_and_b64_imm fixedProgram p profile O _ 26 17 _ mask32 rfl rfl
    (by reg_step))
  have h26 := (congrArg T h25).trans (step_or_b64 fixedProgram p profile O _ 27 26 1 _ _ rfl rfl
    (by reg_step)
    (by reg_step))
  have h27 := (congrArg T h26).trans (step_shr_u64_32 fixedProgram p profile O _ 28 18 _ rfl rfl
    (by reg_step))
  have h28 := (congrArg T h27).trans (step_add_s64 fixedProgram p profile O _ 29 28 20 _ _ rfl rfl
    (by reg_step)
    (by reg_step))
  have h29 := (congrArg T h28).trans (step_shr_u64_32 fixedProgram p profile O _ 30 19 _ rfl rfl
    (by reg_step))
  have h30 := (congrArg T h29).trans (step_add_s64 fixedProgram p profile O _ 31 29 30 _ _ rfl rfl
    (by reg_step)
    (by reg_step))
  have h31 := (congrArg T h30).trans (step_shr_u64_32 fixedProgram p profile O _ 32 25 _ rfl rfl
    (by reg_step))
  have h32 := (congrArg T h31).trans (step_add_s64 fixedProgram p profile O _ 33 31 32 _ _ rfl rfl
    (by reg_step)
    (by reg_step))
  have h33 := (congrArg T h32).trans (step_global_store_u64 fixedProgram p profile O _ .outLo 27 8 noWrap aligned disjoint _ rfl rfl
    (by reg_step)
    (by reg_step))
  have h34 := (congrArg T h33).trans (step_global_store_u64 fixedProgram p profile O _ .outHi 33 7 noWrap aligned disjoint _ rfl rfl
    (by reg_step)
    (by reg_step))
  have h35 := (congrArg T h34).trans (step_exit fixedProgram p profile O _ rfl rfl)
  refine ⟨by rw [show MachineState.run fixedProgram geometry coord0 profile (memory p) O 34 = _ from h34]; rfl,
    by rw [show MachineState.run fixedProgram geometry coord0 profile (memory p) O 35 = _ from h35], ?_⟩
  rw [show MachineState.run fixedProgram geometry coord0 profile (memory p) O 35 = _ from h35]
  simp only [MachineState.write, MachineState.advance, MachineState.emitMemory, MachineState.initial,
    fixedEvents, fixedUmul128, startEvent, paramEvent, loadGlobalEvent, storeGlobalEvent, exitEvent, thread0,
    List.cons_append, List.nil_append]

theorem buggy_run_forward (p : Params) (profile : MachineProfile) (O : Oracle)
    (noWrap : ∀ b, p.base b + 8 ≤ 2^64) (aligned : ∀ b, p.base b % 8 = 0)
    (disjoint : ∀ first last, first ≠ last →
      p.base first + 8 ≤ p.base last ∨ p.base last + 8 ≤ p.base first)
    (a b : Word64)
    (hO0 : O 0 = .scalar (.bits 64 a))
    (hO1 : O 1 = .scalar (.bits 64 b)) :
    (MachineState.run buggyProgram geometry coord0 profile (memory p) O 31).status = .exited ∧
    (MachineState.run buggyProgram geometry coord0 profile (memory p) O 31).events = buggyEvents p noWrap a b := by
  let T := MachineState.tick buggyProgram geometry coord0 profile (memory p) O
  have h0 : MachineState.run buggyProgram geometry coord0 profile (memory p) O 0 =
      MachineState.initial geometry coord0 := rfl
  have h1 := (congrArg T h0).trans (step_param_load buggyProgram p profile O _ ⟨0, by decide⟩ 1 rfl rfl)
  have h2 := (congrArg T h1).trans (step_param_load buggyProgram p profile O _ ⟨1, by decide⟩ 2 rfl rfl)
  have h3 := (congrArg T h2).trans (step_param_load buggyProgram p profile O _ ⟨2, by decide⟩ 3 rfl rfl)
  have h4 := (congrArg T h3).trans (step_param_load buggyProgram p profile O _ ⟨3, by decide⟩ 4 rfl rfl)
  have h5 := (congrArg T h4).trans (step_cvta_global buggyProgram p profile O _ 5 4 _ rfl rfl
    (by reg_step))
  have h6 := (congrArg T h5).trans (step_cvta_global buggyProgram p profile O _ 6 3 _ rfl rfl
    (by reg_step))
  have h7 := (congrArg T h6).trans (step_cvta_global buggyProgram p profile O _ 7 2 _ rfl rfl
    (by reg_step))
  have h8 := (congrArg T h7).trans (step_cvta_global buggyProgram p profile O _ 8 1 _ rfl rfl
    (by reg_step))
  have h9 := (congrArg T h8).trans (step_global_load_u64_forward buggyProgram p profile O _ .inA 9 8 noWrap aligned disjoint a rfl rfl
    (by reg_step)
    (by simpa [MachineState.write, MachineState.advance, MachineState.emitMemory, MachineState.initial] using hO0))
  have h10 := (congrArg T h9).trans (step_global_load_u64_forward buggyProgram p profile O _ .inB 10 7 noWrap aligned disjoint b rfl rfl
    (by reg_step)
    (by simpa [MachineState.write, MachineState.advance, MachineState.emitMemory, MachineState.initial] using hO1))
  have h11 := (congrArg T h10).trans (step_and_b64_imm buggyProgram p profile O _ 11 9 a mask32 rfl rfl
    (by reg_step))
  have h12 := (congrArg T h11).trans (step_shr_u64_32 buggyProgram p profile O _ 12 9 a rfl rfl
    (by reg_step))
  have h13 := (congrArg T h12).trans (step_and_b64_imm buggyProgram p profile O _ 13 10 b mask32 rfl rfl
    (by reg_step))
  have h14 := (congrArg T h13).trans (step_shr_u64_32 buggyProgram p profile O _ 14 10 b rfl rfl
    (by reg_step))
  have h15 := (congrArg T h14).trans (step_mul_lo_s64 buggyProgram p profile O _ 15 13 11 _ _ rfl rfl
    (by reg_step)
    (by reg_step))
  have h16 := (congrArg T h15).trans (step_mul_lo_s64 buggyProgram p profile O _ 16 14 11 _ _ rfl rfl
    (by reg_step)
    (by reg_step))
  have h17 := (congrArg T h16).trans (step_mul_lo_s64 buggyProgram p profile O _ 17 13 12 _ _ rfl rfl
    (by reg_step)
    (by reg_step))
  have h18 := (congrArg T h17).trans (step_mul_lo_s64 buggyProgram p profile O _ 18 14 12 _ _ rfl rfl
    (by reg_step)
    (by reg_step))
  have h19 := (congrArg T h18).trans (step_add_s64 buggyProgram p profile O _ 19 17 16 _ _ rfl rfl
    (by reg_step)
    (by reg_step))
  have h20 := (congrArg T h19).trans (step_and_b64_imm buggyProgram p profile O _ 20 15 _ mask32 rfl rfl
    (by reg_step))
  have h21 := (congrArg T h20).trans (step_shl_b64_32 buggyProgram p profile O _ 21 19 _ rfl rfl
    (by reg_step))
  have h22 := (congrArg T h21).trans (step_add_s64 buggyProgram p profile O _ 22 21 15 _ _ rfl rfl
    (by reg_step)
    (by reg_step))
  have h23 := (congrArg T h22).trans (step_and_b64_imm buggyProgram p profile O _ 23 22 _ hiMask32 rfl rfl
    (by reg_step))
  have h24 := (congrArg T h23).trans (step_or_b64 buggyProgram p profile O _ 24 23 20 _ _ rfl rfl
    (by reg_step)
    (by reg_step))
  have h25 := (congrArg T h24).trans (step_and_b64_imm buggyProgram p profile O _ 25 16 _ mask32 rfl rfl
    (by reg_step))
  have h26 := (congrArg T h25).trans (step_and_b64_imm buggyProgram p profile O _ 26 17 _ mask32 rfl rfl
    (by reg_step))
  have h27 := (congrArg T h26).trans (step_add_s64 buggyProgram p profile O _ 27 26 18 _ _ rfl rfl
    (by reg_step)
    (by reg_step))
  have h28 := (congrArg T h27).trans (step_add_s64 buggyProgram p profile O _ 28 27 25 _ _ rfl rfl
    (by reg_step)
    (by reg_step))
  have h29 := (congrArg T h28).trans (step_global_store_u64 buggyProgram p profile O _ .outLo 24 6 noWrap aligned disjoint _ rfl rfl
    (by reg_step)
    (by reg_step))
  have h30 := (congrArg T h29).trans (step_global_store_u64 buggyProgram p profile O _ .outHi 28 5 noWrap aligned disjoint _ rfl rfl
    (by reg_step)
    (by reg_step))
  have h31 := (congrArg T h30).trans (step_exit buggyProgram p profile O _ rfl rfl)
  refine ⟨by rw [show MachineState.run buggyProgram geometry coord0 profile (memory p) O 31 = _ from h31], ?_⟩
  rw [show MachineState.run buggyProgram geometry coord0 profile (memory p) O 31 = _ from h31]
  simp only [MachineState.write, MachineState.advance, MachineState.emitMemory, MachineState.initial,
    buggyEvents, buggyUmul128, startEvent, paramEvent, loadGlobalEvent, storeGlobalEvent, exitEvent, thread0,
    List.cons_append, List.nil_append]

theorem fixed_run_backward (p : Params) (profile : MachineProfile) (O : Oracle) (steps : Nat)
    (noWrap : ∀ b, p.base b + 8 ≤ 2^64) (aligned : ∀ b, p.base b % 8 = 0)
    (disjoint : ∀ first last, first ≠ last →
      p.base first + 8 ≤ p.base last ∨ p.base last + 8 ≤ p.base first)
    (hexit : (MachineState.run fixedProgram geometry coord0 profile (memory p) O steps).status = .exited) :
    ∃ va vb : Word64,
      (MachineState.run fixedProgram geometry coord0 profile (memory p) O steps).events =
        fixedEvents p noWrap va vb := by
  let T := MachineState.tick fixedProgram geometry coord0 profile (memory p) O
  have h0 : MachineState.run fixedProgram geometry coord0 profile (memory p) O 0 =
      MachineState.initial geometry coord0 := rfl
  have h1 := (congrArg T h0).trans (step_param_load fixedProgram p profile O _ ⟨0, by decide⟩ 3 rfl rfl)
  have h2 := (congrArg T h1).trans (step_param_load fixedProgram p profile O _ ⟨1, by decide⟩ 4 rfl rfl)
  have h3 := (congrArg T h2).trans (step_param_load fixedProgram p profile O _ ⟨2, by decide⟩ 5 rfl rfl)
  have h4 := (congrArg T h3).trans (step_param_load fixedProgram p profile O _ ⟨3, by decide⟩ 6 rfl rfl)
  have h5 := (congrArg T h4).trans (step_cvta_global fixedProgram p profile O _ 7 6 _ rfl rfl
    (by reg_step))
  have h6 := (congrArg T h5).trans (step_cvta_global fixedProgram p profile O _ 8 5 _ rfl rfl
    (by reg_step))
  have h7 := (congrArg T h6).trans (step_cvta_global fixedProgram p profile O _ 9 4 _ rfl rfl
    (by reg_step))
  have h8 := (congrArg T h7).trans (step_cvta_global fixedProgram p profile O _ 10 3 _ rfl rfl
    (by reg_step))
  obtain ⟨va, hOa, h9⟩ := load_u64_from_exit fixedProgram p profile O steps 8 .inA 11 10
    noWrap aligned disjoint hexit _ h8 rfl rfl
    (by reg_step)
  obtain ⟨vb, hOb, _⟩ := load_u64_from_exit fixedProgram p profile O steps 9 .inB 12 9
    noWrap aligned disjoint hexit _ h9 rfl rfl
    (by reg_step)
  have hOa0 : O 0 = .scalar (.bits 64 va) := by
    simpa [MachineState.write, MachineState.advance, MachineState.emitMemory, MachineState.initial] using hOa
  have hOb1 : O 1 = .scalar (.bits 64 vb) := by
    simpa [MachineState.write, MachineState.advance, MachineState.emitMemory, MachineState.initial] using hOb
  have hf35 := fixed_run_forward p profile O noWrap aligned disjoint va vb hOa0 hOb1
  have hlt34 : 34 < steps :=
    MachineState.running_index_before_exit fixedProgram geometry coord0 profile (memory p) O steps 34 hexit hf35.1
  have hfreeze := MachineState.run_after_exit fixedProgram geometry coord0 profile (memory p) O 35 (steps - 35) hf35.2.1
  have hsum : 35 + (steps - 35) = steps := by omega
  rw [hsum] at hfreeze
  exact ⟨va, vb, by rw [hfreeze, hf35.2.2]⟩

theorem geometry_threadCoords : geometry.threadCoords = [coord0] := by
  decide

theorem threadCoord_eq_coord0 (t : ThreadCoord geometry) : t = coord0 := by
  rcases t with ⟨⟨⟨bx, hbx⟩, ⟨by', hby⟩, ⟨bz, hbz⟩⟩, ⟨⟨lx, hlx⟩, ⟨ly, hly⟩, ⟨lz, hlz⟩⟩⟩
  simp only [geometry] at hbx hby hbz hlx hly hlz
  have : bx = 0 := by omega
  have : by' = 0 := by omega
  have : bz = 0 := by omega
  have : lx = 0 := by omega
  have : ly = 0 := by omega
  have : lz = 0 := by omega
  subst_vars
  rfl

theorem fixed_complete_events (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a b : Word64) (pre : Pre p initial a b)
    (e : ExecutionCandidate (fixedKernel p profile initial)) (complete : e.Complete) :
    ∃ va vb : Word64, e.events = fixedEvents p pre.noWrap va vb := by
  have hexit : (MachineState.run fixedProgram geometry coord0 profile (memory p)
      (e.oracle coord0) (e.steps coord0)).status = .exited := complete coord0
  obtain ⟨va, vb, hev⟩ := fixed_run_backward p profile (e.oracle coord0) (e.steps coord0)
    pre.noWrap pre.aligned pre.disjoint hexit
  refine ⟨va, vb, ?_⟩
  simp only [ExecutionCandidate.events, ExecutionCandidate.threadEvents,
    ExecutionCandidate.finalState, fixedKernel, geometry_threadCoords,
    List.flatMap_cons, List.flatMap_nil, List.append_nil]
  exact hev

theorem buggy_launch_events (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (noWrap : ∀ b, p.base b + 8 ≤ 2^64) (aligned : ∀ b, p.base b % 8 = 0)
    (disjoint : ∀ first last, first ≠ last →
      p.base first + 8 ≤ p.base last ∨ p.base last + 8 ≤ p.base first)
    (a b : Word64) (O : Oracle) (hO0 : O 0 = .scalar (.bits 64 a)) (hO1 : O 1 = .scalar (.bits 64 b)) :
    let exec : ExecutionCandidate (buggyKernel p profile initial) := ⟨fun _ => O, fun _ => 31⟩
    exec.Complete ∧ exec.events = buggyEvents p noWrap a b := by
  dsimp only
  have hrun := buggy_run_forward p profile O noWrap aligned disjoint a b hO0 hO1
  refine ⟨?_, ?_⟩
  · intro t
    have ht := threadCoord_eq_coord0 t
    subst ht
    exact hrun.1
  · simp only [ExecutionCandidate.events, ExecutionCandidate.threadEvents,
      ExecutionCandidate.finalState, buggyKernel, geometry_threadCoords,
      List.flatMap_cons, List.flatMap_nil, List.append_nil]
    exact hrun.2

theorem fixed_launch_events (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (noWrap : ∀ b, p.base b + 8 ≤ 2^64) (aligned : ∀ b, p.base b % 8 = 0)
    (disjoint : ∀ first last, first ≠ last →
      p.base first + 8 ≤ p.base last ∨ p.base last + 8 ≤ p.base first)
    (a b : Word64) (O : Oracle) (hO0 : O 0 = .scalar (.bits 64 a)) (hO1 : O 1 = .scalar (.bits 64 b)) :
    let exec : ExecutionCandidate (fixedKernel p profile initial) := ⟨fun _ => O, fun _ => 35⟩
    exec.Complete ∧ exec.events = fixedEvents p noWrap a b := by
  dsimp only
  have hrun := fixed_run_forward p profile O noWrap aligned disjoint a b hO0 hO1
  refine ⟨?_, ?_⟩
  · intro t
    have ht := threadCoord_eq_coord0 t
    subst ht
    exact hrun.2.1
  · simp only [ExecutionCandidate.events, ExecutionCandidate.threadEvents,
      ExecutionCandidate.finalState, fixedKernel, geometry_threadCoords,
      List.flatMap_cons, List.flatMap_nil, List.append_nil]
    exact hrun.2.2

end Cutlass.Bug0065Umul128
