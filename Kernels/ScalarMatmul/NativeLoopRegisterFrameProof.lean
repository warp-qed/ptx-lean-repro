import Kernels.ScalarMatmul.NativeLoopFrameStates

namespace ScalarMatmul.NativeFrame
open PTX.Model
noncomputable section
set_option maxRecDepth 32768
set_option maxHeartbeats 5000000

section Loop
variable (p : Params) (thread : ThreadCoord (geometry p)) (oracle : Oracle)
    (h : ActiveHistory p thread oracle)

theorem guard_active_metadata (active : h.history.length<p.k.toNat) :
    (guardState p thread oracle h).pc=29 ∧ (guardState p thread oracle h).status=.running := by
  have invariant := loop_state_invariant p thread oracle h
  have loopPC := invariant.pc
  simp only [guardState,loopGuarded,loop_guard_active p.k h.history.length active,
    Bool.false_eq_true,reduceIte,loopCompared,MachineState.write,MachineState.advance]
  exact ⟨by omega,invariant.running⟩

theorem guard_register_frame (active : h.history.length<p.k.toNat)
    (r : Register) (notPredicate : r≠0) :
    (guardState p thread oracle h).registers r=(loopState p thread h.history).registers r := by
  simp [guardState,loopGuarded,loop_guard_active p.k h.history.length active,loopCompared,
    MachineState.write,MachineState.advance,PTX.put,notPredicate]

theorem guard_input_pointer (active : h.history.length<p.k.toNat) (input : MatrixInput) :
    (guardState p thread oracle h).memoryPointer (geometry p) thread (inputLoad input).address=
      .ok (matrixPointer p thread h.history.length input) := by
  apply input_pointer_of_register
  have invariant := loop_state_invariant p thread oracle h
  cases input
  · exact (guard_register_frame p thread oracle h active 14 (by decide)).trans invariant.aPointer
  · exact (guard_register_frame p thread oracle h active 15 (by decide)).trans invariant.bPointer

theorem first_read_register_frame (value : ℝ) (access : MemoryAccess SymbolicByte)
    (r : Register) (notDestination : r≠19) :
    (firstReadState p thread oracle h value access).registers r=(guardState p thread oracle h).registers r := by
  simp [firstReadState,inputReadResult,inputLoad,MachineState.write,MachineState.advance,
    MachineState.emitMemory,PTX.put,notDestination]

theorem first_read_b_pointer (active : h.history.length<p.k.toNat)
    (value : ℝ) (access : MemoryAccess SymbolicByte) :
    (firstReadState p thread oracle h value access).memoryPointer (geometry p) thread (inputLoad .b).address=
      .ok (matrixPointer p thread h.history.length .b) := by
  apply input_pointer_of_register
  have invariant := loop_state_invariant p thread oracle h
  exact (first_read_register_frame p thread oracle h value access 15 (by decide)).trans
    ((guard_register_frame p thread oracle h active 15 (by decide)).trans invariant.bPointer)

theorem both_read_metadata (active : h.history.length<p.k.toNat) (data : IterationData) :
    (bothReadState p thread oracle h data).pc=31 ∧ (bothReadState p thread oracle h data).status=.running := by
  have frame := guard_active_metadata p thread oracle h active
  simp only [bothReadState,firstReadState,inputReadResult,inputLoad,MachineState.write,
    MachineState.advance,MachineState.emitMemory]
  exact ⟨by omega,frame.2⟩

theorem both_read_registers (active : h.history.length<p.k.toNat) (data : IterationData) :
    (bothReadState p thread oracle h data).registers 19=some (.real .f32 data.a) ∧
    (bothReadState p thread oracle h data).registers 20=some (.real .f32 data.b) ∧
    (bothReadState p thread oracle h data).registers 18=some (.real .f32 (historyAccumulator h.history)) ∧
    (bothReadState p thread oracle h data).registers 14=some (.bits 64 (matrixPointer p thread h.history.length .a)) ∧
    (bothReadState p thread oracle h data).registers 15=some (.bits 64 (matrixPointer p thread h.history.length .b)) ∧
    (bothReadState p thread oracle h data).registers 16=some (.bits 64 (strideBytes p.n)) ∧
    (bothReadState p thread oracle h data).registers 9=some (.bits 32 (BitVec.ofNat 32 h.history.length)) := by
  have invariant := loop_state_invariant p thread oracle h
  simp [bothReadState,firstReadState,inputReadResult,inputLoad,guardState,loopGuarded,
    loop_guard_active p.k h.history.length active,loopCompared,MachineState.write,MachineState.advance,
    MachineState.emitMemory,PTX.put,invariant.accumulator,invariant.aPointer,invariant.bPointer,
    invariant.stride,invariant.counter,matrixPointer]

theorem output_register_kept (r : Register) (selected : r=8 ∨ r=12 ∨ r=13) :
    (loopState p thread h.history).registers r=(loopEntry p thread).registers r := by
  rcases selected with rfl | rfl | rfl
  all_goals
    exact history_register_frame p thread oracle (loopEntry p thread) p.k
      (aStart p thread) (bStart p thread) (strideBytes p.n) h.history h.valid _
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

theorem loop_output_registers :
    (loopState p thread h.history).registers 8=some (.bits 32 (rowWord p thread)) ∧
    (loopState p thread h.history).registers 16=some (.bits 64 (strideBytes p.n)) ∧
    (loopState p thread h.history).registers 13=some (.bits 64 (colBytes p thread)) ∧
    (loopState p thread h.history).registers 12=some (.bits 64 p.c) := by
  have values := initial_loop_registers p thread (entryState p thread) p.m p.n p.k p.a p.b h.rowActive h.colActive
  have invariant := loop_state_invariant p thread oracle h
  have initialC := initial_keeps_parameter_registers p thread (entryState p thread) p.m p.n p.k p.a p.b 2 h.rowActive h.colActive
  have parameterC := entry_parameter_register p thread 2
  exact ⟨(output_register_kept p thread oracle h 8 (Or.inl rfl)).trans values.2.2.2.2.2.2.2,
    invariant.stride,(output_register_kept p thread oracle h 13 (Or.inr (Or.inr rfl))).trans values.2.2.1,
    (output_register_kept p thread oracle h 12 (Or.inr (Or.inl rfl))).trans (initialC.trans parameterC)⟩

theorem finish_base_metadata :
    (finishState p thread oracle h 0).pc=36 ∧ (finishState p thread oracle h 0).status=.running := by
  have invariant := loop_state_invariant p thread oracle h
  constructor
  · simp [finishState,outputPrefix,loopGuarded,loop_guard_at_limit]
  · simpa only [finishState,outputPrefix,loopGuarded,loop_guard_at_limit,ite_true,
      loopCompared,MachineState.write,MachineState.advance] using invariant.running

theorem finish_base_registers :
    (finishState p thread oracle h 0).registers 8=some (.bits 32 (rowWord p thread)) ∧
    (finishState p thread oracle h 0).registers 16=some (.bits 64 (strideBytes p.n)) ∧
    (finishState p thread oracle h 0).registers 13=some (.bits 64 (colBytes p thread)) ∧
    (finishState p thread oracle h 0).registers 12=some (.bits 64 p.c) := by
  simpa [finishState,outputPrefix,loopGuarded,loop_guard_at_limit,ite_true,
    loopCompared,MachineState.write,MachineState.advance,PTX.put] using loop_output_registers p thread oracle h

theorem finish_store_registers :
    (finishState p thread oracle h 4).registers 17=
      some (.bits 64 (outputAddress (rowWord p thread) (strideBytes p.n) (colBytes p thread) p.c)) ∧
    (finishState p thread oracle h 4).registers 18=some (.real .f32 (historyAccumulator h.history)) := by
  have registers := output_prefix_registers
    (loopGuarded (loopState p thread h.history) p.k p.k.toNat)
    (rowWord p thread) (strideBytes p.n) (colBytes p thread) p.c
  have invariant := loop_state_invariant p thread oracle h
  refine ⟨registers.1,registers.2.trans ?_⟩
  simpa [loopGuarded,loop_guard_at_limit,ite_true,loopCompared,MachineState.write,
    MachineState.advance,PTX.put] using invariant.accumulator
end Loop

#print axioms guard_active_metadata
#print axioms guard_input_pointer
#print axioms first_read_b_pointer
#print axioms both_read_metadata
#print axioms both_read_registers
#print axioms loop_output_registers
#print axioms finish_base_metadata
#print axioms finish_base_registers
#print axioms finish_store_registers
end
end ScalarMatmul.NativeFrame
