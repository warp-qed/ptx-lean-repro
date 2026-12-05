import Kernels.MoECombine.GuardProof
namespace MoECombine
open PTX.Model
set_option maxHeartbeats 3000000
set_option maxRecDepth 32768

theorem consistent_row_guard (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (first second : Fin p.arena.n.toNat → Fin p.arena.h.toNat → ℝ) (pre : Pre p initial first second)
    (e : ObservedExecution (kernel p profile initial)) (consistent : Consistent e)
    (complete : e.execution.Complete) (thread : ThreadCoord (geometry p)) :
    runState p profile thread (e.execution.oracle thread) 15=
      afterRowGuard p thread (runState p profile thread (e.execution.oracle thread) 5) p.arena.n := by
  obtain ⟨hpc,hs,_⟩:=complete_parameter_prefix p profile thread (e.execution.oracle thread)
    (e.execution.steps thread) (complete thread) 5 (by omega)
  have hr : (runState p profile thread (e.execution.oracle thread) 5).registers 2=
      some (.bits 32 p.arena.n) := by
    simpa [slotDst,parameterArguments] using
      consistent_parameter_registers p profile initial first second pre e consistent complete thread 3
  exact row_guard_of_coordinate_prefix p profile thread (e.execution.oracle thread) _ p.arena.n hpc hs hr
    (complete_coordinates p profile thread (e.execution.oracle thread) (e.execution.steps thread)
      (complete thread) 8 (by omega))

theorem consistent_col_guard (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (first second : Fin p.arena.n.toNat → Fin p.arena.h.toNat → ℝ) (pre : Pre p initial first second)
    (e : ObservedExecution (kernel p profile initial)) (consistent : Consistent e)
    (complete : e.execution.Complete) (thread : ThreadCoord (geometry p))
    (activeRow : rowInactive p thread p.arena.n=false) :
    runState p profile thread (e.execution.oracle thread) 17=
      afterColGuard p thread (runState p profile thread (e.execution.oracle thread) 5) p.arena.n p.arena.h := by
  obtain ⟨hpc,hs,_⟩:=complete_parameter_prefix p profile thread (e.execution.oracle thread)
    (e.execution.steps thread) (complete thread) 5 (by omega)
  have hr : (runState p profile thread (e.execution.oracle thread) 5).registers 3=
      some (.bits 32 p.arena.h) := by
    simpa [slotDst,parameterArguments] using
      consistent_parameter_registers p profile initial first second pre e consistent complete thread 4
  exact col_guard_of_row_prefix p profile thread (e.execution.oracle thread) _ p.arena.n p.arena.h
    hpc hs hr activeRow (consistent_row_guard p profile initial first second pre e consistent complete thread)

theorem active_guard_frame (p : Params) (thread : ThreadCoord (geometry p)) (s : MachineState)
    (n h : BitVec 32) (activeRow : rowInactive p thread n=false)
    (activeCol : colInactive p thread h=false) :
    (afterColGuard p thread s n h).pc=s.pc+12 ∧
    (afterColGuard p thread s n h).status=s.status ∧
    (afterColGuard p thread s n h).query=s.query ∧
    (afterColGuard p thread s n h).instruction=s.instruction+12 ∧
    (afterColGuard p thread s n h).events=s.events := by
  obtain ⟨hpc,hs,hq,hi,he⟩:=coordinate_prefix_frame p thread s 8 (by decide)
  simp only [afterColGuard,afterColCompare,afterRowGuard,afterRowCompare,activeRow,activeCol,
    Bool.false_eq_true,reduceIte,MachineState.write,MachineState.advance]
  exact ⟨by omega,hs,hq,by omega,he⟩

theorem guard_keeps_parameter_registers (p : Params) (thread : ThreadCoord (geometry p))
    (s : MachineState) (n h : BitVec 32) (slot : ParameterSlot) :
    (afterColGuard p thread s n h).registers (slotDst slot)=s.registers (slotDst slot) := by
  have frame:=coordinates_keep_parameter_registers p thread s slot
  have different : slotDst slot≠0:=by fin_cases slot <;> decide
  cases hr : rowInactive p thread n <;> cases hc : colInactive p thread h <;>
    simpa [afterColGuard,afterColCompare,afterRowGuard,afterRowCompare,hr,hc,
      MachineState.write,MachineState.advance,PTX.put,different,Ne.symm different] using frame

theorem guard_indices (p : Params) (thread : ThreadCoord (geometry p))
    (s : MachineState) (n h : BitVec 32) :
    (afterColGuard p thread s n h).registers 7=some (.bits 32 (colWord p thread)) ∧
    (afterColGuard p thread s n h).registers 11=some (.bits 32 (rowWord p thread)) := by
  have indices:=coordinates_actual_indices p thread s
  cases hr : rowInactive p thread n <;> cases hc : colInactive p thread h <;>
    simpa [afterColGuard,afterColCompare,afterRowGuard,afterRowCompare,hr,hc,
      MachineState.write,MachineState.advance,PTX.put] using indices

theorem active_row_lt (p : Params) (thread : ThreadCoord (geometry p))
    (bound : p.grid.y*p.block.y≤2^32) (active : rowInactive p thread p.arena.n=false) :
    row p thread<p.arena.n.toNat := by
  have word : (rowWord p thread).toNat=row p thread := row_word_no_wrap p thread bound
  change decide (p.arena.n.toNat≤(rowWord p thread).toNat)=false at active
  have less:=of_decide_eq_false active
  omega

theorem active_col_lt (p : Params) (thread : ThreadCoord (geometry p))
    (bound : p.grid.x*p.block.x≤2^32) (active : colInactive p thread p.arena.h=false) :
    col p thread<p.arena.h.toNat := by
  have word : (colWord p thread).toNat=col p thread := col_word_no_wrap p thread bound
  change decide (p.arena.h.toNat≤(colWord p thread).toNat)=false at active
  have less:=of_decide_eq_false active
  omega

#print axioms consistent_row_guard
#print axioms consistent_col_guard
#print axioms active_guard_frame
#print axioms guard_keeps_parameter_registers
#print axioms guard_indices
#print axioms active_row_lt
#print axioms active_col_lt
end MoECombine
