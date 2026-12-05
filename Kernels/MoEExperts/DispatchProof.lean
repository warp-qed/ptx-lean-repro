import Kernels.MoEExperts.DotHistoryProof
namespace MoEExperts
open PTX.Model
set_option maxHeartbeats 3000000
set_option maxRecDepth 32768

theorem active_guard_frame (p : Params) (thread : ThreadCoord (geometry p)) (s : MachineState)
    (n h : BitVec 32) (activeRow : rowInactive p thread n=false) (activeCol : colInactive p thread h=false) :
    (afterColGuard p thread s n h).pc=s.pc+13 ∧
    (afterColGuard p thread s n h).status=s.status ∧ (afterColGuard p thread s n h).query=s.query ∧
    (afterColGuard p thread s n h).instruction=s.instruction+13 ∧
    (afterColGuard p thread s n h).events=s.events := by
  obtain ⟨hpc,hs,hq,hi,he⟩:=expert_state_frame p thread s
  simp only [afterColGuard,afterColCompare,afterRowGuard,afterRowCompare,activeRow,activeCol,
    Bool.false_eq_true,reduceIte,MachineState.write,MachineState.advance]
  exact ⟨by omega,hs,hq,by omega,he⟩

theorem guard_keeps_parameter_registers (p : Params) (thread : ThreadCoord (geometry p))
    (s : MachineState) (n h : BitVec 32) (slot : ParameterSlot) :
    (afterColGuard p thread s n h).registers (slotDst slot)=s.registers (slotDst slot) := by
  have frame:=expert_keeps_parameters p thread s slot
  have different : slotDst slot≠0:=by fin_cases slot <;> decide
  cases hr : rowInactive p thread n <;> cases hc : colInactive p thread h <;>
    simpa [afterColGuard,afterColCompare,afterRowGuard,afterRowCompare,hr,hc,
      MachineState.write,MachineState.advance,PTX.put,different,Ne.symm different] using frame

theorem guard_indices (p : Params) (thread : ThreadCoord (geometry p)) (s : MachineState) (n h : BitVec 32) :
    (afterColGuard p thread s n h).registers 11=some (.bits 32 (colWord p thread)) ∧
    (afterColGuard p thread s n h).registers 15=some (.bits 32 (rowWord p thread)) ∧
    (afterColGuard p thread s n h).registers 16=some (.bits 32 (expertWord p thread)) := by
  have indices:=expert_registers p thread s
  cases hr : rowInactive p thread n <;> cases hc : colInactive p thread h <;>
    simpa [afterColGuard,afterColCompare,afterRowGuard,afterRowCompare,hr,hc,
      MachineState.write,MachineState.advance,PTX.put] using indices

theorem run_header_of_prefix (p : Params) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (s : MachineState) (start : Nat)
    (pc : s.pc=22) (running : s.status=.running)
    (he : s.registers 16=some (.bits 32 (expertWord p thread)))
    (hr : s.registers 15=some (.bits 32 (rowWord p thread)))
    (hroute : s.registers 39=some (.bits 64 (p.arena.pointer 2)))
    (hw0 : s.registers 41=some (.bits 64 (p.arena.pointer 4)))
    (hw1 : s.registers 42=some (.bits 64 (p.arena.pointer 5)))
    (he0 : s.registers 43=some (.bits 64 (p.arena.pointer 6)))
    (he1 : s.registers 44=some (.bits 64 (p.arena.pointer 7)))
    (reached : runState p profile thread O start=s) :
    ∀ count,count≤5 → runState p profile thread O (start+count)=headerPrefix p thread s count := by
  intro count bound
  induction count with
  | zero=>simpa only [Nat.add_zero,headerPrefix] using reached
  | succ count ih=>
    let i : Fin 5:=⟨count,by omega⟩
    have frame:=header_frame p thread s count (by omega)
    exact MachineState.run_step_of_eval program (geometry p) thread profile (memory p) O (start+count)
      (headerPrefix p thread s count) (headerPrefix p thread s (count+1)) (.scalar (headerOpcode i))
      (ih (by omega)) (frame.2.1.trans running)
      (by rw [frame.1,pc];exact header_source_fetch i)
      (actual_header_step p profile thread O s i he hr hroute hw0 hw1 he0 he1)

theorem header_registers (p : Params) (thread : ThreadCoord (geometry p)) (s : MachineState) :
    (headerPrefix p thread s 5).registers 45=some (.bits 64 (selectedWeight p thread)) ∧
    (headerPrefix p thread s 5).registers 46=some (.bits 64 (selectedOutput p thread)) ∧
    (headerPrefix p thread s 5).registers 48=some (.bits 64 (p.arena.pointer 2+routeOffset p thread)) := by
  simp [headerPrefix,headerDst,headerValue,MachineState.write,MachineState.advance,PTX.put]

theorem header_register_frame (p : Params) (thread : ThreadCoord (geometry p)) (s : MachineState) (r : Register)
    (h1 : r≠1) (h45 : r≠45) (h46 : r≠46) (h47 : r≠47) (h48 : r≠48) :
    (headerPrefix p thread s 5).registers r=s.registers r := by
  simp [headerPrefix,headerDst,MachineState.write,MachineState.advance,PTX.put,h1,h45,h46,h47,h48]

theorem consistent_row_guard (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (routes : Fin p.arena.n.toNat → Fin 2)
    (inputs : Fin p.arena.n.toNat → Fin p.arena.d.toNat → ℝ)
    (weights : Fin 2 → Fin p.arena.d.toNat → Fin p.arena.h.toNat → ℝ)
    (pre : Pre p initial routes inputs weights)
    (e : ObservedExecution (kernel p profile initial)) (consistent : Consistent e)
    (complete : e.execution.Complete) (thread : ThreadCoord (geometry p)) :
    runState p profile thread (e.execution.oracle thread) 20=
      afterRowGuard p thread (runState p profile thread (e.execution.oracle thread) 9) p.arena.n := by
  have base:=complete_parameter_prefix p profile thread (e.execution.oracle thread)
    (e.execution.steps thread) (complete thread) 9 (by omega)
  have nReg : (runState p profile thread (e.execution.oracle thread) 9).registers 5=some (.bits 32 p.arena.n) :=
    consistent_parameter_registers p profile initial routes inputs weights pre e consistent complete thread 6
  exact row_guard_of_coordinate_prefix p profile thread (e.execution.oracle thread) _ p.arena.n
    base.1 base.2.1 nReg (complete_expert_coordinate p profile thread (e.execution.oracle thread)
      (e.execution.steps thread) (complete thread))

theorem consistent_col_guard (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (routes : Fin p.arena.n.toNat → Fin 2)
    (inputs : Fin p.arena.n.toNat → Fin p.arena.d.toNat → ℝ)
    (weights : Fin 2 → Fin p.arena.d.toNat → Fin p.arena.h.toNat → ℝ)
    (pre : Pre p initial routes inputs weights)
    (e : ObservedExecution (kernel p profile initial)) (consistent : Consistent e)
    (complete : e.execution.Complete) (thread : ThreadCoord (geometry p))
    (activeRow : rowInactive p thread p.arena.n=false) :
    runState p profile thread (e.execution.oracle thread) 22=
      afterColGuard p thread (runState p profile thread (e.execution.oracle thread) 9) p.arena.n p.arena.h := by
  have base:=complete_parameter_prefix p profile thread (e.execution.oracle thread)
    (e.execution.steps thread) (complete thread) 9 (by omega)
  have hReg : (runState p profile thread (e.execution.oracle thread) 9).registers 7=some (.bits 32 p.arena.h) :=
    consistent_parameter_registers p profile initial routes inputs weights pre e consistent complete thread 8
  exact col_guard_of_row_prefix p profile thread (e.execution.oracle thread) _ p.arena.n p.arena.h
    base.1 base.2.1 hReg activeRow
    (consistent_row_guard p profile initial routes inputs weights pre e consistent complete thread)

theorem consistent_header_prefix (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (routes : Fin p.arena.n.toNat → Fin 2)
    (inputs : Fin p.arena.n.toNat → Fin p.arena.d.toNat → ℝ)
    (weights : Fin 2 → Fin p.arena.d.toNat → Fin p.arena.h.toNat → ℝ)
    (pre : Pre p initial routes inputs weights)
    (e : ObservedExecution (kernel p profile initial)) (consistent : Consistent e)
    (complete : e.execution.Complete) (thread : ThreadCoord (geometry p))
    (activeRow : rowInactive p thread p.arena.n=false) (activeCol : colInactive p thread p.arena.h=false) :
    runState p profile thread (e.execution.oracle thread) 27=
      headerPrefix p thread (afterColGuard p thread
        (runState p profile thread (e.execution.oracle thread) 9) p.arena.n p.arena.h) 5 := by
  let s:=runState p profile thread (e.execution.oracle thread) 9
  have base:=complete_parameter_prefix p profile thread (e.execution.oracle thread)
    (e.execution.steps thread) (complete thread) 9 (by omega)
  have frame:=active_guard_frame p thread s p.arena.n p.arena.h activeRow activeCol
  have indices:=guard_indices p thread s p.arena.n p.arena.h
  have params : ∀ slot : ParameterSlot,
      (afterColGuard p thread s p.arena.n p.arena.h).registers (slotDst slot)=some (parameterArguments p slot).value := by
    intro slot
    rw [guard_keeps_parameter_registers]
    exact consistent_parameter_registers p profile initial routes inputs weights pre e consistent complete thread slot
  exact run_header_of_prefix p profile thread (e.execution.oracle thread)
    (afterColGuard p thread s p.arena.n p.arena.h) 22
    (by rw [frame.1,base.1]) (frame.2.1.trans base.2.1) indices.2.2 indices.2.1
    (params 0) (params 2) (params 3) (params 4) (params 5)
    (consistent_col_guard p profile initial routes inputs weights pre e consistent complete thread activeRow) 5 (by omega)

#print axioms active_guard_frame
#print axioms guard_keeps_parameter_registers
#print axioms guard_indices
#print axioms run_header_of_prefix
#print axioms header_registers
#print axioms header_register_frame
#print axioms consistent_row_guard
#print axioms consistent_col_guard
#print axioms consistent_header_prefix
end MoEExperts
