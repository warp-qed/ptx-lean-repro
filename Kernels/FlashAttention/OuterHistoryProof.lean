
import Kernels.FlashAttention.OuterValueProof
namespace FlashAttention.Outer
open PTX.Model

structure LoopRegisters (p : Params) (alpha : ℝ) (row : Fin p.m.toNat)
    (col : Fin p.d.toNat) (count : Nat) (s : MachineState) : Prop where
  keys : s.registers 2=some (.bits 32 p.n)
  dimension : s.registers 3=some (.bits 32 p.d)
  counter : s.registers 9=some (.bits 32 (BitVec.ofNat 32 count))
  qRow : s.registers 15=some (.bits 64 (elementAddress p .q (row.val*p.d.toNat)))
  kRow : s.registers 16=some (.bits 64 (elementAddress p .k (count*p.d.toNat)))
  vCell : s.registers 17=some (.bits 64 (elementAddress p .v (count*p.d.toNat+col.val)))
  stride : s.registers 18=some (.bits 64 (BitVec.ofNat 64 (4*p.d.toNat)))
  output : s.registers 21=some (.bits 64 (elementAddress p .o (row.val*p.d.toNat+col.val)))
  scale : s.registers 23=some (.real .f32 (alpha/Real.log 2))

def iterationSteps (p : Params) (count : Nat) : Nat:=16+9*p.d.toNat+Online.updateSteps count

theorem next_matrix_pointer (p : Params) (buffer : Buffer) (count column : Nat) :
    elementAddress p buffer (count*p.d.toNat+column)+BitVec.ofNat 64 (4*p.d.toNat)=
      elementAddress p buffer ((count+1)*p.d.toNat+column) := by
  unfold elementAddress
  rw [BitVec.add_assoc,←BitVec.ofNat_add]
  congr 2
  ring

/-- One whole actual key iteration, including dot, V load, online update,
pointer increments and the branch back to the next outer-loop entry. -/
theorem consistent_iteration (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (q : Matrix p.m.toNat p.d.toNat) (k v : Matrix p.n.toNat p.d.toNat) (alpha : ℝ)
    (pre : Pre p initial q k v alpha)
    (e : ObservedExecution (kernel p profile initial)) (consistent : Consistent e) (complete : e.execution.Complete)
    (w : ConsistencyWitness) (constraints : CandidateConstraints e w)
    (thread : ThreadCoord (geometry p)) (current : Nat) (s : MachineState)
    (row : Fin p.m.toNat) (col : Fin p.d.toNat) (key : Fin p.n.toNat)
    (hcurrent : runState (initial:=initial) p profile thread (e.execution.oracle thread) current=s)
    (hpc : s.pc=35) (hs : s.status=.running)
    (registers : LoopRegisters p alpha row col key.val s)
    (previous : key.val=0 ∨ Online.OnlineInvariant s
      (scoresFor p q k alpha row) (valuesFor p v col) key.val) :
    ∃ next : MachineState,
      runState (initial:=initial) p profile thread (e.execution.oracle thread) (current+iterationSteps p key.val)=next ∧
      next.pc=35 ∧ next.status=.running ∧ LoopRegisters p alpha row col (key.val+1) next ∧
      Online.OnlineInvariant next (scoresFor p q k alpha row) (valuesFor p v col) (key.val+1) := by
  let scores:=scoresFor p q k alpha row
  let values:=valuesFor p v col
  obtain ⟨scoreState,scoreRun,scorePC,scoreRunning,scoreDot,dotFrame⟩:=
    consistent_key_dot_value p profile initial q k v alpha pre e consistent complete w constraints
      thread current s row key hcurrent hpc hs registers.counter registers.keys registers.dimension
      registers.qRow registers.kRow
  obtain ⟨valueState,valueRun,valuePC,valueRunning,valueScore,valueValue,valueFrame⟩:=
    Online.consistent_score_value p profile initial q k v alpha pre e consistent complete w constraints
      thread (current+8+9*p.d.toNat) scoreState row key col scoreRun scorePC scoreRunning scoreDot
      ((dotFrame 23 (by unfold DotPreserved;decide)).trans registers.scale)
      ((dotFrame 17 (by unfold DotPreserved;decide)).trans registers.vCell)
  have old : key.val=0 ∨ Online.OnlineInvariant valueState scores values key.val := by
    rcases previous with zero|invariant
    · exact Or.inl zero
    · obtain ⟨maximum,hm,hl,ho⟩:=invariant
      exact Or.inr ⟨maximum,
        (valueFrame 24 (by decide) (by decide)).trans ((dotFrame 24 (by unfold DotPreserved;decide)).trans hm),
        (valueFrame 25 (by decide) (by decide)).trans ((dotFrame 25 (by unfold DotPreserved;decide)).trans hl),
        (valueFrame 26 (by decide) (by decide)).trans ((dotFrame 26 (by unfold DotPreserved;decide)).trans ho)⟩
  have valueCounter : valueState.registers 9=some (.bits 32 (BitVec.ofNat 32 key.val)) :=
    (valueFrame 9 (by decide) (by decide)).trans ((dotFrame 9 (by unfold DotPreserved;decide)).trans registers.counter)
  have valueOperand : valueState.registers 31=some (.real .f32 (values key.val)) := by
    simpa only [values,valuesFor,dite_eq_left key.isLt] using valueValue
  have bound : key.val<2^32:=lt_trans key.isLt p.n.isLt
  obtain ⟨updated,updateRun,updatePC,updateRunning,updateInvariant,updateFrame⟩:=
    Online.run_online_update (initial:=initial) p profile thread (e.execution.oracle thread)
      ((current+8+9*p.d.toNat)+2) valueState scores values key.val bound
      valueRun valuePC valueRunning valueCounter valueScore valueOperand old
  have beforeNextFrame (r : Register) (hr : r∈([2,3,9,15,16,17,18,21,23] : List Register)) :
      updated.registers r=s.registers r := by
    simp at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals
      exact (updateFrame _ (by unfold Online.OnlinePreserved;decide)).trans
        ((valueFrame _ (by decide) (by decide)).trans (dotFrame _ (by unfold DotPreserved;decide)))
  let kptr:=elementAddress p .k (key.val*p.d.toNat)
  let vptr:=elementAddress p .v (key.val*p.d.toNat+col.val)
  let stride:=BitVec.ofNat 64 (4*p.d.toNat)
  let next:=Online.nextPrefix updated kptr vptr stride key.val 4
  have nextRun:=Online.next_run_of_update (initial:=initial) p profile thread (e.execution.oracle thread) updated
    kptr vptr stride key.val (((current+8+9*p.d.toNat)+2)+2+Online.updateSteps key.val)
    updatePC updateRunning
    ((beforeNextFrame 16 (by simp)).trans registers.kRow)
    ((beforeNextFrame 17 (by simp)).trans registers.vCell)
    ((beforeNextFrame 18 (by simp)).trans registers.stride)
    ((beforeNextFrame 9 (by simp)).trans registers.counter) updateRun 4 (by omega)
  have nextControl:=Online.next_prefix_frame updated kptr vptr stride key.val 4 (by omega)
  have nextRegisters:=Online.next_registers updated kptr vptr stride key.val
  have constantFrame (r : Register) (hr : r∈([2,3,15,18,21,23] : List Register)) :
      next.registers r=s.registers r := by
    simp at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl
    all_goals
      exact (Online.next_register_frame updated kptr vptr stride key.val _ (by decide) (by decide) (by decide)).trans
        (beforeNextFrame _ (by simp))
  refine ⟨next,?_,nextControl.1,nextControl.2.1.trans updateRunning,?_,?_⟩
  · have index : (((current+8+9*p.d.toNat)+2)+2+Online.updateSteps key.val)+4=
        current+iterationSteps p key.val := by unfold iterationSteps;omega
    rw [index] at nextRun
    exact nextRun
  · constructor
    · exact (constantFrame 2 (by simp)).trans registers.keys
    · exact (constantFrame 3 (by simp)).trans registers.dimension
    · exact nextRegisters.2.2
    · exact (constantFrame 15 (by simp)).trans registers.qRow
    · have closed : kptr+stride=elementAddress p .k ((key.val+1)*p.d.toNat) := by
        simpa only [kptr,stride,Nat.add_zero] using next_matrix_pointer p .k key.val 0
      simpa only [closed] using nextRegisters.1
    · simpa only [vptr,stride,next_matrix_pointer] using nextRegisters.2.1
    · exact (constantFrame 18 (by simp)).trans registers.stride
    · exact (constantFrame 21 (by simp)).trans registers.output
    · exact (constantFrame 23 (by simp)).trans registers.scale
  · obtain ⟨maximum,hm,hl,ho⟩:=updateInvariant
    exact ⟨maximum,
      (Online.next_register_frame updated kptr vptr stride key.val 24 (by decide) (by decide) (by decide)).trans hm,
      (Online.next_register_frame updated kptr vptr stride key.val 25 (by decide) (by decide) (by decide)).trans hl,
      (Online.next_register_frame updated kptr vptr stride key.val 26 (by decide) (by decide) (by decide)).trans ho⟩

#print axioms next_matrix_pointer
#print axioms consistent_iteration

def loopTime (p : Params) : Nat → Nat
  | 0=>35
  | count+1=>loopTime p count+iterationSteps p count

/-- Every finite actual prefix through the whole key loop, including the
first iteration's initialization and later online updates. -/
theorem consistent_outer_prefix (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (q : Matrix p.m.toNat p.d.toNat) (k v : Matrix p.n.toNat p.d.toNat) (alpha : ℝ)
    (pre : Pre p initial q k v alpha)
    (e : ObservedExecution (kernel p profile initial)) (consistent : Consistent e) (complete : e.execution.Complete)
    (w : ConsistencyWitness) (constraints : CandidateConstraints e w)
    (thread : ThreadCoord (geometry p)) (start : MachineState)
    (row : Fin p.m.toNat) (col : Fin p.d.toNat)
    (runStart : runState (initial:=initial) p profile thread (e.execution.oracle thread) 35=start)
    (startPC : start.pc=35) (startRunning : start.status=.running)
    (startRegisters : LoopRegisters p alpha row col 0 start) :
    ∀ count,count≤p.n.toNat →
      ∃ next : MachineState,
        runState (initial:=initial) p profile thread (e.execution.oracle thread) (loopTime p count)=next ∧
        next.pc=35 ∧ next.status=.running ∧ LoopRegisters p alpha row col count next ∧
        (count=0 ∨ Online.OnlineInvariant next (scoresFor p q k alpha row) (valuesFor p v col) count) := by
  intro count bound
  induction count with
  | zero=>exact ⟨start,runStart,startPC,startRunning,startRegisters,Or.inl rfl⟩
  | succ count ih=>
    obtain ⟨previous,runPrevious,previousPC,previousRunning,registers,invariant⟩:=ih (by omega)
    have active : count<p.n.toNat:=by omega
    obtain ⟨next,runNext,nextPC,nextRunning,nextRegisters,nextInvariant⟩:=
      consistent_iteration p profile initial q k v alpha pre e consistent complete w constraints
        thread (loopTime p count) previous row col ⟨count,active⟩ runPrevious previousPC
        previousRunning registers invariant
    exact ⟨next,runNext,nextPC,nextRunning,nextRegisters,Or.inr nextInvariant⟩

/-- The actual N-key loop reaches the final division with the proved
normalizer/numerator and the original output address. -/
theorem consistent_outer_to_division (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (q : Matrix p.m.toNat p.d.toNat) (k v : Matrix p.n.toNat p.d.toNat) (alpha : ℝ)
    (pre : Pre p initial q k v alpha)
    (e : ObservedExecution (kernel p profile initial)) (consistent : Consistent e) (complete : e.execution.Complete)
    (w : ConsistencyWitness) (constraints : CandidateConstraints e w)
    (thread : ThreadCoord (geometry p)) (start : MachineState)
    (row : Fin p.m.toNat) (col : Fin p.d.toNat)
    (runStart : runState (initial:=initial) p profile thread (e.execution.oracle thread) 35=start)
    (startPC : start.pc=35) (startRunning : start.status=.running)
    (startRegisters : LoopRegisters p alpha row col 0 start) (positive : 0<p.n.toNat) :
    ∃ finish : MachineState,
      runState (initial:=initial) p profile thread (e.execution.oracle thread) (loopTime p p.n.toNat+2)=finish ∧
      finish.pc=71 ∧ finish.status=.running ∧
      Online.OnlineInvariant finish (scoresFor p q k alpha row) (valuesFor p v col) p.n.toNat ∧
      finish.registers 21=some (.bits 64 (elementAddress p .o (row.val*p.d.toNat+col.val))) := by
  obtain ⟨last,runLast,lastPC,lastRunning,lastRegisters,lastInvariant⟩:=
    consistent_outer_prefix p profile initial q k v alpha pre e consistent complete w constraints
      thread start row col runStart startPC startRunning startRegisters p.n.toNat (by omega)
  have finalInvariant:=lastInvariant.resolve_left (Nat.ne_of_gt positive)
  let finish:=loopGuarded last p.n p.n.toNat
  have hrun:=loop_guard_of_prefix (initial:=initial) p profile thread (e.execution.oracle thread) last p.n p.n.toNat
    (loopTime p p.n.toNat) lastPC lastRunning lastRegisters.counter lastRegisters.keys runLast
  refine ⟨finish,hrun,?_,?_,?_,?_⟩
  · simp [finish,loopGuarded,Dot.loop_guard_at_limit]
  · simpa only [finish,loopGuarded,Dot.loop_guard_at_limit,reduceIte,loopCompared,
      MachineState.write,MachineState.advance] using lastRunning
  · obtain ⟨maximum,hm,hl,ho⟩:=finalInvariant
    exact ⟨maximum,(guard_register_frame last p.n p.n.toNat 24 (by decide)).trans hm,
      (guard_register_frame last p.n p.n.toNat 25 (by decide)).trans hl,
      (guard_register_frame last p.n p.n.toNat 26 (by decide)).trans ho⟩
  · exact (guard_register_frame last p.n p.n.toNat 21 (by decide)).trans lastRegisters.output

#print axioms consistent_outer_prefix
#print axioms consistent_outer_to_division

end FlashAttention.Outer
