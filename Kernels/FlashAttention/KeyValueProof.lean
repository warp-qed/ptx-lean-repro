
import Kernels.FlashAttention.DotValueProof
namespace FlashAttention.Outer
open PTX.Model

def DotPreserved (r : Register) : Prop :=
  r≠0 ∧ r≠10 ∧ r≠19 ∧ r≠20 ∧ r≠27 ∧ r≠28 ∧ r≠29

theorem guard_register_frame (s : MachineState) (n : BitVec 32) (j : Nat)
    (r : Register) (hr : r≠0) :
    (loopGuarded s n j).registers r=s.registers r := by
  unfold loopGuarded
  split <;> simp [loopCompared,MachineState.write,MachineState.advance,PTX.put,hr]

theorem reset_register_frame (s : MachineState) (qptr kptr : BitVec 64)
    (r : Register) (h27 : r≠27) (h10 : r≠10) (h19 : r≠19) (h20 : r≠20)
    (count : Nat) (hc : count≤4) :
    (resetPrefix s qptr kptr count).registers r=s.registers r := by
  induction count with
  | zero=>rfl
  | succ count ih=>
    have hlt : count<4:=by omega
    have hn : r≠resetDst ⟨count,hlt⟩ := by
      have hh : count=0 ∨ count=1 ∨ count=2 ∨ count=3:=by omega
      rcases hh with hh|hh|hh|hh <;> subst count <;> simpa [resetDst]
    simp only [resetPrefix,hlt,reduceDIte,MachineState.write,MachineState.advance,PTX.put,hn,ite_false]
    exact ih (by omega)

theorem dot_guard_register_frame (s : MachineState) (dimension : BitVec 32) (j : Nat)
    (r : Register) (hr : r≠0) :
    (Dot.loopGuarded s dimension j).registers r=s.registers r := by
  unfold Dot.loopGuarded
  split <;> simp [Dot.loopCompared,MachineState.write,MachineState.advance,PTX.put,hr]

/-- Actual dot computation from an arbitrary active outer-loop entry.
The frame retains every register needed by the following online update. -/
theorem consistent_key_dot_value (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (q : Matrix p.m.toNat p.d.toNat) (k v : Matrix p.n.toNat p.d.toNat) (alpha : ℝ)
    (pre : Pre p initial q k v alpha)
    (e : ObservedExecution (kernel p profile initial)) (consistent : Consistent e) (complete : e.execution.Complete)
    (w : ConsistencyWitness) (constraints : CandidateConstraints e w)
    (thread : ThreadCoord (geometry p)) (current : Nat) (s : MachineState)
    (row : Fin p.m.toNat) (key : Fin p.n.toNat)
    (hcurrent : runState (initial:=initial) p profile thread (e.execution.oracle thread) current=s)
    (hpc : s.pc=35) (hs : s.status=.running)
    (hj : s.registers 9=some (.bits 32 (BitVec.ofNat 32 key.val)))
    (hn : s.registers 2=some (.bits 32 p.n))
    (hd : s.registers 3=some (.bits 32 p.d))
    (hq : s.registers 15=some (.bits 64 (elementAddress p .q (row.val*p.d.toNat))))
    (hk : s.registers 16=some (.bits 64 (elementAddress p .k (key.val*p.d.toNat)))) :
    ∃ scoreState : MachineState,
      runState (initial:=initial) p profile thread (e.execution.oracle thread) (current+8+9*p.d.toNat)=scoreState ∧
      scoreState.pc=50 ∧ scoreState.status=.running ∧
      scoreState.registers 27=some (.real .f32 (dot p q k row key)) ∧
      ∀ r : Register,DotPreserved r → scoreState.registers r=s.registers r := by
  let qptr:=elementAddress p .q (row.val*p.d.toNat)
  let kptr:=elementAddress p .k (key.val*p.d.toNat)
  let guard:=loopGuarded s p.n key.val
  let entry:=resetPrefix guard qptr kptr 4
  have active:=Dot.loop_guard_active p.n key.val key.isLt
  have hguard:=loop_guard_of_prefix (initial:=initial) p profile thread (e.execution.oracle thread) s p.n key.val current
    hpc hs hj hn hcurrent
  have hgp : guard.pc=37 := by
    simp [guard,loopGuarded,active,loopCompared,MachineState.write,MachineState.advance,hpc]
  have hgs : guard.status=.running := by
    simp [guard,loopGuarded,active,loopCompared,MachineState.write,MachineState.advance,hs]
  have hgd : guard.registers 3=some (.bits 32 p.d) :=
    (guard_register_frame s p.n key.val 3 (by decide)).trans hd
  have hgq : guard.registers 15=some (.bits 64 qptr) :=
    (guard_register_frame s p.n key.val 15 (by decide)).trans hq
  have hgk : guard.registers 16=some (.bits 64 kptr) :=
    (guard_register_frame s p.n key.val 16 (by decide)).trans hk
  have hreset:=reset_run_of_guard (initial:=initial) p profile thread (e.execution.oracle thread) guard qptr kptr
    (current+2) hgp hgs hgq hgk hguard 4 (by omega)
  have runEntry : runState (initial:=initial) p profile thread (e.execution.oracle thread) (current+6)=entry := by
    simpa only [entry,Nat.add_assoc] using hreset
  have base : Dot.LoopInvariant entry p.d 0 0 qptr kptr :=
    reset_dot_invariant guard p.d qptr kptr hgp hgs hgd
  obtain ⟨history,hlen,hvalid,hrun,hscore,hacc⟩:=Dot.consistent_complete_dot p profile initial q k v alpha
    pre e consistent complete w constraints thread (current+6) entry row key runEntry base
  have invariant:=Dot.history_invariant (initial:=initial) p thread (e.execution.oracle thread) entry p.d qptr kptr
    base history hvalid
  let scoreState:=Dot.loopGuarded (Dot.historyState p thread entry p.d qptr kptr history) p.d p.d.toNat
  refine ⟨scoreState,?_,hscore,?_,hacc,?_⟩
  · have index : (current+6)+9*p.d.toNat+2=current+8+9*p.d.toNat:=by omega
    rw [index] at hrun
    exact hrun
  · simpa only [scoreState,Dot.loopGuarded,Dot.loop_guard_at_limit,reduceIte,Dot.loopCompared,
      MachineState.write,MachineState.advance] using invariant.running
  · intro r hr
    obtain ⟨h0,h10,h19,h20,h27,h28,h29⟩:=hr
    exact (dot_guard_register_frame _ p.d p.d.toNat r h0).trans
      ((Dot.history_register_frame (initial:=initial) p thread (e.execution.oracle thread) entry p.d qptr kptr
        history hvalid r h0 h28 h29 h27 h19 h20 h10).trans
        ((reset_register_frame guard qptr kptr r h27 h10 h19 h20 4 (by omega)).trans
          (guard_register_frame s p.n key.val r h0)))

#print axioms guard_register_frame
#print axioms reset_register_frame
#print axioms dot_guard_register_frame
#print axioms consistent_key_dot_value
end FlashAttention.Outer

namespace FlashAttention.Online
open PTX.Model

/-- The real V load and score multiplication, constrained by the original
execution graph; the result is ready for the source's first/general branch. -/
theorem consistent_score_value (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (q : Matrix p.m.toNat p.d.toNat) (k v : Matrix p.n.toNat p.d.toNat) (alpha : ℝ)
    (pre : Pre p initial q k v alpha)
    (e : ObservedExecution (kernel p profile initial)) (consistent : Consistent e) (complete : e.execution.Complete)
    (w : ConsistencyWitness) (constraints : CandidateConstraints e w)
    (thread : ThreadCoord (geometry p)) (current : Nat) (s : MachineState)
    (row : Fin p.m.toNat) (key : Fin p.n.toNat) (col : Fin p.d.toNat)
    (hcurrent : runState (initial:=initial) p profile thread (e.execution.oracle thread) current=s)
    (hpc : s.pc=50) (hs : s.status=.running)
    (hd : s.registers 27=some (.real .f32 (dot p q k row key)))
    (hscale : s.registers 23=some (.real .f32 (alpha/Real.log 2)))
    (hvptr : s.registers 17=some (.bits 64 (elementAddress p .v (key.val*p.d.toNat+col.val)))) :
    ∃ valueState : MachineState,
      runState (initial:=initial) p profile thread (e.execution.oracle thread) (current+2)=valueState ∧
      valueState.pc=52 ∧ valueState.status=.running ∧
      valueState.registers 30=some (.real .f32 (scoresFor p q k alpha row key.val)) ∧
      valueState.registers 31=some (.real .f32 (v key col)) ∧
      ∀ r : Register,r≠30 → r≠31 → valueState.registers r=s.registers r := by
  let score:=scoreResult s (dot p q k row key) (alpha/Real.log 2)
  have scoreRun : runState (initial:=initial) p profile thread (e.execution.oracle thread) (current+1)=score :=
    MachineState.run_step_of_eval program (geometry p) thread profile (memory (initial:=initial) p) (e.execution.oracle thread)
      current s score (.scalar scoreOpcode) hcurrent hs (by rw [hpc];exact score_source_fetch)
      (actual_score (initial:=initial) p profile thread (e.execution.oracle thread) s _ _ hd hscale)
  have scorePC : score.pc=51:=by change s.pc+1=51;rw [hpc]
  have scoreRunning : score.status=.running:=hs
  have scorePtr : score.registers 17=some (.bits 64 (elementAddress p .v (key.val*p.d.toNat+col.val))) := by
    simpa [score,scoreResult,MachineState.write,MachineState.advance,PTX.put] using hvptr
  have expected:=consistent_v_load_value p profile initial q k v alpha pre e consistent complete
    w constraints thread (current+1) score valueLoad key col scoreRun scoreRunning
    (by rw [scorePC];exact value_source_fetch) rfl rfl
    (value_pointer_of_register p thread score _ scorePtr)
  change e.execution.oracle thread s.query=.scalar (.real .f32 (v key col)) at expected
  obtain ⟨value,access,oracle,valid,hrun⟩:=complete_score_value (initial:=initial) p profile thread (e.execution.oracle thread)
    (e.execution.steps thread) current s (dot p q k row key) (alpha/Real.log 2)
    (elementAddress p .v (key.val*p.d.toNat+col.val)) (complete thread) hcurrent hpc hs hd hscale hvptr
  have hvalue : value=v key col := by simpa using oracle.symm.trans expected
  subst value
  let result:=valueReadResult p thread score (v key col) access
  refine ⟨result,hrun,?_,?_,?_,?_,?_⟩
  · change s.pc+1+1=52
    omega
  · exact hs
  · simp [result,valueReadResult,score,scoreResult,MachineState.write,MachineState.advance,
      MachineState.emitMemory,PTX.put,scoresFor,key.isLt,mul_comm]
  · simp [result,valueReadResult,MachineState.write,PTX.put]
  · intro r h30 h31
    simp [result,valueReadResult,score,scoreResult,MachineState.write,MachineState.advance,
      MachineState.emitMemory,PTX.put,h30,h31]
#print axioms consistent_score_value
end FlashAttention.Online
