
import Kernels.FlashAttention.WitnessDotProof
namespace FlashAttention.Witness
open PTX.Model
open FlashAttention.Outer

theorem run_key_dot (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (q : Matrix p.m.toNat p.d.toNat) (k v : Matrix p.n.toNat p.d.toNat) (alpha : ℝ)
    (pre : Pre p initial q k v alpha) (thread : ThreadCoord (geometry p))
    (hr : row p thread<p.m.toNat) (hc : col p thread<p.d.toNat)
    (key : Fin p.n.toNat) (current : Nat) (s : MachineState)
    (hcurrent : runState (initial:=initial) p profile thread (oracle p q k v alpha thread) current=s)
    (hpc : s.pc=35) (hs : s.status=.running) (hquery : s.query=key.val*readsPerKey p)
    (registers : LoopRegisters p alpha ⟨row p thread,hr⟩ ⟨col p thread,hc⟩ key.val s) :
    ∃ score : MachineState,
      runState (initial:=initial) p profile thread (oracle p q k v alpha thread) (current+8+9*p.d.toNat)=score ∧
      score.pc=50 ∧ score.status=.running ∧ score.query=key.val*readsPerKey p+2*p.d.toNat ∧
      score.registers 27=some (.real .f32 (dot p q k ⟨row p thread,hr⟩ key)) ∧
      ∀ r : Register,DotPreserved r → score.registers r=s.registers r := by
  let O:=oracle p q k v alpha thread
  let qptr:=elementAddress p .q (row p thread*p.d.toNat)
  let kptr:=elementAddress p .k (key.val*p.d.toNat)
  let guard:=loopGuarded s p.n key.val
  let entry:=resetPrefix guard qptr kptr 4
  have active:=Dot.loop_guard_active p.n key.val key.isLt
  have hguard:=loop_guard_of_prefix (initial:=initial) p profile thread O s p.n key.val current
    hpc hs registers.counter registers.keys hcurrent
  have hgp : guard.pc=37 := by
    simp [guard,loopGuarded,active,loopCompared,MachineState.write,MachineState.advance,hpc]
  have hgs : guard.status=.running := by
    simp [guard,loopGuarded,active,loopCompared,MachineState.write,MachineState.advance,hs]
  have hgd : guard.registers 3=some (.bits 32 p.d) :=
    (guard_register_frame s p.n key.val 3 (by decide)).trans registers.dimension
  have hgq : guard.registers 15=some (.bits 64 qptr) :=
    (guard_register_frame s p.n key.val 15 (by decide)).trans registers.qRow
  have hgk : guard.registers 16=some (.bits 64 kptr) :=
    (guard_register_frame s p.n key.val 16 (by decide)).trans registers.kRow
  have hreset:=reset_run_of_guard (initial:=initial) p profile thread O guard qptr kptr
    (current+2) hgp hgs hgq hgk hguard 4 (by omega)
  have runEntry : runState (initial:=initial) p profile thread O (current+6)=entry := by
    simpa only [entry,Nat.add_assoc] using hreset
  have base : Dot.LoopInvariant entry p.d 0 0 qptr kptr :=
    reset_dot_invariant guard p.d qptr kptr hgp hgs hgd
  have entryQuery : entry.query=key.val*readsPerKey p := by
    rw [(reset_prefix_frame guard qptr kptr 4 (by omega)).2.2.1]
    simp [guard,loopGuarded,active,loopCompared,MachineState.write,MachineState.advance,hquery]
  obtain ⟨score,runScore,scorePC,scoreRunning,scoreQuery,scoreDot,frame⟩:=
    run_dot p profile initial q k v alpha pre thread hr hc key (current+6) entry runEntry entryQuery base
  refine ⟨score,?_,scorePC,scoreRunning,scoreQuery,scoreDot,?_⟩
  · have index : current+6+9*p.d.toNat+2=current+8+9*p.d.toNat:=by omega
    rw [index] at runScore
    exact runScore
  · intro r preserved
    obtain ⟨h0,h10,h19,h20,h27,h28,h29⟩:=preserved
    exact (frame r ⟨h0,h10,h19,h20,h27,h28,h29⟩).trans
      ((reset_register_frame guard qptr kptr r h27 h10 h19 h20 4 (by omega)).trans
        (guard_register_frame s p.n key.val r h0))

theorem run_score_value (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (q : Matrix p.m.toNat p.d.toNat) (k v : Matrix p.n.toNat p.d.toNat) (alpha : ℝ)
    (pre : Pre p initial q k v alpha) (thread : ThreadCoord (geometry p))
    (hr : row p thread<p.m.toNat) (hc : col p thread<p.d.toNat) (key : Fin p.n.toNat)
    (current : Nat) (s : MachineState)
    (hcurrent : runState (initial:=initial) p profile thread (oracle p q k v alpha thread) current=s)
    (hpc : s.pc=50) (hs : s.status=.running)
    (hquery : s.query=key.val*readsPerKey p+2*p.d.toNat)
    (hd : s.registers 27=some (.real .f32 (dot p q k ⟨row p thread,hr⟩ key)))
    (hscale : s.registers 23=some (.real .f32 (alpha/Real.log 2)))
    (hvptr : s.registers 17=some (.bits 64 (elementAddress p .v (key.val*p.d.toNat+col p thread)))) :
    ∃ result : MachineState,
      runState (initial:=initial) p profile thread (oracle p q k v alpha thread) (current+2)=result ∧
      result.pc=52 ∧ result.status=.running ∧ result.query=(key.val+1)*readsPerKey p ∧
      result.registers 30=some (.real .f32 (scoresFor p q k alpha ⟨row p thread,hr⟩ key.val)) ∧
      result.registers 31=some (.real .f32 (v key ⟨col p thread,hc⟩)) ∧
      ∀ r : Register,r≠30 → r≠31 → result.registers r=s.registers r := by
  let O:=oracle p q k v alpha thread
  let value:=v key ⟨col p thread,hc⟩
  let score:=Online.scoreResult s (dot p q k ⟨row p thread,hr⟩ key) (alpha/Real.log 2)
  let cell : Fin (p.elements .v):=⟨key.val*p.d.toNat+col p thread,matrix_cell_lt key.isLt hc⟩
  let access:=bufferAccess p .v cell value (pre.noWrap .v)
  let result:=Online.valueReadResult p thread score value access
  have scoreRun : runState (initial:=initial) p profile thread O (current+1)=score :=
    MachineState.run_step_of_eval program (geometry p) thread profile (memory (initial:=initial) p) O
      current s score (.scalar Online.scoreOpcode) hcurrent hs (by rw [hpc];exact Online.score_source_fetch)
      (Online.actual_score (initial:=initial) p profile thread O s _ _ hd hscale)
  have scorePC : score.pc=51:=by change s.pc+1=51;rw [hpc]
  have scoreRunning : score.status=.running:=hs
  have scorePtr : score.registers 17=some (.bits 64 (elementAddress p .v cell.val)) := by
    simpa [score,cell,Online.scoreResult,MachineState.write,MachineState.advance,PTX.put] using hvptr
  have expected : O score.query=.scalar (.real .f32 value) := by
    change O s.query=_
    rw [hquery]
    exact oracle_v p q k v alpha thread hr hc key
  have eval:=Online.actual_value_load (initial:=initial) p thread score O (elementAddress p .v cell.val) value access
    (Online.value_pointer_of_register p thread score _ scorePtr) expected
    (buffer_access_valid p initial q k v alpha pre thread .v cell value)
  have resultRun : runState (initial:=initial) p profile thread O (current+2)=result :=
    MachineState.run_step_of_eval program (geometry p) thread profile (memory (initial:=initial) p) O (current+1)
      score result (.load Online.valueLoad) scoreRun scoreRunning (by rw [scorePC];exact Online.value_source_fetch) eval
  refine ⟨result,resultRun,?_,hs,?_,?_,?_,?_⟩
  · change s.pc+1+1=52;omega
  · change s.query+1=(key.val+1)*readsPerKey p
    rw [hquery]
    unfold readsPerKey
    ring
  · simp [result,Online.valueReadResult,score,Online.scoreResult,MachineState.write,MachineState.advance,
      MachineState.emitMemory,PTX.put,scoresFor,key.isLt,mul_comm]
  · simp [result,Online.valueReadResult,MachineState.write,PTX.put,value]
  · intro r h30 h31
    simp [result,Online.valueReadResult,score,Online.scoreResult,MachineState.write,MachineState.advance,
      MachineState.emitMemory,PTX.put,h30,h31]

#print axioms run_key_dot
#print axioms run_score_value

open FlashAttention.Online
theorem run_online_update_with_query {initial : InitialMemory} (p : Params) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (current : Nat) (s : MachineState)
    (scores values : Nat → ℝ) (j : Nat) (bound : j<2^32)
    (hcurrent : runState (initial:=initial) p profile thread O current=s)
    (hpc : s.pc=52) (hs : s.status=.running)
    (hj : s.registers 9=some (.bits 32 (BitVec.ofNat 32 j)))
    (hscore : s.registers 30=some (.real .f32 (scores j)))
    (hvalue : s.registers 31=some (.real .f32 (values j)))
    (old : j=0 ∨ OnlineInvariant s scores values j) :
    ∃ next : MachineState,
      runState (initial:=initial) p profile thread O (current+2+updateSteps j)=next ∧
      next.pc=67 ∧ next.status=.running ∧ next.query=s.query ∧
      OnlineInvariant next scores values (j+1) ∧
      ∀ r : Register,OnlinePreserved r → next.registers r=s.registers r := by
  let guard:=firstGuarded s (BitVec.ofNat 32 j)
  have hguard:=first_guard_of_prefix (initial:=initial) p profile thread O s (BitVec.ofNat 32 j)
    current hpc hs hj hcurrent
  have hgs : guard.status=.running := by
    unfold guard firstGuarded
    split <;> simpa only [firstCompared,MachineState.write,MachineState.advance] using hs
  have query : guard.query=s.query := by
    unfold guard firstGuarded
    split <;> rfl
  have hscoreG : guard.registers 30=some (.real .f32 (scores j)) :=
    (first_guard_register_frame s _ 30 (by decide)).trans hscore
  have hvalueG : guard.registers 31=some (.real .f32 (values j)) :=
    (first_guard_register_frame s _ 31 (by decide)).trans hvalue
  by_cases zero : j=0
  · subst j
    have hgp : guard.pc=64 := by
      simp [guard,firstGuarded,key_zero_at 0 (by decide),firstCompared,MachineState.write,MachineState.advance]
    let next:=firstPrefix guard (scores 0) (values 0) 3
    have hrun:=first_run_of_branch (initial:=initial) p profile thread O guard (scores 0) (values 0)
      (current+2) hgp hgs hscoreG hvalueG hguard 3 (by omega)
    have frame:=first_prefix_frame guard (scores 0) (values 0) 3 (by omega)
    refine ⟨next,?_,?_,frame.2.1.trans hgs,frame.2.2.1.trans query,?_,?_⟩
    · simpa [updateSteps] using hrun
    · change guard.pc+3=67
      omega
    · exact ⟨scores 0,first_registers_online guard scores values⟩
    · intro r preserved
      obtain ⟨h0,h24,h25,h26,h32,h33,h34,h35⟩:=preserved
      exact (first_update_register_frame guard (scores 0) (values 0) r h24 h25 h26).trans
        (first_guard_register_frame s _ r h0)
  · have hz : keyZero (BitVec.ofNat 32 j)=false := by
      rw [key_zero_at j bound];simp [zero]
    have hgp : guard.pc=54 := by
      simp [guard,firstGuarded,hz,firstCompared,MachineState.write,MachineState.advance,hpc]
    obtain ⟨maximum,hm,hl,ho⟩:=old.resolve_left zero
    have hmg : guard.registers 24=some (.real .f32 maximum) :=
      (first_guard_register_frame s _ 24 (by decide)).trans hm
    have hlg : guard.registers 25=some (.real .f32 (FlashAttention.normalizer scores j maximum)) :=
      (first_guard_register_frame s _ 25 (by decide)).trans hl
    have hog : guard.registers 26=some (.real .f32 (FlashAttention.numerator scores values j maximum)) :=
      (first_guard_register_frame s _ 26 (by decide)).trans ho
    let next:=generalPrefix guard maximum (FlashAttention.normalizer scores j maximum)
      (FlashAttention.numerator scores values j maximum) (scores j) (values j) 10
    have hrun:=general_run_of_branch (initial:=initial) p profile thread O guard maximum
      (FlashAttention.normalizer scores j maximum) (FlashAttention.numerator scores values j maximum)
      (scores j) (values j) (current+2) hgp hgs hmg hlg hog hscoreG hvalueG hguard 10 (by omega)
    have frame:=general_prefix_frame guard maximum
      (FlashAttention.normalizer scores j maximum) (FlashAttention.numerator scores values j maximum)
      (scores j) (values j) 10 (by omega)
    refine ⟨next,?_,?_,frame.2.1.trans hgs,frame.2.2.1.trans query,?_,?_⟩
    · simpa only [updateSteps,ite_eq_right zero] using hrun
    · exact frame.1
    · exact ⟨max maximum (scores j),general_registers_online guard scores values j maximum⟩
    · intro r preserved
      obtain ⟨h0,h24,h25,h26,h32,h33,h34,h35⟩:=preserved
      exact (general_update_register_frame guard maximum
        (FlashAttention.normalizer scores j maximum) (FlashAttention.numerator scores values j maximum)
        (scores j) (values j) r h24 h25 h26 h32 h33 h34 h35).trans
        (first_guard_register_frame s _ r h0)


#print axioms run_online_update_with_query

/-- One constructed forward iteration. No completed execution or
consistency premise is used to establish the next machine state. -/
theorem run_iteration (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (q : Matrix p.m.toNat p.d.toNat) (k v : Matrix p.n.toNat p.d.toNat) (alpha : ℝ)
    (pre : Pre p initial q k v alpha) (thread : ThreadCoord (geometry p))
    (hr : row p thread<p.m.toNat) (hc : col p thread<p.d.toNat)
    (key : Fin p.n.toNat) (current : Nat) (s : MachineState)
    (hcurrent : runState (initial:=initial) p profile thread (oracle p q k v alpha thread) current=s)
    (hpc : s.pc=35) (hs : s.status=.running) (hquery : s.query=key.val*readsPerKey p)
    (registers : LoopRegisters p alpha ⟨row p thread,hr⟩ ⟨col p thread,hc⟩ key.val s)
    (previous : key.val=0 ∨ Online.OnlineInvariant s
      (scoresFor p q k alpha ⟨row p thread,hr⟩) (valuesFor p v ⟨col p thread,hc⟩) key.val) :
    ∃ next : MachineState,
      runState (initial:=initial) p profile thread (oracle p q k v alpha thread) (current+iterationSteps p key.val)=next ∧
      next.pc=35 ∧ next.status=.running ∧ next.query=(key.val+1)*readsPerKey p ∧
      LoopRegisters p alpha ⟨row p thread,hr⟩ ⟨col p thread,hc⟩ (key.val+1) next ∧
      Online.OnlineInvariant next (scoresFor p q k alpha ⟨row p thread,hr⟩)
        (valuesFor p v ⟨col p thread,hc⟩) (key.val+1) := by
  let scores:=scoresFor p q k alpha ⟨FlashAttention.row p thread,hr⟩
  let values:=valuesFor p v ⟨FlashAttention.col p thread,hc⟩
  obtain ⟨scoreState,scoreRun,scorePC,scoreRunning,scoreQuery,scoreDot,dotFrame⟩:=
    run_key_dot p profile initial q k v alpha pre thread hr hc key current s hcurrent hpc hs hquery registers
  obtain ⟨valueState,valueRun,valuePC,valueRunning,valueQuery,valueScore,valueValue,valueFrame⟩:=
    run_score_value p profile initial q k v alpha pre thread hr hc key
      (current+8+9*p.d.toNat) scoreState scoreRun scorePC scoreRunning scoreQuery scoreDot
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
  obtain ⟨updated,updateRun,updatePC,updateRunning,updateQuery,updateInvariant,updateFrame⟩:=
    run_online_update_with_query (initial:=initial) p profile thread (oracle p q k v alpha thread)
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
  let vptr:=elementAddress p .v (key.val*p.d.toNat+FlashAttention.col p thread)
  let stride:=BitVec.ofNat 64 (4*p.d.toNat)
  let next:=Online.nextPrefix updated kptr vptr stride key.val 4
  have nextRun:=Online.next_run_of_update (initial:=initial) p profile thread (oracle p q k v alpha thread) updated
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
  refine ⟨next,?_,nextControl.1,nextControl.2.1.trans updateRunning,nextControl.2.2.1.trans (updateQuery.trans valueQuery),?_,?_⟩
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
#print axioms run_iteration
end FlashAttention.Witness
