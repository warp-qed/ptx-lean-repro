
import Kernels.FlashAttention.WitnessObservationProof
namespace FlashAttention.Witness
open PTX.Model
open FlashAttention.Outer

noncomputable def dotEvents (p : Params) (initial : InitialMemory)
    (q : Matrix p.m.toNat p.d.toNat) (k v : Matrix p.n.toNat p.d.toNat) (alpha : ℝ)
    (pre : Pre p initial q k v alpha) (thread : ThreadCoord (geometry p))
    (hr : row p thread<p.m.toNat) (key : Fin p.n.toNat) (instruction : Nat) : List (Event SymbolicByte) :=
  Dot.historyEvents p thread instruction (dotHistory p initial q k v alpha pre ⟨row p thread,hr⟩ key p.d.toNat)

/-- Exact actual D-loop events and instruction clock, for constructing the
same witness graph's read-source and ordering obligations. -/
theorem run_dot_trace (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (q : Matrix p.m.toNat p.d.toNat) (k v : Matrix p.n.toNat p.d.toNat) (alpha : ℝ)
    (pre : Pre p initial q k v alpha) (thread : ThreadCoord (geometry p))
    (hr : row p thread<p.m.toNat) (hc : col p thread<p.d.toNat)
    (key : Fin p.n.toNat) (entryStep : Nat) (entry : MachineState)
    (runEntry : runState (initial:=initial) p profile thread (oracle p q k v alpha thread) entryStep=entry)
    (entryQuery : entry.query=key.val*readsPerKey p)
    (base : Dot.LoopInvariant entry p.d 0 0
      (elementAddress p .q (row p thread*p.d.toNat)) (elementAddress p .k (key.val*p.d.toNat))) :
    let score:=runState (initial:=initial) p profile thread (oracle p q k v alpha thread) (entryStep+9*p.d.toNat+2)
    score.events=entry.events++dotEvents p initial q k v alpha pre thread hr key entry.instruction ∧
    score.instruction=entry.instruction+9*p.d.toNat+2 := by
  dsimp only
  let history:=dotHistory p initial q k v alpha pre ⟨row p thread,hr⟩ key p.d.toNat
  have length : history.length=p.d.toNat:=dot_history_length p initial q k v alpha pre _ key _ (by omega)
  have valid:=dot_history_valid p initial q k v alpha pre thread hr hc key entry entryQuery p.d.toNat (by omega)
  have inv:=Dot.history_invariant (initial:=initial) p thread (oracle p q k v alpha thread) entry p.d _ _ base history valid
  have historyRun:=Dot.run_history_of_valid (initial:=initial) p profile thread (oracle p q k v alpha thread) entryStep entry p.d _ _
    base runEntry history valid
  rw [length] at historyRun
  have counter : (Dot.historyState p thread entry p.d
      (elementAddress p .q (row p thread*p.d.toNat)) (elementAddress p .k (key.val*p.d.toNat)) history).registers 10=
      some (.bits 32 (BitVec.ofNat 32 p.d.toNat)) := by simpa only [length] using inv.counter
  have guardRun:=Dot.loop_guard_of_prefix (initial:=initial) p profile thread (oracle p q k v alpha thread) _ p.d p.d.toNat
    (entryStep+9*p.d.toNat) inv.pc inv.running counter inv.inner historyRun
  rw [guardRun]
  simp only [Dot.loopGuarded,Dot.loop_guard_at_limit,reduceIte,Dot.loopCompared,
    MachineState.write,MachineState.advance]
  constructor
  · exact Dot.history_events (initial:=initial) p thread (oracle p q k v alpha thread) entry p.d _ _ history valid
  · rw [(Dot.history_metadata p thread (oracle p q k v alpha thread) entry p.d _ _ history valid).2,length]

#print axioms run_dot_trace
theorem run_key_dot_trace (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (q : Matrix p.m.toNat p.d.toNat) (k v : Matrix p.n.toNat p.d.toNat) (alpha : ℝ)
    (pre : Pre p initial q k v alpha) (thread : ThreadCoord (geometry p))
    (hr : row p thread<p.m.toNat) (hc : col p thread<p.d.toNat)
    (key : Fin p.n.toNat) (current : Nat) (s : MachineState)
    (hcurrent : runState (initial:=initial) p profile thread (oracle p q k v alpha thread) current=s)
    (hpc : s.pc=35) (hs : s.status=.running) (hquery : s.query=key.val*readsPerKey p)
    (registers : LoopRegisters p alpha ⟨row p thread,hr⟩ ⟨col p thread,hc⟩ key.val s) :
    let score:=runState (initial:=initial) p profile thread (oracle p q k v alpha thread) (current+8+9*p.d.toNat)
    score.events=s.events++dotEvents p initial q k v alpha pre thread hr key (s.instruction+6) ∧
    score.instruction=s.instruction+8+9*p.d.toNat := by
  dsimp only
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
  have trace:=run_dot_trace p profile initial q k v alpha pre thread hr hc key
    (current+6) entry runEntry entryQuery base
  have index : current+6+9*p.d.toNat+2=current+8+9*p.d.toNat:=by omega
  dsimp only at trace
  rw [index] at trace
  have entryEvents : entry.events=s.events := by
    rw [(reset_prefix_frame guard qptr kptr 4 (by omega)).2.2.2.2]
    simp [guard,loopGuarded,active,loopCompared,MachineState.write,MachineState.advance]
  have entryInstruction : entry.instruction=s.instruction+6 := by
    rw [(reset_prefix_frame guard qptr kptr 4 (by omega)).2.2.2.1]
    simp [guard,loopGuarded,active,loopCompared,MachineState.write,MachineState.advance,Nat.add_assoc]
  constructor
  · simpa only [entryEvents,entryInstruction] using trace.1
  · rw [trace.2,entryInstruction]
    omega

#print axioms run_key_dot_trace
theorem run_score_value_trace (p : Params) (profile : MachineProfile) (initial : InitialMemory)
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
    let result:=runState (initial:=initial) p profile thread (oracle p q k v alpha thread) (current+2)
    let access:=bufferAccess p .v
      ⟨key.val*p.d.toNat+col p thread,matrix_cell_lt key.isLt hc⟩
      (v key ⟨col p thread,hc⟩) (pre.noWrap .v)
    result.events=s.events++[Dot.inputEvent p thread (s.instruction+1) access] ∧
    result.instruction=s.instruction+2 := by
  dsimp only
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
  rw [resultRun]
  constructor
  · rfl
  · rfl

#print axioms run_score_value_trace

open FlashAttention.Online
theorem run_online_update_with_trace {initial : InitialMemory} (p : Params) (profile : MachineProfile)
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
      next.pc=67 ∧ next.status=.running ∧ next.query=s.query ∧ next.events=s.events ∧ next.instruction=s.instruction+2+updateSteps j ∧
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
  have guardClock : guard.instruction=s.instruction+2 := by
    unfold guard firstGuarded
    split <;> rfl
  have guardEvents : guard.events=s.events := by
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
    refine ⟨next,?_,?_,frame.2.1.trans hgs,frame.2.2.1.trans query,frame.2.2.2.2.trans guardEvents,?_,?_,?_⟩
    · simpa [updateSteps] using hrun
    · change guard.pc+3=67
      omega
    · simpa [guardClock,updateSteps] using frame.2.2.2.1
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
    refine ⟨next,?_,?_,frame.2.1.trans hgs,frame.2.2.1.trans query,frame.2.2.2.2.trans guardEvents,?_,?_,?_⟩
    · simpa only [updateSteps,ite_eq_right zero] using hrun
    · exact frame.1
    · simpa only [guardClock,updateSteps,ite_eq_right zero] using frame.2.2.2.1
    · exact ⟨max maximum (scores j),general_registers_online guard scores values j maximum⟩
    · intro r preserved
      obtain ⟨h0,h24,h25,h26,h32,h33,h34,h35⟩:=preserved
      exact (general_update_register_frame guard maximum
        (FlashAttention.normalizer scores j maximum) (FlashAttention.numerator scores values j maximum)
        (scores j) (values j) r h24 h25 h26 h32 h33 h34 h35).trans
        (first_guard_register_frame s _ r h0)



#print axioms run_online_update_with_trace

noncomputable def iterationEvents (p : Params) (initial : InitialMemory)
    (q : Matrix p.m.toNat p.d.toNat) (k v : Matrix p.n.toNat p.d.toNat) (alpha : ℝ)
    (pre : Pre p initial q k v alpha) (thread : ThreadCoord (geometry p))
    (hr : row p thread<p.m.toNat) (hc : col p thread<p.d.toNat)
    (key : Fin p.n.toNat) (instruction : Nat) : List (Event SymbolicByte) :=
  dotEvents p initial q k v alpha pre thread hr key (instruction+6)++
    [Dot.inputEvent p thread (instruction+9+9*p.d.toNat)
      (bufferAccess p .v ⟨key.val*p.d.toNat+col p thread,matrix_cell_lt key.isLt hc⟩
        (v key ⟨col p thread,hc⟩) (pre.noWrap .v))]

theorem run_iteration_with_trace (p : Params) (profile : MachineProfile) (initial : InitialMemory)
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
      next.events=s.events++iterationEvents p initial q k v alpha pre thread hr hc key s.instruction ∧
      next.instruction=s.instruction+iterationSteps p key.val ∧
      LoopRegisters p alpha ⟨row p thread,hr⟩ ⟨col p thread,hc⟩ (key.val+1) next ∧
      Online.OnlineInvariant next (scoresFor p q k alpha ⟨row p thread,hr⟩)
        (valuesFor p v ⟨col p thread,hc⟩) (key.val+1) := by
  let scores:=scoresFor p q k alpha ⟨FlashAttention.row p thread,hr⟩
  let values:=valuesFor p v ⟨FlashAttention.col p thread,hc⟩
  obtain ⟨scoreState,scoreRun,scorePC,scoreRunning,scoreQuery,scoreDot,dotFrame⟩:=
    run_key_dot p profile initial q k v alpha pre thread hr hc key current s hcurrent hpc hs hquery registers
  have scoreTrace:=run_key_dot_trace p profile initial q k v alpha pre thread hr hc key current s
    hcurrent hpc hs hquery registers
  dsimp only at scoreTrace
  rw [scoreRun] at scoreTrace
  obtain ⟨valueState,valueRun,valuePC,valueRunning,valueQuery,valueScore,valueValue,valueFrame⟩:=
    run_score_value p profile initial q k v alpha pre thread hr hc key
      (current+8+9*p.d.toNat) scoreState scoreRun scorePC scoreRunning scoreQuery scoreDot
      ((dotFrame 23 (by unfold DotPreserved;decide)).trans registers.scale)
      ((dotFrame 17 (by unfold DotPreserved;decide)).trans registers.vCell)
  have valueTrace:=run_score_value_trace p profile initial q k v alpha pre thread hr hc key
    (current+8+9*p.d.toNat) scoreState scoreRun scorePC scoreRunning scoreQuery scoreDot
    ((dotFrame 23 (by unfold DotPreserved;decide)).trans registers.scale)
    ((dotFrame 17 (by unfold DotPreserved;decide)).trans registers.vCell)
  dsimp only at valueTrace
  rw [valueRun] at valueTrace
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
  obtain ⟨updated,updateRun,updatePC,updateRunning,updateQuery,updateEvents,updateClock,updateInvariant,updateFrame⟩:=
    run_online_update_with_trace (initial:=initial) p profile thread (oracle p q k v alpha thread)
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
  refine ⟨next,?_,nextControl.1,nextControl.2.1.trans updateRunning,nextControl.2.2.1.trans (updateQuery.trans valueQuery),?_,?_,?_,?_⟩
  · have index : (((current+8+9*p.d.toNat)+2)+2+Online.updateSteps key.val)+4=
        current+iterationSteps p key.val := by unfold iterationSteps;omega
    rw [index] at nextRun
    exact nextRun
  · have valueClock : scoreState.instruction+1=s.instruction+9+9*p.d.toNat := by
      rw [scoreTrace.2]
      omega
    change (Online.nextPrefix updated kptr vptr stride key.val 4).events=_
    rw [nextControl.2.2.2.2,updateEvents,valueTrace.1,scoreTrace.1,valueClock]
    simp only [iterationEvents,List.append_assoc]
  · change (Online.nextPrefix updated kptr vptr stride key.val 4).instruction=_
    rw [nextControl.2.2.2.1,updateClock,valueTrace.2,scoreTrace.2]
    unfold iterationSteps
    omega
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

#print axioms run_iteration_with_trace
theorem initial_trace (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (q : Matrix p.m.toNat p.d.toNat) (k v : Matrix p.n.toNat p.d.toNat) (alpha : ℝ)
    (pre : Pre p initial q k v alpha) (thread : ThreadCoord (geometry p))
    (hr : row p thread<p.m.toNat) (hc : col p thread<p.d.toNat) :
    let start:=parameterPrefix p thread (parameterArguments p alpha) 8
    let entry:=runState (initial:=initial) p profile thread (oracle p q k v alpha thread) 35
    entry.events=start.events ∧ entry.instruction=36 := by
  dsimp only
  let O:=oracle p q k v alpha thread
  let answers:=parameterArguments p alpha
  let start:=parameterPrefix p thread answers 8
  have runStart : runState (initial:=initial) p profile thread O 8=start:=witness_parameter_prefix p profile initial q k v alpha pre thread 8 (by omega)
  have parameterFrame:=parameter_prefix_frame p thread answers 8 (by omega)
  have parameters (slot : ParameterSlot) :
      start.registers (slotDst slot)=some (parameterExpectedValue p alpha slot) :=
    parameter_prefix_register p thread answers slot
  have hrow:=row_active_of_lt p thread pre.rowNoWrap hr
  have hcol:=col_active_of_lt p thread pre.colNoWrap hc
  have hkey:=active_keys_nonzero p initial q k v alpha pre thread hrow hcol
  have coordinatesRun:=run_coordinates (initial:=initial) p profile thread O start runStart parameterFrame.1 parameterFrame.2.1 8 (by omega)
  have rowRun:=row_guard_of_coordinate_prefix (initial:=initial) p profile thread O start p.m parameterFrame.1 parameterFrame.2.1
    (parameters 4) coordinatesRun
  have colRun:=col_guard_of_row_prefix (initial:=initial) p profile thread O start p.m p.d parameterFrame.1 parameterFrame.2.1
    (parameters 6) hrow rowRun
  have keyRun:=key_guard_of_col_prefix (initial:=initial) p profile thread O start p.m p.d p.n parameterFrame.1 parameterFrame.2.1
    (parameters 5) hrow hcol colRun
  have initRun:=initial_prefix_of_dispatch (initial:=initial) p profile thread O start alpha parameterFrame.1 parameterFrame.2.1
    parameters hrow hcol hkey keyRun 13 (by omega)
  let entry:=initialPrefix p thread start 13
  have initFrame:=initial_prefix_frame p thread start 13 (by omega)
  have coordinates:=coordinate_prefix_frame p thread start 8 (by omega)
  rw [initRun]
  constructor
  · exact initial_events_eq p thread start hrow hcol hkey
  · rw [initFrame.2.2.2.1]
    simp only [afterKeyGuard,hkey,Bool.false_eq_true,reduceIte,afterKeyCompare,
      afterColGuard,hcol,afterColCompare,afterRowGuard,hrow,afterRowCompare,
      MachineState.write,MachineState.advance]
    rw [coordinates.2.2.2.1,parameterFrame.2.2.2]

#print axioms initial_trace

noncomputable def outerEvents (p : Params) (initial : InitialMemory)
    (q : Matrix p.m.toNat p.d.toNat) (k v : Matrix p.n.toNat p.d.toNat) (alpha : ℝ)
    (pre : Pre p initial q k v alpha) (thread : ThreadCoord (geometry p))
    (hr : row p thread<p.m.toNat) (hc : col p thread<p.d.toNat) : Nat → List (Event SymbolicByte)
  | 0=>[]
  | count+1=>
    if h : count<p.n.toNat then outerEvents p initial q k v alpha pre thread hr hc count++
      iterationEvents p initial q k v alpha pre thread hr hc ⟨count,h⟩ (loopTime p count+1)
    else outerEvents p initial q k v alpha pre thread hr hc count

theorem run_outer_trace (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (q : Matrix p.m.toNat p.d.toNat) (k v : Matrix p.n.toNat p.d.toNat) (alpha : ℝ)
    (pre : Pre p initial q k v alpha) (thread : ThreadCoord (geometry p))
    (hr : row p thread<p.m.toNat) (hc : col p thread<p.d.toNat) :
    ∀ count,count≤p.n.toNat →
      let next:=runState (initial:=initial) p profile thread (oracle p q k v alpha thread) (loopTime p count)
      next.events=(parameterPrefix p thread (parameterArguments p alpha) 8).events++
          outerEvents p initial q k v alpha pre thread hr hc count ∧
      next.instruction=loopTime p count+1 := by
  intro count bound
  dsimp only
  induction count with
  | zero=>simpa only [loopTime,outerEvents,List.append_nil] using initial_trace p profile initial q k v alpha pre thread hr hc
  | succ count ih=>
    have active : count<p.n.toNat:=by omega
    have previousTrace:=ih (by omega)
    obtain ⟨previous,runPrevious,previousPC,previousRunning,previousQuery,registers,invariant⟩:=
      run_outer_prefix p profile initial q k v alpha pre thread hr hc count (by omega)
    rw [runPrevious] at previousTrace
    obtain ⟨next,runNext,nextPC,nextRunning,nextQuery,nextEvents,nextClock,nextRegisters,nextInvariant⟩:=
      run_iteration_with_trace p profile initial q k v alpha pre thread hr hc ⟨count,active⟩
        (loopTime p count) previous runPrevious previousPC previousRunning previousQuery registers invariant
    change (runState (initial:=initial) p profile thread (oracle p q k v alpha thread)
      (loopTime p count+iterationSteps p count)).events=_ ∧
      (runState (initial:=initial) p profile thread (oracle p q k v alpha thread)
      (loopTime p count+iterationSteps p count)).instruction=_
    rw [runNext]
    constructor
    · rw [nextEvents,previousTrace.1,previousTrace.2]
      simp only [outerEvents,active,reduceDIte,List.append_assoc]
    · rw [nextClock,previousTrace.2]
      change loopTime p count+1+iterationSteps p count=loopTime p count+iterationSteps p count+1
      omega

#print axioms run_outer_trace


def exitEvent (p : Params) (thread : ThreadCoord (geometry p)) (instruction : Nat) : Event SymbolicByte :=
  ⟨.program ⟨(geometry p).threadId thread,instruction,0,0⟩,.threadExit⟩

noncomputable def activeEvents (p : Params) (initial : InitialMemory)
    (q : Matrix p.m.toNat p.d.toNat) (k v : Matrix p.n.toNat p.d.toNat) (alpha : ℝ)
    (pre : Pre p initial q k v alpha) (thread : ThreadCoord (geometry p))
    (hr : row p thread<p.m.toNat) (hc : col p thread<p.d.toNat) : List (Event SymbolicByte) :=
  (parameterPrefix p thread (parameterArguments p alpha) 8).events++
    outerEvents p initial q k v alpha pre thread hr hc p.n.toNat++
    [outputEvent p thread (loopTime p p.n.toNat+4)
      (bufferAccess p .o (outputCell p thread hr hc) (outputValue p q k v alpha thread hr hc) (pre.noWrap .o)),
      exitEvent p thread (loopTime p p.n.toNat+5)]

theorem active_trace (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (q : Matrix p.m.toNat p.d.toNat) (k v : Matrix p.n.toNat p.d.toNat) (alpha : ℝ)
    (pre : Pre p initial q k v alpha) (thread : ThreadCoord (geometry p))
    (hr : row p thread<p.m.toNat) (hc : col p thread<p.d.toNat) :
    (runState (initial:=initial) p profile thread (oracle p q k v alpha thread) (loopTime p p.n.toNat+5)).events=
      activeEvents p initial q k v alpha pre thread hr hc := by
  obtain ⟨division,divisionPC,divisionRunning,divisionRun,finalRun⟩:=
    run_active p profile initial q k v alpha pre thread hr hc
  obtain ⟨last,runLast,lastPC,lastRunning,lastQuery,registers,invariant⟩:=
    run_outer_prefix p profile initial q k v alpha pre thread hr hc p.n.toNat (by omega)
  have guardRun:=loop_guard_of_prefix (initial:=initial) p profile thread (oracle p q k v alpha thread) last p.n p.n.toNat
    (loopTime p p.n.toNat) lastPC lastRunning registers.counter registers.keys runLast
  have divisionEq : division=loopGuarded last p.n p.n.toNat:=divisionRun.symm.trans guardRun
  have trace:=run_outer_trace p profile initial q k v alpha pre thread hr hc p.n.toNat (by omega)
  dsimp only at trace
  rw [runLast] at trace
  have divisionEvents : division.events=(parameterPrefix p thread (parameterArguments p alpha) 8).events++
      outerEvents p initial q k v alpha pre thread hr hc p.n.toNat := by
    rw [divisionEq]
    simpa only [loopGuarded,Dot.loop_guard_at_limit,reduceIte,loopCompared,
      MachineState.advance,MachineState.write] using trace.1
  have divisionClock : division.instruction=loopTime p p.n.toNat+3 := by
    rw [divisionEq]
    simp only [loopGuarded,Dot.loop_guard_at_limit,reduceIte,loopCompared,
      MachineState.advance,MachineState.write]
    rw [trace.2]
  have storeClock : division.instruction+1=loopTime p p.n.toNat+4:=by omega
  rw [finalRun]
  simp only [activeEvents,exitResult,outputResult,MachineState.emitMemory,MachineState.advance,
    MachineState.write,divisionEvents,storeClock,outputEvent,exitEvent,outputValue,List.append_assoc]
  rfl

#print axioms active_trace

theorem row_out_trace (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (q : Matrix p.m.toNat p.d.toNat) (k v : Matrix p.n.toNat p.d.toNat) (alpha : ℝ)
    (pre : Pre p initial q k v alpha) (thread : ThreadCoord (geometry p)) (outside : rowInactive p thread p.m=true) :
    (runState (initial:=initial) p profile thread (oracle p q k v alpha thread) 19).events=
      (parameterPrefix p thread (parameterArguments p alpha) 8).events++[exitEvent p thread 19] := by
  let O:=oracle p q k v alpha thread
  let answers:=parameterArguments p alpha
  let start:=parameterPrefix p thread answers 8
  have runStart : runState (initial:=initial) p profile thread O 8=start:=witness_parameter_prefix p profile initial q k v alpha pre thread 8 (by omega)
  have parameterFrame:=parameter_prefix_frame p thread answers 8 (by omega)
  have hm : start.registers 1=some (.bits 32 p.m):=parameter_prefix_register p thread answers 4
  have coordinatesRun:=run_coordinates (initial:=initial) p profile thread O start runStart parameterFrame.1 parameterFrame.2.1 8 (by omega)
  have rowRun:=row_guard_of_coordinate_prefix (initial:=initial) p profile thread O start p.m parameterFrame.1 parameterFrame.2.1 hm coordinatesRun
  have coordinateFrame:=coordinate_prefix_frame p thread start 8 (by omega)
  have rowPC : (afterRowGuard p thread start p.m).pc=73 := by simp [afterRowGuard,outside]
  have rowRunning : (afterRowGuard p thread start p.m).status=.running := by
    simpa only [afterRowGuard,outside,reduceIte,afterRowCompare,MachineState.write,MachineState.advance] using
      coordinateFrame.2.1.trans parameterFrame.2.1
  have finished : runState (initial:=initial) p profile thread O 19=exitResult p thread (afterRowGuard p thread start p.m) :=
    MachineState.run_step_of_eval program (geometry p) thread profile (memory (initial:=initial) p) O 18
      _ _ (.scalar .exit) rowRun rowRunning (by rw [rowPC];rfl) rfl
  have events : (afterRowGuard p thread start p.m).events=start.events := by
    simpa only [afterRowGuard,outside,reduceIte,afterRowCompare,MachineState.write,MachineState.advance]
      using coordinateFrame.2.2.2.2
  have instruction : (afterRowGuard p thread start p.m).instruction=19 := by
    simp only [afterRowGuard,outside,reduceIte,afterRowCompare,MachineState.write,MachineState.advance]
    rw [coordinateFrame.2.2.2.1,parameterFrame.2.2.2]
  rw [finished]
  simp only [exitResult,events,instruction,exitEvent]
  rfl

theorem col_out_trace (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (q : Matrix p.m.toNat p.d.toNat) (k v : Matrix p.n.toNat p.d.toNat) (alpha : ℝ)
    (pre : Pre p initial q k v alpha) (thread : ThreadCoord (geometry p)) (rowActive : rowInactive p thread p.m=false)
    (outside : colInactive p thread p.d=true) :
    (runState (initial:=initial) p profile thread (oracle p q k v alpha thread) 21).events=
      (parameterPrefix p thread (parameterArguments p alpha) 8).events++[exitEvent p thread 21] := by
  let O:=oracle p q k v alpha thread
  let answers:=parameterArguments p alpha
  let start:=parameterPrefix p thread answers 8
  have runStart : runState (initial:=initial) p profile thread O 8=start:=witness_parameter_prefix p profile initial q k v alpha pre thread 8 (by omega)
  have parameterFrame:=parameter_prefix_frame p thread answers 8 (by omega)
  have hm : start.registers 1=some (.bits 32 p.m):=parameter_prefix_register p thread answers 4
  have hd : start.registers 3=some (.bits 32 p.d):=parameter_prefix_register p thread answers 6
  have coordinatesRun:=run_coordinates (initial:=initial) p profile thread O start runStart parameterFrame.1 parameterFrame.2.1 8 (by omega)
  have rowRun:=row_guard_of_coordinate_prefix (initial:=initial) p profile thread O start p.m parameterFrame.1 parameterFrame.2.1 hm coordinatesRun
  have colRun:=col_guard_of_row_prefix (initial:=initial) p profile thread O start p.m p.d parameterFrame.1 parameterFrame.2.1 hd rowActive rowRun
  have coordinateFrame:=coordinate_prefix_frame p thread start 8 (by omega)
  have colPC : (afterColGuard p thread start p.m p.d).pc=73 := by simp [afterColGuard,outside]
  have colRunning : (afterColGuard p thread start p.m p.d).status=.running := by
    simpa only [afterColGuard,outside,reduceIte,afterColCompare,afterRowGuard,rowActive,Bool.false_eq_true,
      afterRowCompare,MachineState.write,MachineState.advance] using coordinateFrame.2.1.trans parameterFrame.2.1
  have finished : runState (initial:=initial) p profile thread O 21=exitResult p thread (afterColGuard p thread start p.m p.d) :=
    MachineState.run_step_of_eval program (geometry p) thread profile (memory (initial:=initial) p) O 20
      _ _ (.scalar .exit) colRun colRunning (by rw [colPC];rfl) rfl
  have events : (afterColGuard p thread start p.m p.d).events=start.events := by
    simpa only [afterColGuard,outside,reduceIte,afterColCompare,afterRowGuard,rowActive,Bool.false_eq_true,
      afterRowCompare,MachineState.write,MachineState.advance] using coordinateFrame.2.2.2.2
  have instruction : (afterColGuard p thread start p.m p.d).instruction=21 := by
    simp only [afterColGuard,outside,reduceIte,afterColCompare,afterRowGuard,rowActive,Bool.false_eq_true,
      afterRowCompare,MachineState.write,MachineState.advance]
    rw [coordinateFrame.2.2.2.1,parameterFrame.2.2.2]
  rw [finished]
  simp only [exitResult,events,instruction,exitEvent]
  rfl

#print axioms row_out_trace
#print axioms col_out_trace
end FlashAttention.Witness
