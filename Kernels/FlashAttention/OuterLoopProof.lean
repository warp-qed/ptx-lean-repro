import Kernels.FlashAttention.DotLoopProof
namespace FlashAttention.Outer
open PTX.Model

def loopCompared (s : MachineState) (n : BitVec 32) (j : Nat) : MachineState :=
  s.advance.write 0 (.predicate (Dot.loopInactive n j))

def loopGuarded (s : MachineState) (n : BitVec 32) (j : Nat) : MachineState :=
  if Dot.loopInactive n j then {(loopCompared s n j).advance with pc:=71}
  else (loopCompared s n j).advance

theorem actual_loop_compare {initial : InitialMemory} (p : Params) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (s : MachineState) (n : BitVec 32) (j : Nat)
    (hj : s.registers 9=some (.bits 32 (BitVec.ofNat 32 j)))
    (hn : s.registers 2=some (.bits 32 n)) :
    s.evalOpcode (geometry p) thread profile (memory (initial:=initial) p) O
      (.scalar (.compare .ge (.unsigned .w32) 0 none (.register 9) (.register 2) none))=
      .ok (loopCompared s n j) := by
  simp [loopCompared,Dot.loopInactive,MachineState.evalOpcode,MachineState.evalScalar,
    MachineState.operand,MachineState.bits,hj,hn,IntegerWidth.bits,combinePredicates,
    pure,Except.pure,bind,Except.bind]
  rfl

theorem actual_loop_branch {initial : InitialMemory} (p : Params) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (s : MachineState) (n : BitVec 32) (j : Nat)
    (hs : s.status=.running) :
    (loopCompared s n j).step (geometry p) thread profile (memory (initial:=initial) p) O
      ⟨some ⟨0,false⟩,.scalar (.branch 71)⟩=loopGuarded s n j := by
  cases h : Dot.loopInactive n j <;>
    simp [loopCompared,loopGuarded,h,MachineState.step,MachineState.predicate,
      MachineState.evalOpcode,MachineState.evalScalar,MachineState.write,MachineState.advance,
      PTX.put,hs,pure,Except.pure]

theorem loop_guard_of_prefix {initial : InitialMemory} (p : Params) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (s : MachineState) (n : BitVec 32) (j current : Nat)
    (hpc : s.pc=35) (hs : s.status=.running)
    (hj : s.registers 9=some (.bits 32 (BitVec.ofNat 32 j)))
    (hn : s.registers 2=some (.bits 32 n))
    (hcurrent : runState (initial:=initial) p profile thread O current=s) :
    runState (initial:=initial) p profile thread O (current+2)=loopGuarded s n j := by
  have hnext:=MachineState.run_step_of_eval program (geometry p) thread profile (memory (initial:=initial) p) O current
    s (loopCompared s n j)
    (.scalar (.compare .ge (.unsigned .w32) 0 none (.register 9) (.register 2) none))
    hcurrent hs (by rw [hpc];rfl) (actual_loop_compare (initial:=initial) p profile thread O s n j hj hn)
  change runState (initial:=initial) p profile thread O (current+1)=loopCompared s n j at hnext
  change MachineState.tick program (geometry p) thread profile (memory (initial:=initial) p) O
    (runState (initial:=initial) p profile thread O (current+1))=_
  rw [hnext]
  have hstatus : (loopCompared s n j).status=.running := by
    simpa only [loopCompared,MachineState.write,MachineState.advance] using hs
  have hcpc : (loopCompared s n j).pc=36 := by change s.pc+1=36;rw [hpc]
  simp only [MachineState.tick,hstatus,hcpc]
  change (loopCompared s n j).step (geometry p) thread profile (memory (initial:=initial) p) O
    ⟨some ⟨0,false⟩,.scalar (.branch 71)⟩=_
  exact actual_loop_branch (initial:=initial) p profile thread O s n j hs

def resetDst (i : Fin 4) : Register :=
  match i.val with | 0=>27 | 1=>10 | 2=>19 | _=>20

def resetValue (qptr kptr : BitVec 64) (i : Fin 4) : Scalar :=
  match i.val with | 0=>.real .f32 0 | 1=>.bits 32 0 | 2=>.bits 64 qptr | _=>.bits 64 kptr

def resetOpcode (i : Fin 4) : ScalarOpcode :=
  match i.val with
  | 0=>.move (.float .f32) 27 (.immediate (.real .f32 0))
  | 1=>.move (.unsigned .w32) 10 (.immediate (.bits 32 0))
  | 2=>.move (.unsigned .w64) 19 (.register 15)
  | _=>.move (.unsigned .w64) 20 (.register 16)

def resetPrefix (s : MachineState) (qptr kptr : BitVec 64) : Nat → MachineState
  | 0=>s
  | count+1=>
    let previous:=resetPrefix s qptr kptr count
    if h : count<4 then previous.advance.write (resetDst ⟨count,h⟩) (resetValue qptr kptr ⟨count,h⟩)
    else previous

theorem reset_source_fetch (i : Fin 4) :
    program[37+i.val]?=some ⟨none,.scalar (resetOpcode i)⟩ := by
  fin_cases i <;> rfl

theorem actual_reset_step {initial : InitialMemory} (p : Params) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (s : MachineState) (qptr kptr : BitVec 64)
    (hq : s.registers 15=some (.bits 64 qptr)) (hk : s.registers 16=some (.bits 64 kptr)) (i : Fin 4) :
    (resetPrefix s qptr kptr i.val).evalOpcode (geometry p) thread profile (memory (initial:=initial) p) O
      (.scalar (resetOpcode i))=.ok (resetPrefix s qptr kptr (i.val+1)) := by
  fin_cases i <;>
    simp [resetPrefix,resetDst,resetValue,resetOpcode,
      MachineState.evalOpcode,MachineState.evalScalar,MachineState.readMoveOperand,
      MachineState.requireType,ScalarType.accepts,MachineState.operand,
      MachineState.write,MachineState.advance,PTX.put,hq,hk,IntegerWidth.bits,pure,Except.pure,bind,Except.bind]
  all_goals exact MachineState.writeInputValue_of_noninteger16 _ _ _ _ _ _ rfl

theorem reset_prefix_frame (s : MachineState) (qptr kptr : BitVec 64) (count : Nat) (hc : count≤4) :
    (resetPrefix s qptr kptr count).pc=s.pc+count ∧
    (resetPrefix s qptr kptr count).status=s.status ∧
    (resetPrefix s qptr kptr count).query=s.query ∧
    (resetPrefix s qptr kptr count).instruction=s.instruction+count ∧
    (resetPrefix s qptr kptr count).events=s.events := by
  induction count with
  | zero=>simp [resetPrefix]
  | succ count ih=>
    obtain ⟨hp,hs,hq,hi,he⟩:=ih (by omega)
    have hlt : count<4:=by omega
    simp only [resetPrefix,hlt,reduceDIte,MachineState.write,MachineState.advance]
    exact ⟨by omega,hs,hq,by omega,he⟩

theorem reset_run_of_guard {initial : InitialMemory} (p : Params) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (s : MachineState) (qptr kptr : BitVec 64)
    (current : Nat) (hpc : s.pc=37) (hs : s.status=.running)
    (hq : s.registers 15=some (.bits 64 qptr)) (hk : s.registers 16=some (.bits 64 kptr))
    (hcurrent : runState (initial:=initial) p profile thread O current=s) :
    ∀ count,count≤4 → runState (initial:=initial) p profile thread O (current+count)=resetPrefix s qptr kptr count := by
  intro count hc
  induction count with
  | zero=>exact hcurrent
  | succ count ih=>
    let i : Fin 4:=⟨count,by omega⟩
    have frame:=reset_prefix_frame s qptr kptr count (by omega)
    exact MachineState.run_step_of_eval program (geometry p) thread profile (memory (initial:=initial) p) O (current+count)
      (resetPrefix s qptr kptr count) (resetPrefix s qptr kptr (count+1))
      (.scalar (resetOpcode i)) (ih (by omega)) (frame.2.1.trans hs)
      (by rw [frame.1,hpc];exact reset_source_fetch i)
      (actual_reset_step (initial:=initial) p profile thread O s qptr kptr hq hk i)

theorem reset_dot_invariant (s : MachineState) (dimension : BitVec 32) (qptr kptr : BitVec 64)
    (hpc : s.pc=37) (hs : s.status=.running)
    (hd : s.registers 3=some (.bits 32 dimension)) :
    Dot.LoopInvariant (resetPrefix s qptr kptr 4) dimension 0 0 qptr kptr := by
  constructor
  · rw [(reset_prefix_frame s qptr kptr 4 (by omega)).1,hpc]
  · exact (reset_prefix_frame s qptr kptr 4 (by omega)).2.1.trans hs
  all_goals simp [resetPrefix,resetDst,resetValue,MachineState.write,MachineState.advance,PTX.put,hd]
#print axioms actual_loop_compare
#print axioms actual_loop_branch
#print axioms loop_guard_of_prefix
#print axioms reset_source_fetch
#print axioms actual_reset_step
#print axioms reset_prefix_frame
#print axioms reset_run_of_guard
#print axioms reset_dot_invariant

theorem complete_key_dot {initial : InitialMemory} (p : Params) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (steps current : Nat)
    (s : MachineState) (n dimension : BitVec 32) (j : Nat) (qptr kptr : BitVec 64)
    (hexit : (runState (initial:=initial) p profile thread O steps).status=.exited)
    (hcurrent : runState (initial:=initial) p profile thread O current=s)
    (hpc : s.pc=35) (hs : s.status=.running) (active : j<n.toNat)
    (hj : s.registers 9=some (.bits 32 (BitVec.ofNat 32 j)))
    (hn : s.registers 2=some (.bits 32 n))
    (hd : s.registers 3=some (.bits 32 dimension))
    (hq : s.registers 15=some (.bits 64 qptr)) (hk : s.registers 16=some (.bits 64 kptr)) :
    let entry:=resetPrefix (loopGuarded s n j) qptr kptr 4
    ∃ history : List Dot.IterationData,
      history.length=dimension.toNat ∧ Dot.HistoryValid (initial:=initial) p thread O entry dimension qptr kptr history ∧
      runState (initial:=initial) p profile thread O (current+6+9*dimension.toNat+2)=
        Dot.loopGuarded (Dot.historyState p thread entry dimension qptr kptr history) dimension dimension.toNat ∧
      (Dot.loopGuarded (Dot.historyState p thread entry dimension qptr kptr history) dimension dimension.toNat).pc=50 ∧
      (Dot.loopGuarded (Dot.historyState p thread entry dimension qptr kptr history) dimension dimension.toNat).registers 27=
        some (.real .f32 (Dot.historyAccumulator history)) := by
  dsimp only
  have hactive:=Dot.loop_guard_active n j active
  have hguard:=loop_guard_of_prefix (initial:=initial) p profile thread O s n j current hpc hs hj hn hcurrent
  have hgp : (loopGuarded s n j).pc=37 := by
    simp [loopGuarded,hactive,loopCompared,MachineState.write,MachineState.advance,hpc]
  have hgs : (loopGuarded s n j).status=.running := by
    simp [loopGuarded,hactive,loopCompared,MachineState.write,MachineState.advance,hs]
  have hgd : (loopGuarded s n j).registers 3=some (.bits 32 dimension) := by
    simp [loopGuarded,hactive,loopCompared,MachineState.write,MachineState.advance,PTX.put,hd]
  have hgq : (loopGuarded s n j).registers 15=some (.bits 64 qptr) := by
    simp [loopGuarded,hactive,loopCompared,MachineState.write,MachineState.advance,PTX.put,hq]
  have hgk : (loopGuarded s n j).registers 16=some (.bits 64 kptr) := by
    simp [loopGuarded,hactive,loopCompared,MachineState.write,MachineState.advance,PTX.put,hk]
  have hreset:=reset_run_of_guard (initial:=initial) p profile thread O _ qptr kptr (current+2)
    hgp hgs hgq hgk hguard 4 (by omega)
  have hentry : runState (initial:=initial) p profile thread O (current+6)=resetPrefix (loopGuarded s n j) qptr kptr 4 := by
    simpa only [Nat.add_assoc] using hreset
  exact Dot.complete_dot_to_score (initial:=initial) p profile thread O steps (current+6) _ dimension qptr kptr
    hexit hentry (reset_dot_invariant _ dimension qptr kptr hgp hgs hgd)
#print axioms complete_key_dot

theorem consistent_first_key_dot (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (q : Matrix p.m.toNat p.d.toNat) (k v : Matrix p.n.toNat p.d.toNat) (alpha : ℝ)
    (pre : Pre p initial q k v alpha)
    (e : ObservedExecution (kernel p profile initial)) (consistent : Consistent e)
    (complete : e.execution.Complete) (thread : ThreadCoord (geometry p))
    (hrow : rowInactive p thread p.m=false) (hcol : colInactive p thread p.d=false) :
    let s:=runState (initial:=initial) p profile thread (e.execution.oracle thread) 35
    let qptr:=p.q+rowElements p thread*4
    let entry:=resetPrefix (loopGuarded s p.n 0) qptr p.k 4
    ∃ history : List Dot.IterationData,
      history.length=p.d.toNat ∧ Dot.HistoryValid (initial:=initial) p thread (e.execution.oracle thread) entry p.d qptr p.k history ∧
      runState (initial:=initial) p profile thread (e.execution.oracle thread) (35+6+9*p.d.toNat+2)=
        Dot.loopGuarded (Dot.historyState p thread entry p.d qptr p.k history) p.d p.d.toNat ∧
      (Dot.loopGuarded (Dot.historyState p thread entry p.d qptr p.k history) p.d p.d.toNat).pc=50 ∧
      (Dot.loopGuarded (Dot.historyState p thread entry p.d qptr p.k history) p.d p.d.toNat).registers 27=
        some (.real .f32 (Dot.historyAccumulator history)) := by
  dsimp only
  let start:=runState (initial:=initial) p profile thread (e.execution.oracle thread) 8
  have hkey:=active_keys_nonzero p initial q k v alpha pre thread hrow hcol
  have hne : p.n≠0:=by simpa [keyZero,integerCompare] using hkey
  have hnpositive : 0<p.n.toNat := by
    by_contra hn
    have hz : p.n=0 := by apply BitVec.eq_of_toNat_eq;change p.n.toNat=0;omega
    exact hne hz
  obtain ⟨hp,hs,_⟩:=complete_parameter_prefix (initial:=initial) p profile thread (e.execution.oracle thread)
    (e.execution.steps thread) (complete thread) 8 (by omega)
  have hstate:=consistent_initial_prefix p profile initial q k v alpha pre e consistent complete thread hrow hcol 13 (by omega)
  change runState (initial:=initial) p profile thread (e.execution.oracle thread) 35=initialPrefix p thread start 13 at hstate
  have initFrame:=initial_prefix_frame p thread start 13 (by omega)
  have coordinates:=coordinate_prefix_frame p thread start 8 (by omega)
  have initPC : (initialPrefix p thread start 13).pc=35 := by
    rw [initFrame.1]
    simp only [afterKeyGuard,hkey,Bool.false_eq_true,reduceIte,afterKeyCompare,
      afterColGuard,hcol,afterColCompare,afterRowGuard,hrow,afterRowCompare,
      MachineState.write,MachineState.advance]
    rw [coordinates.1,hp]
  have initStatus : (initialPrefix p thread start 13).status=.running := by
    rw [initFrame.2.1]
    simpa only [afterKeyGuard,hkey,Bool.false_eq_true,reduceIte,afterKeyCompare,
      afterColGuard,hcol,afterColCompare,afterRowGuard,hrow,afterRowCompare,
      MachineState.write,MachineState.advance] using coordinates.2.1.trans hs
  have indices:=initial_loop_registers p thread start hrow hcol hkey
  have nreg : (initialPrefix p thread start 13).registers 2=some (.bits 32 p.n) :=
    (initial_keeps_parameter_registers p thread start 5 hrow hcol hkey).trans
      (consistent_parameter_registers p profile initial q k v alpha pre e consistent complete thread 5)
  have dreg : (initialPrefix p thread start 13).registers 3=some (.bits 32 p.d) :=
    (initial_keeps_parameter_registers p thread start 6 hrow hcol hkey).trans
      (consistent_parameter_registers p profile initial q k v alpha pre e consistent complete thread 6)
  apply complete_key_dot (initial:=initial) p profile thread (e.execution.oracle thread) (e.execution.steps thread) 35
    _ p.n p.d 0 (p.q+rowElements p thread*4) p.k (complete thread) rfl
  · rw [hstate];exact initPC
  · rw [hstate];exact initStatus
  · exact hnpositive
  · rw [hstate];exact indices.1
  · rw [hstate];exact nreg
  · rw [hstate];exact dreg
  · rw [hstate];exact indices.2.1
  · rw [hstate];exact indices.2.2.1
#print axioms consistent_first_key_dot
end FlashAttention.Outer
