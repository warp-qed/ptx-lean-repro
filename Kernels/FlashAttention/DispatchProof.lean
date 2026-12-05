import Kernels.FlashAttention.CoordinateProof
namespace FlashAttention
open PTX.Model

def rowInactive (p : Params) (thread : ThreadCoord (geometry p)) (m : BitVec 32) : Bool :=
  integerCompare .ge false (rowWord p thread) m

def afterRowCompare (p : Params) (thread : ThreadCoord (geometry p)) (s : MachineState)
    (m : BitVec 32) : MachineState :=
  (coordinatePrefix p thread s 8).advance.write 0 (.predicate (rowInactive p thread m))

def afterRowGuard (p : Params) (thread : ThreadCoord (geometry p)) (s : MachineState)
    (m : BitVec 32) : MachineState :=
  if rowInactive p thread m then {(afterRowCompare p thread s m).advance with pc:=73}
  else (afterRowCompare p thread s m).advance

def exitResult (p : Params) (thread : ThreadCoord (geometry p)) (s : MachineState) : MachineState :=
  {s.advance with
    status:=.exited
    events:=s.events++[⟨.program ⟨(geometry p).threadId thread,s.instruction,0,0⟩,.threadExit⟩]}

def colInactive (p : Params) (thread : ThreadCoord (geometry p)) (n : BitVec 32) : Bool :=
  integerCompare .ge false (colWord p thread) n

def afterColCompare (p : Params) (thread : ThreadCoord (geometry p)) (s : MachineState)
    (m n : BitVec 32) : MachineState :=
  (afterRowGuard p thread s m).advance.write 0 (.predicate (colInactive p thread n))

def afterColGuard (p : Params) (thread : ThreadCoord (geometry p)) (s : MachineState)
    (m n : BitVec 32) : MachineState :=
  if colInactive p thread n then {(afterColCompare p thread s m n).advance with pc:=73}
  else (afterColCompare p thread s m n).advance

theorem actual_row_compare {initial : InitialMemory} (p : Params) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (s : MachineState) (m : BitVec 32)
    (hm : s.registers 1=some (.bits 32 m)) :
    (coordinatePrefix p thread s 8).evalOpcode (geometry p) thread profile (memory (initial:=initial) p) O
      (.scalar (.compare .ge (.unsigned .w32) 0 none (.register 8) (.register 1) none)) =
      .ok (afterRowCompare p thread s m) := by
  have hr := (coordinates_actual_indices p thread s).2
  have hm' : (coordinatePrefix p thread s 8).registers 1=some (.bits 32 m) :=
    (coordinates_keep_parameter_registers p thread s 4).trans hm
  simp [afterRowCompare,rowInactive,MachineState.evalOpcode,MachineState.evalScalar,
    MachineState.operand,MachineState.bits,hr,hm',IntegerWidth.bits,
    combinePredicates,pure,Except.pure,bind,Except.bind]
  rfl

theorem actual_row_branch {initial : InitialMemory} (p : Params) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (s : MachineState) (m : BitVec 32)
    (hs : s.status=.running) :
    (afterRowCompare p thread s m).step (geometry p) thread profile (memory (initial:=initial) p) O
      ⟨some ⟨0,false⟩,.scalar (.branch 73)⟩ = afterRowGuard p thread s m := by
  have hstatus := (coordinate_prefix_frame p thread s 8 (by decide)).2.1.trans hs
  cases h : rowInactive p thread m <;>
    simp [afterRowCompare,afterRowGuard,h,MachineState.step,MachineState.predicate,
      MachineState.evalOpcode,MachineState.evalScalar,MachineState.write,MachineState.advance,
      PTX.put,hstatus,pure,Except.pure]

theorem row_guard_of_coordinate_prefix {initial : InitialMemory} (p : Params) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (s : MachineState) (m : BitVec 32)
    (hpc : s.pc=8) (hs : s.status=.running) (hrm : s.registers 1=some (.bits 32 m))
    (h14 : runState (initial:=initial) p profile thread O 16=coordinatePrefix p thread s 8) :
    runState (initial:=initial) p profile thread O 18=afterRowGuard p thread s m := by
  have frame := coordinate_prefix_frame p thread s 8 (by decide)
  have h15 := MachineState.run_step_of_eval program (geometry p) thread profile (memory (initial:=initial) p) O 16
    (coordinatePrefix p thread s 8)
    (afterRowCompare p thread s m)
    (.scalar (.compare .ge (.unsigned .w32) 0 none (.register 8) (.register 1) none))
    h14 (frame.2.1.trans hs)
    (by rw [frame.1,hpc];rfl)
    (actual_row_compare (initial:=initial) p profile thread O _ m hrm)
  change runState (initial:=initial) p profile thread O 17=_ at h15
  change MachineState.tick program (geometry p) thread profile (memory (initial:=initial) p) O
    (runState (initial:=initial) p profile thread O 17)=_
  rw [h15]
  have hstatus : (afterRowCompare p thread s m).status=.running := by
    simpa only [afterRowCompare,MachineState.write,MachineState.advance] using
      frame.2.1.trans hs
  have hcpc : (afterRowCompare p thread s m).pc=17 := by
    change (coordinatePrefix p thread s 8).pc+1=17
    rw [frame.1,hpc]
  simp only [MachineState.tick,hstatus,hcpc]
  change (afterRowCompare p thread s m).step
    (geometry p) thread profile (memory (initial:=initial) p) O ⟨some ⟨0,false⟩,.scalar (.branch 73)⟩=_
  exact actual_row_branch (initial:=initial) p profile thread O _ m hs

theorem actual_col_compare {initial : InitialMemory} (p : Params) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (s : MachineState) (m n : BitVec 32)
    (hn : s.registers 3=some (.bits 32 n)) (hrow : rowInactive p thread m=false) :
    (afterRowGuard p thread s m).evalOpcode (geometry p) thread profile (memory (initial:=initial) p) O
      (.scalar (.compare .ge (.unsigned .w32) 0 none (.register 7) (.register 3) none)) =
      .ok (afterColCompare p thread s m n) := by
  have hc := (coordinates_actual_indices p thread s).1
  have hn' : (coordinatePrefix p thread s 8).registers 3=some (.bits 32 n) :=
    (coordinates_keep_parameter_registers p thread s 6).trans hn
  simp [afterColCompare,afterRowGuard,afterRowCompare,hrow,colInactive,
    MachineState.evalOpcode,MachineState.evalScalar,MachineState.operand,MachineState.bits,
    MachineState.write,MachineState.advance,PTX.put,hc,hn',IntegerWidth.bits,
    combinePredicates,pure,Except.pure,bind,Except.bind]
  rfl

theorem actual_col_branch {initial : InitialMemory} (p : Params) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (s : MachineState) (m n : BitVec 32)
    (hs : s.status=.running) (hrow : rowInactive p thread m=false) :
    (afterColCompare p thread s m n).step (geometry p) thread profile (memory (initial:=initial) p) O
      ⟨some ⟨0,false⟩,.scalar (.branch 73)⟩ = afterColGuard p thread s m n := by
  have hstatus := (coordinate_prefix_frame p thread s 8 (by decide)).2.1.trans hs
  cases h : colInactive p thread n <;>
    simp [afterColGuard,afterColCompare,afterRowGuard,afterRowCompare,hrow,h,
      MachineState.step,MachineState.predicate,MachineState.evalOpcode,MachineState.evalScalar,
      MachineState.write,MachineState.advance,PTX.put,hstatus,pure,Except.pure]

theorem col_guard_of_row_prefix {initial : InitialMemory} (p : Params) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (s : MachineState) (m n : BitVec 32)
    (hpc : s.pc=8) (hs : s.status=.running) (hrn : s.registers 3=some (.bits 32 n))
    (hrow : rowInactive p thread m=false)
    (h16 : runState (initial:=initial) p profile thread O 18=afterRowGuard p thread s m) :
    runState (initial:=initial) p profile thread O 20=afterColGuard p thread s m n := by
  have frame := coordinate_prefix_frame p thread s 8 (by decide)
  have hstatus : (afterRowGuard p thread s m).status=.running := by
    simp only [afterRowGuard,hrow,Bool.false_eq_true,reduceIte,afterRowCompare,
      MachineState.advance,MachineState.write]
    exact frame.2.1.trans hs
  have hcpc : (afterRowGuard p thread s m).pc=18 := by
    simp only [afterRowGuard,hrow,Bool.false_eq_true,reduceIte,afterRowCompare,
      MachineState.advance,MachineState.write]
    rw [frame.1,hpc]
  have h17 := MachineState.run_step_of_eval program (geometry p) thread profile (memory (initial:=initial) p) O 18
    (afterRowGuard p thread s m)
    (afterColCompare p thread s m n)
    (.scalar (.compare .ge (.unsigned .w32) 0 none (.register 7) (.register 3) none))
    h16 hstatus (by rw [hcpc];rfl)
    (actual_col_compare (initial:=initial) p profile thread O _ m n hrn hrow)
  change runState (initial:=initial) p profile thread O 19=_ at h17
  change MachineState.tick program (geometry p) thread profile (memory (initial:=initial) p) O
    (runState (initial:=initial) p profile thread O 19)=_
  rw [h17]
  have hcs : (afterColCompare p thread s m n).status=.running := by
    simpa only [afterColCompare,MachineState.write,MachineState.advance] using hstatus
  have hcp : (afterColCompare p thread s m n).pc=19 := by
    change (afterRowGuard p thread s m).pc+1=19
    rw [hcpc]
  simp only [MachineState.tick,hcs,hcp]
  change (afterColCompare p thread s m n).step
    (geometry p) thread profile (memory (initial:=initial) p) O ⟨some ⟨0,false⟩,.scalar (.branch 73)⟩=_
  exact actual_col_branch (initial:=initial) p profile thread O _ m n hs hrow

#print axioms actual_row_compare
#print axioms actual_row_branch
#print axioms row_guard_of_coordinate_prefix
#print axioms actual_col_compare
#print axioms actual_col_branch
#print axioms col_guard_of_row_prefix

def keyZero (n : BitVec 32) : Bool := integerCompare .eq false n 0

def afterKeyCompare (p : Params) (thread : ThreadCoord (geometry p)) (s : MachineState)
    (m d n : BitVec 32) : MachineState :=
  (afterColGuard p thread s m d).advance.write 0 (.predicate (keyZero n))

def afterKeyGuard (p : Params) (thread : ThreadCoord (geometry p)) (s : MachineState)
    (m d n : BitVec 32) : MachineState :=
  if keyZero n then {(afterKeyCompare p thread s m d n).advance with pc:=73}
  else (afterKeyCompare p thread s m d n).advance

theorem actual_key_compare {initial : InitialMemory} (p : Params) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (s : MachineState) (m d n : BitVec 32)
    (hn : s.registers 2=some (.bits 32 n)) (hrow : rowInactive p thread m=false)
    (hcol : colInactive p thread d=false) :
    (afterColGuard p thread s m d).evalOpcode (geometry p) thread profile (memory (initial:=initial) p) O
      (.scalar (.compare .eq (.unsigned .w32) 0 none (.register 2) (.immediate (.bits 32 0)) none)) =
      .ok (afterKeyCompare p thread s m d n) := by
  have hn' : (coordinatePrefix p thread s 8).registers 2=some (.bits 32 n) :=
    (coordinates_keep_parameter_registers p thread s 5).trans hn
  simp [afterKeyCompare,afterColGuard,afterColCompare,afterRowGuard,afterRowCompare,hrow,hcol,keyZero,
    MachineState.evalOpcode,MachineState.evalScalar,MachineState.operand,MachineState.bits,
    MachineState.write,MachineState.advance,PTX.put,hn',IntegerWidth.bits,
    combinePredicates,pure,Except.pure,bind,Except.bind]
  rfl

theorem actual_key_branch {initial : InitialMemory} (p : Params) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (s : MachineState) (m d n : BitVec 32)
    (hs : s.status=.running) (hrow : rowInactive p thread m=false)
    (hcol : colInactive p thread d=false) :
    (afterKeyCompare p thread s m d n).step (geometry p) thread profile (memory (initial:=initial) p) O
      ⟨some ⟨0,false⟩,.scalar (.branch 73)⟩ = afterKeyGuard p thread s m d n := by
  have hstatus := (coordinate_prefix_frame p thread s 8 (by decide)).2.1.trans hs
  cases h : keyZero n <;>
    simp [afterKeyGuard,afterKeyCompare,afterColGuard,afterColCompare,afterRowGuard,afterRowCompare,hrow,hcol,h,
      MachineState.step,MachineState.predicate,MachineState.evalOpcode,MachineState.evalScalar,
      MachineState.write,MachineState.advance,PTX.put,hstatus,pure,Except.pure]

theorem key_guard_of_col_prefix {initial : InitialMemory} (p : Params) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (s : MachineState) (m d n : BitVec 32)
    (hpc : s.pc=8) (hs : s.status=.running) (hrn : s.registers 2=some (.bits 32 n))
    (hrow : rowInactive p thread m=false) (hcol : colInactive p thread d=false)
    (h20 : runState (initial:=initial) p profile thread O 20=afterColGuard p thread s m d) :
    runState (initial:=initial) p profile thread O 22=afterKeyGuard p thread s m d n := by
  have frame := coordinate_prefix_frame p thread s 8 (by decide)
  have hstatus : (afterColGuard p thread s m d).status=.running := by
    simp only [afterColGuard,hcol,Bool.false_eq_true,reduceIte,afterColCompare,
      afterRowGuard,hrow,afterRowCompare,MachineState.advance,MachineState.write]
    exact frame.2.1.trans hs
  have hcpc : (afterColGuard p thread s m d).pc=20 := by
    simp only [afterColGuard,hcol,Bool.false_eq_true,reduceIte,afterColCompare,
      afterRowGuard,hrow,afterRowCompare,MachineState.advance,MachineState.write]
    rw [frame.1,hpc]
  have h21 := MachineState.run_step_of_eval program (geometry p) thread profile (memory (initial:=initial) p) O 20
    (afterColGuard p thread s m d) (afterKeyCompare p thread s m d n)
    (.scalar (.compare .eq (.unsigned .w32) 0 none (.register 2) (.immediate (.bits 32 0)) none))
    h20 hstatus (by rw [hcpc];rfl)
    (actual_key_compare (initial:=initial) p profile thread O _ m d n hrn hrow hcol)
  change runState (initial:=initial) p profile thread O 21=_ at h21
  change MachineState.tick program (geometry p) thread profile (memory (initial:=initial) p) O
    (runState (initial:=initial) p profile thread O 21)=_
  rw [h21]
  have hcs : (afterKeyCompare p thread s m d n).status=.running := by
    simpa only [afterKeyCompare,MachineState.write,MachineState.advance] using hstatus
  have hcp : (afterKeyCompare p thread s m d n).pc=21 := by
    change (afterColGuard p thread s m d).pc+1=21
    rw [hcpc]
  simp only [MachineState.tick,hcs,hcp]
  change (afterKeyCompare p thread s m d n).step
    (geometry p) thread profile (memory (initial:=initial) p) O ⟨some ⟨0,false⟩,.scalar (.branch 73)⟩=_
  exact actual_key_branch (initial:=initial) p profile thread O _ m d n hs hrow hcol
#print axioms actual_key_compare
#print axioms actual_key_branch
#print axioms key_guard_of_col_prefix

theorem consistent_row_guard (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (q : Matrix p.m.toNat p.d.toNat) (k v : Matrix p.n.toNat p.d.toNat) (alpha : ℝ)
    (pre : Pre p initial q k v alpha)
    (e : ObservedExecution (kernel p profile initial)) (consistent : Consistent e)
    (complete : e.execution.Complete) (thread : ThreadCoord (geometry p)) :
    runState (initial:=initial) p profile thread (e.execution.oracle thread) 18=
      afterRowGuard p thread (runState (initial:=initial) p profile thread (e.execution.oracle thread) 8) p.m := by
  obtain ⟨hpc,hs,_⟩:=complete_parameter_prefix (initial:=initial) p profile thread (e.execution.oracle thread)
    (e.execution.steps thread) (complete thread) 8 (by omega)
  have hrm:=consistent_parameter_registers p profile initial q k v alpha pre e consistent complete thread 4
  have h16:=complete_coordinates (initial:=initial) p profile thread (e.execution.oracle thread)
    (e.execution.steps thread) (complete thread) 8 (by omega)
  exact row_guard_of_coordinate_prefix (initial:=initial) p profile thread (e.execution.oracle thread) _ p.m hpc hs hrm h16

theorem consistent_col_guard (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (q : Matrix p.m.toNat p.d.toNat) (k v : Matrix p.n.toNat p.d.toNat) (alpha : ℝ)
    (pre : Pre p initial q k v alpha)
    (e : ObservedExecution (kernel p profile initial)) (consistent : Consistent e)
    (complete : e.execution.Complete) (thread : ThreadCoord (geometry p))
    (hrow : rowInactive p thread p.m=false) :
    runState (initial:=initial) p profile thread (e.execution.oracle thread) 20=
      afterColGuard p thread (runState (initial:=initial) p profile thread (e.execution.oracle thread) 8) p.m p.d := by
  obtain ⟨hpc,hs,_⟩:=complete_parameter_prefix (initial:=initial) p profile thread (e.execution.oracle thread)
    (e.execution.steps thread) (complete thread) 8 (by omega)
  have hrd:=consistent_parameter_registers p profile initial q k v alpha pre e consistent complete thread 6
  have h18:=consistent_row_guard p profile initial q k v alpha pre e consistent complete thread
  exact col_guard_of_row_prefix (initial:=initial) p profile thread (e.execution.oracle thread) _ p.m p.d hpc hs hrd hrow h18

theorem consistent_key_guard (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (q : Matrix p.m.toNat p.d.toNat) (k v : Matrix p.n.toNat p.d.toNat) (alpha : ℝ)
    (pre : Pre p initial q k v alpha)
    (e : ObservedExecution (kernel p profile initial)) (consistent : Consistent e)
    (complete : e.execution.Complete) (thread : ThreadCoord (geometry p))
    (hrow : rowInactive p thread p.m=false) (hcol : colInactive p thread p.d=false) :
    runState (initial:=initial) p profile thread (e.execution.oracle thread) 22=
      afterKeyGuard p thread (runState (initial:=initial) p profile thread (e.execution.oracle thread) 8) p.m p.d p.n := by
  obtain ⟨hpc,hs,_⟩:=complete_parameter_prefix (initial:=initial) p profile thread (e.execution.oracle thread)
    (e.execution.steps thread) (complete thread) 8 (by omega)
  have hrn:=consistent_parameter_registers p profile initial q k v alpha pre e consistent complete thread 5
  have h20:=consistent_col_guard p profile initial q k v alpha pre e consistent complete thread hrow
  exact key_guard_of_col_prefix (initial:=initial) p profile thread (e.execution.oracle thread) _ p.m p.d p.n hpc hs hrn hrow hcol h20
#print axioms consistent_row_guard
#print axioms consistent_col_guard
#print axioms consistent_key_guard

theorem active_keys_nonzero (p : Params) (initial : InitialMemory)
    (q : Matrix p.m.toNat p.d.toNat) (k v : Matrix p.n.toNat p.d.toNat) (alpha : ℝ)
    (pre : Pre p initial q k v alpha) (thread : ThreadCoord (geometry p))
    (hrow : rowInactive p thread p.m=false) (hcol : colInactive p thread p.d=false) :
    keyZero p.n=false := by
  have hm : 0<p.m.toNat := by
    by_contra hn
    have hz : p.m=0 := by
      apply BitVec.eq_of_toNat_eq
      change p.m.toNat=0
      omega
    simp [rowInactive,integerCompare,hz,BitVec.ule] at hrow
  have hd : 0<p.d.toNat := by
    by_contra hn
    have hz : p.d=0 := by
      apply BitVec.eq_of_toNat_eq
      change p.d.toNat=0
      omega
    simp [colInactive,integerCompare,hz,BitVec.ule] at hcol
  have hn:=pre.nonemptyKeys (Nat.mul_pos hm hd)
  have hne : p.n≠0:=by intro hz;simp [hz] at hn
  simpa [keyZero,integerCompare] using hne
#print axioms active_keys_nonzero
end FlashAttention
