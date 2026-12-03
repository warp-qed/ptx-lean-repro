import Kernels.MoECombine.CoordinateRunRules
namespace MoECombine
open PTX.Model
set_option maxHeartbeats 3000000
set_option maxRecDepth 32768
def rowInactive (p : Params) (thread : ThreadCoord (geometry p)) (m : BitVec 32) : Bool :=
  integerCompare .ge false (rowWord p thread) m

def afterRowCompare (p : Params) (thread : ThreadCoord (geometry p)) (s : MachineState)
    (m : BitVec 32) : MachineState :=
  (coordinatePrefix p thread s 8).advance.write 0 (.predicate (rowInactive p thread m))

def afterRowGuard (p : Params) (thread : ThreadCoord (geometry p)) (s : MachineState)
    (m : BitVec 32) : MachineState :=
  if rowInactive p thread m then {(afterRowCompare p thread s m).advance with pc:=28}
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
  if colInactive p thread n then {(afterColCompare p thread s m n).advance with pc:=28}
  else (afterColCompare p thread s m n).advance

theorem actual_row_compare (p : Params) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (s : MachineState) (m : BitVec 32)
    (hm : s.registers 2=some (.bits 32 m)) :
    (coordinatePrefix p thread s 8).evalOpcode (geometry p) thread profile (memory p) O
      (.scalar (.compare .ge (.unsigned .w32) 0 none (.register 11) (.register 2) none)) =
      .ok (afterRowCompare p thread s m) := by
  have hr := (coordinates_actual_indices p thread s).2
  have hm' : (coordinatePrefix p thread s 8).registers 2=some (.bits 32 m) :=
    (coordinates_keep_parameter_registers p thread s 3).trans hm
  simp [afterRowCompare,rowInactive,MachineState.evalOpcode,MachineState.evalScalar,
    MachineState.operand,MachineState.bits,hr,hm',IntegerWidth.bits,
    combinePredicates,pure,Except.pure,bind,Except.bind]
  rfl

theorem actual_row_branch (p : Params) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (s : MachineState) (m : BitVec 32)
    (hs : s.status=.running) :
    (afterRowCompare p thread s m).step (geometry p) thread profile (memory p) O
      ⟨some ⟨0,false⟩,.scalar (.branch 28)⟩ = afterRowGuard p thread s m := by
  have hstatus := (coordinate_prefix_frame p thread s 8 (by decide)).2.1.trans hs
  cases h : rowInactive p thread m <;>
    simp [afterRowCompare,afterRowGuard,h,MachineState.step,MachineState.predicate,
      MachineState.evalOpcode,MachineState.evalScalar,MachineState.write,MachineState.advance,
      PTX.put,hstatus,pure,Except.pure]

theorem row_guard_of_coordinate_prefix (p : Params) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (s : MachineState) (m : BitVec 32)
    (hpc : s.pc=5) (hs : s.status=.running) (hrm : s.registers 2=some (.bits 32 m))
    (h14 : runState p profile thread O 13=coordinatePrefix p thread s 8) :
    runState p profile thread O 15=afterRowGuard p thread s m := by
  have frame := coordinate_prefix_frame p thread s 8 (by decide)
  have h15 := MachineState.run_step_of_eval program (geometry p) thread profile (memory p) O 13
    (coordinatePrefix p thread s 8)
    (afterRowCompare p thread s m)
    (.scalar (.compare .ge (.unsigned .w32) 0 none (.register 11) (.register 2) none))
    h14 (frame.2.1.trans hs)
    (by rw [frame.1,hpc];rfl)
    (actual_row_compare p profile thread O _ m hrm)
  change runState p profile thread O 14=_ at h15
  change MachineState.tick program (geometry p) thread profile (memory p) O
    (runState p profile thread O 14)=_
  rw [h15]
  have hstatus : (afterRowCompare p thread s m).status=.running := by
    simpa only [afterRowCompare,MachineState.write,MachineState.advance] using
      frame.2.1.trans hs
  have hcpc : (afterRowCompare p thread s m).pc=14 := by
    change (coordinatePrefix p thread s 8).pc+1=14
    rw [frame.1,hpc]
  simp only [MachineState.tick,hstatus,hcpc]
  change (afterRowCompare p thread s m).step
    (geometry p) thread profile (memory p) O ⟨some ⟨0,false⟩,.scalar (.branch 28)⟩=_
  exact actual_row_branch p profile thread O _ m hs

theorem row_out_of_range_exits (p : Params) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (s : MachineState) (m : BitVec 32)
    (hs : s.status=.running) (hout : rowInactive p thread m=true)
    (h16 : runState p profile thread O 15=afterRowGuard p thread s m) :
    runState p profile thread O 16=exitResult p thread (afterRowGuard p thread s m) := by
  have hstatus := (coordinate_prefix_frame p thread s 8 (by decide)).2.1.trans hs
  apply MachineState.run_step_of_eval program (geometry p) thread profile (memory p) O 15
    (afterRowGuard p thread s m) (exitResult p thread (afterRowGuard p thread s m))
    (.scalar .exit) h16
  · simp [afterRowGuard,afterRowCompare,hout,MachineState.advance,MachineState.write,hstatus]
  · simp [afterRowGuard,hout,program]; rfl
  · rfl

theorem actual_col_compare (p : Params) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (s : MachineState) (m n : BitVec 32)
    (hn : s.registers 3=some (.bits 32 n)) (hrow : rowInactive p thread m=false) :
    (afterRowGuard p thread s m).evalOpcode (geometry p) thread profile (memory p) O
      (.scalar (.compare .ge (.unsigned .w32) 0 none (.register 7) (.register 3) none)) =
      .ok (afterColCompare p thread s m n) := by
  have hc := (coordinates_actual_indices p thread s).1
  have hn' : (coordinatePrefix p thread s 8).registers 3=some (.bits 32 n) :=
    (coordinates_keep_parameter_registers p thread s 4).trans hn
  simp [afterColCompare,afterRowGuard,afterRowCompare,hrow,colInactive,
    MachineState.evalOpcode,MachineState.evalScalar,MachineState.operand,MachineState.bits,
    MachineState.write,MachineState.advance,PTX.put,hc,hn',IntegerWidth.bits,
    combinePredicates,pure,Except.pure,bind,Except.bind]
  rfl

theorem actual_col_branch (p : Params) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (s : MachineState) (m n : BitVec 32)
    (hs : s.status=.running) (hrow : rowInactive p thread m=false) :
    (afterColCompare p thread s m n).step (geometry p) thread profile (memory p) O
      ⟨some ⟨0,false⟩,.scalar (.branch 28)⟩ = afterColGuard p thread s m n := by
  have hstatus := (coordinate_prefix_frame p thread s 8 (by decide)).2.1.trans hs
  cases h : colInactive p thread n <;>
    simp [afterColGuard,afterColCompare,afterRowGuard,afterRowCompare,hrow,h,
      MachineState.step,MachineState.predicate,MachineState.evalOpcode,MachineState.evalScalar,
      MachineState.write,MachineState.advance,PTX.put,hstatus,pure,Except.pure]

theorem col_guard_of_row_prefix (p : Params) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (s : MachineState) (m n : BitVec 32)
    (hpc : s.pc=5) (hs : s.status=.running) (hrn : s.registers 3=some (.bits 32 n))
    (hrow : rowInactive p thread m=false)
    (h16 : runState p profile thread O 15=afterRowGuard p thread s m) :
    runState p profile thread O 17=afterColGuard p thread s m n := by
  have frame := coordinate_prefix_frame p thread s 8 (by decide)
  have hstatus : (afterRowGuard p thread s m).status=.running := by
    simp only [afterRowGuard,hrow,Bool.false_eq_true,reduceIte,afterRowCompare,
      MachineState.advance,MachineState.write]
    exact frame.2.1.trans hs
  have hcpc : (afterRowGuard p thread s m).pc=15 := by
    simp only [afterRowGuard,hrow,Bool.false_eq_true,reduceIte,afterRowCompare,
      MachineState.advance,MachineState.write]
    rw [frame.1,hpc]
  have h17 := MachineState.run_step_of_eval program (geometry p) thread profile (memory p) O 15
    (afterRowGuard p thread s m)
    (afterColCompare p thread s m n)
    (.scalar (.compare .ge (.unsigned .w32) 0 none (.register 7) (.register 3) none))
    h16 hstatus (by rw [hcpc];rfl)
    (actual_col_compare p profile thread O _ m n hrn hrow)
  change runState p profile thread O 16=_ at h17
  change MachineState.tick program (geometry p) thread profile (memory p) O
    (runState p profile thread O 16)=_
  rw [h17]
  have hcs : (afterColCompare p thread s m n).status=.running := by
    simpa only [afterColCompare,MachineState.write,MachineState.advance] using hstatus
  have hcp : (afterColCompare p thread s m n).pc=16 := by
    change (afterRowGuard p thread s m).pc+1=16
    rw [hcpc]
  simp only [MachineState.tick,hcs,hcp]
  change (afterColCompare p thread s m n).step
    (geometry p) thread profile (memory p) O ⟨some ⟨0,false⟩,.scalar (.branch 28)⟩=_
  exact actual_col_branch p profile thread O _ m n hs hrow

theorem col_out_of_range_exits (p : Params) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (s : MachineState) (m n : BitVec 32)
    (hs : s.status=.running) (hrow : rowInactive p thread m=false)
    (hout : colInactive p thread n=true)
    (h18 : runState p profile thread O 17=afterColGuard p thread s m n) :
    runState p profile thread O 18=exitResult p thread (afterColGuard p thread s m n) := by
  have hstatus := (coordinate_prefix_frame p thread s 8 (by decide)).2.1.trans hs
  apply MachineState.run_step_of_eval program (geometry p) thread profile (memory p) O 17
    (afterColGuard p thread s m n) (exitResult p thread (afterColGuard p thread s m n))
    (.scalar .exit) h18
  · simp [afterColGuard,afterColCompare,afterRowGuard,afterRowCompare,hrow,hout,
      MachineState.advance,MachineState.write,hstatus]
  · simp [afterColGuard,hout,program]; rfl
  · rfl

#print axioms actual_row_compare
#print axioms actual_row_branch
#print axioms row_guard_of_coordinate_prefix
#print axioms row_out_of_range_exits
#print axioms actual_col_compare
#print axioms actual_col_branch
#print axioms col_guard_of_row_prefix
#print axioms col_out_of_range_exits
end MoECombine
