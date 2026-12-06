import Kernels.HopperMatmulParam.RefillTransferProof
namespace HopperMatmulParam
open PTX.Model
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768

def nextCounter (counter : BitVec 32) : BitVec 32 := counter+1
def loopFlag (counter tripCount : BitVec 32) : Bool :=
  integerCompare .lt false (nextCounter counter) tripCount
def loopIncrement (counter : BitVec 32) (s : MachineState) : MachineState :=
  s.advance.write 6 (.bits 32 (nextCounter counter))
def loopCompare (counter tripCount : BitVec 32) (s : MachineState) : MachineState :=
  (loopIncrement counter s).advance.write 3 (.predicate (loopFlag counter tripCount))
def loopBackedge (counter tripCount : BitVec 32) (s : MachineState) : MachineState :=
  if loopFlag counter tripCount then {(loopCompare counter tripCount s).advance with pc:=24}
  else (loopCompare counter tripCount s).advance

theorem loop_increment_source : program[51]?=some ⟨none,
    .scalar (.integerBinary .add false .w32 6 (.register 6) (.immediate (.bits 32 1)))⟩ := rfl
theorem loop_compare_source : program[52]?=some ⟨none,
    .scalar (.compare .lt (.unsigned .w32) 3 none (.register 6) (.register 4) none)⟩ := rfl
theorem loop_backedge_source : program[53]?=some ⟨some ⟨3,false⟩,.scalar (.branch 24)⟩ := rfl

theorem actual_loop_increment (p : Params) (initial : InitialMemory) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (counter : BitVec 32) (s : MachineState)
    (hc : s.registers 6=some (.bits 32 counter)) :
    s.evalOpcode (geometry p) thread profile (memory p initial) O
      (.scalar (.integerBinary .add false .w32 6 (.register 6) (.immediate (.bits 32 1))))=
      .ok (loopIncrement counter s) := by
  simp [MachineState.evalOpcode,MachineState.evalScalar,MachineState.operand,MachineState.bits,
    loopIncrement,nextCounter,hc,pure,Except.pure,bind,Except.bind]
  all_goals rfl

theorem actual_loop_compare (p : Params) (initial : InitialMemory) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (counter tripCount : BitVec 32) (s : MachineState)
    (ht : s.registers 4=some (.bits 32 tripCount)) :
    (loopIncrement counter s).evalOpcode (geometry p) thread profile (memory p initial) O
      (.scalar (.compare .lt (.unsigned .w32) 3 none (.register 6) (.register 4) none))=
      .ok (loopCompare counter tripCount s) := by
  simp [MachineState.evalOpcode,MachineState.evalScalar,MachineState.operand,MachineState.bits,
    loopCompare,loopIncrement,loopFlag,MachineState.write,MachineState.advance,PTX.put,
    ht,pure,Except.pure,bind,Except.bind,combinePredicates]
  all_goals rfl

theorem actual_loop_backedge (p : Params) (initial : InitialMemory) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (counter tripCount : BitVec 32) (s : MachineState)
    (running : s.status=.running) :
    (loopCompare counter tripCount s).step (geometry p) thread profile (memory p initial) O
      ⟨some ⟨3,false⟩,.scalar (.branch 24)⟩=loopBackedge counter tripCount s := by
  cases flag : loopFlag counter tripCount <;>
    simp [loopBackedge,loopCompare,loopIncrement,flag,MachineState.step,MachineState.predicate,
      MachineState.evalOpcode,MachineState.evalScalar,MachineState.write,MachineState.advance,
      PTX.put,running,pure,Except.pure]

theorem run_loop_backedge (p : Params) (initial : InitialMemory) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (counter tripCount : BitVec 32)
    (s : MachineState) (index : Nat)
    (hc : s.registers 6=some (.bits 32 counter)) (ht : s.registers 4=some (.bits 32 tripCount))
    (reached : runState p profile initial thread O index=s) (pc : s.pc=51) (running : s.status=.running) :
    runState p profile initial thread O (index+3)=loopBackedge counter tripCount s := by
  have incrementRun:=MachineState.run_step_of_eval program (geometry p) thread profile (memory p initial) O index
    s (loopIncrement counter s)
    (.scalar (.integerBinary .add false .w32 6 (.register 6) (.immediate (.bits 32 1))))
    reached running (by rw [pc];exact loop_increment_source)
    (actual_loop_increment p initial profile thread O counter s hc)
  have compareRun:=MachineState.run_step_of_eval program (geometry p) thread profile (memory p initial) O (index+1)
    (loopIncrement counter s) (loopCompare counter tripCount s)
    (.scalar (.compare .lt (.unsigned .w32) 3 none (.register 6) (.register 4) none))
    incrementRun running (by change program[s.pc+1]?=_;rw [pc];exact loop_compare_source)
    (actual_loop_compare p initial profile thread O counter tripCount s ht)
  change runState p profile initial thread O (index+2)=loopCompare counter tripCount s at compareRun
  change MachineState.tick program (geometry p) thread profile (memory p initial) O
    (runState p profile initial thread O (index+2))=_
  rw [compareRun]
  have hs : (loopCompare counter tripCount s).status=.running := running
  have hp : (loopCompare counter tripCount s).pc=53 := by change s.pc+1+1=53;omega
  simp only [MachineState.tick,hs,hp,loop_backedge_source]
  exact actual_loop_backedge p initial profile thread O counter tripCount s running

theorem loop_backedge_frame (counter tripCount : BitVec 32) (s : MachineState) (pc : s.pc=51) :
    (loopBackedge counter tripCount s).pc=(if loopFlag counter tripCount then 24 else 54) ∧
    (loopBackedge counter tripCount s).status=s.status ∧
    (loopBackedge counter tripCount s).query=s.query ∧
    (loopBackedge counter tripCount s).instruction=s.instruction+3 ∧
    (loopBackedge counter tripCount s).registers 6=some (.bits 32 (nextCounter counter)) := by
  cases flag : loopFlag counter tripCount <;>
    simp [loopBackedge,loopCompare,loopIncrement,flag,MachineState.advance,MachineState.write,PTX.put,pc]

theorem loop_backedge_register_frame (counter tripCount : BitVec 32) (s : MachineState)
    (register : Register) (notCounter : register≠6) (notPredicate : register≠3) :
    (loopBackedge counter tripCount s).registers register=s.registers register := by
  cases flag : loopFlag counter tripCount <;>
    simp [loopBackedge,loopCompare,loopIncrement,flag,MachineState.advance,MachineState.write,
      PTX.put,notCounter,notPredicate]

#print axioms loop_increment_source
#print axioms loop_compare_source
#print axioms loop_backedge_source
#print axioms actual_loop_increment
#print axioms actual_loop_compare
#print axioms actual_loop_backedge
#print axioms run_loop_backedge
#print axioms loop_backedge_frame
#print axioms loop_backedge_register_frame
end HopperMatmulParam
