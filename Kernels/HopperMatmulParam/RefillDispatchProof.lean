import Kernels.HopperMatmulParam.RefillControlProof
namespace HopperMatmulParam
open PTX.Model
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768

def refillSteps (counter tripCount : BitVec 32) (producer : Bool) : Nat :=
  if refillFlag counter tripCount then if producer then 5 else 4 else 3
def refillDispatch (counter tripCount : BitVec 32) (producer : Bool) (s : MachineState) : MachineState :=
  if refillFlag counter tripCount then
    if producer then refillCoordinate counter tripCount producer s
    else refillProducerBranch counter tripCount producer s
  else refillRangeBranch counter tripCount s

theorem run_refill_dispatch (p : Params) (initial : InitialMemory) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (counter tripCount : BitVec 32)
    (producer : Bool) (s : MachineState) (index : Nat)
    (hc : s.registers 6=some (.bits 32 counter))
    (ht : s.registers 4=some (.bits 32 tripCount))
    (hp : s.registers 0=some (.predicate producer))
    (reached : runState p profile initial thread O index=s) (pc : s.pc=43) (running : s.status=.running) :
    runState p profile initial thread O (index+refillSteps counter tripCount producer)=
      refillDispatch counter tripCount producer s := by
  have addRun:=MachineState.run_step_of_eval program (geometry p) thread profile (memory p initial) O index
    s (refillAdd counter s)
    (.scalar (.integerBinary .add false .w32 9 (.register 6) (.immediate (.bits 32 2))))
    reached running (by rw [pc];exact refill_add_source)
    (actual_refill_add p initial profile thread O counter s hc)
  have compareRun:=MachineState.run_step_of_eval program (geometry p) thread profile (memory p initial) O (index+1)
    (refillAdd counter s) (refillCompare counter tripCount s)
    (.scalar (.compare .lt (.unsigned .w32) 2 none (.register 9) (.register 4) none))
    addRun running (by change program[s.pc+1]?=_;rw [pc];exact refill_compare_source)
    (actual_refill_compare p initial profile thread O counter tripCount s ht)
  change runState p profile initial thread O (index+2)=refillCompare counter tripCount s at compareRun
  have rangeRun : runState p profile initial thread O (index+3)=refillRangeBranch counter tripCount s := by
    change MachineState.tick program (geometry p) thread profile (memory p initial) O
      (runState p profile initial thread O (index+2))=_
    rw [compareRun]
    have hs : (refillCompare counter tripCount s).status=.running := running
    have hpc : (refillCompare counter tripCount s).pc=45 := by
      change s.pc+1+1=45
      omega
    simp only [MachineState.tick,hs,hpc,refill_range_branch_source]
    exact actual_refill_range_branch p initial profile thread O counter tripCount s running
  cases flag : refillFlag counter tripCount
  · simpa [refillSteps,refillDispatch,flag] using rangeRun
  · have rangePC : (refillRangeBranch counter tripCount s).pc=46 := by
      simp [refillRangeBranch,flag,refillCompare,refillAdd,MachineState.advance,MachineState.write,pc]
    have rangeRunning : (refillRangeBranch counter tripCount s).status=.running := by
      simp [refillRangeBranch,flag,refillCompare,refillAdd,MachineState.advance,MachineState.write,running]
    have producerRun : runState p profile initial thread O (index+4)=refillProducerBranch counter tripCount producer s := by
      change MachineState.tick program (geometry p) thread profile (memory p initial) O
        (runState p profile initial thread O (index+3))=_
      rw [rangeRun]
      simp only [MachineState.tick,rangeRunning,rangePC,refill_producer_branch_source]
      exact actual_refill_producer_branch p initial profile thread O counter tripCount producer s running hp
    cases producer
    · simpa [refillSteps,refillDispatch,flag] using producerRun
    · have producerPC : (refillProducerBranch counter tripCount true s).pc=47 := by
        simp [refillProducerBranch,refillRangeBranch,flag,refillCompare,refillAdd,
          MachineState.advance,MachineState.write,pc]
      have producerRunning : (refillProducerBranch counter tripCount true s).status=.running := by
        simp [refillProducerBranch,refillRangeBranch,flag,refillCompare,refillAdd,
          MachineState.advance,MachineState.write,running]
      have finalRun:=MachineState.run_step_of_eval program (geometry p) thread profile (memory p initial) O (index+4)
        (refillProducerBranch counter tripCount true s) (refillCoordinate counter tripCount true s)
        (.scalar (.shift true false .w32 10 (.register 9) (.immediate (.bits 32 4))))
        producerRun producerRunning (by rw [producerPC];exact refill_coordinate_source)
        (actual_refill_coordinate p initial profile thread O counter tripCount true s)
      simpa [runState,refillSteps,refillDispatch,flag,Nat.add_assoc] using finalRun

theorem refill_dispatch_frame (counter tripCount : BitVec 32) (producer : Bool)
    (s : MachineState) (pc : s.pc=43) :
    (refillDispatch counter tripCount producer s).pc=
      (if refillFlag counter tripCount && producer then 48 else 51) ∧
    (refillDispatch counter tripCount producer s).status=s.status ∧
    (refillDispatch counter tripCount producer s).query=s.query ∧
    (refillDispatch counter tripCount producer s).instruction=s.instruction+refillSteps counter tripCount producer := by
  cases flag : refillFlag counter tripCount <;> cases producer <;>
    simp [refillDispatch,refillSteps,refillCoordinate,refillProducerBranch,refillRangeBranch,
      refillCompare,refillAdd,flag,MachineState.advance,MachineState.write,pc]

#print axioms run_refill_dispatch
#print axioms refill_dispatch_frame
end HopperMatmulParam
