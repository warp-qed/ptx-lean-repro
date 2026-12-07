import Kernels.HopperMatmulParam.WitnessOutputProof
namespace HopperMatmulParam.Witness
open PTX.Model
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

/-- Every original Pre admits an actually exiting thread run through the
original initialization,allT iterations,output writes and ret. This uses the
common interpreter throughout. It does not assert global consistency or Post. -/
theorem original_thread_execution_exists
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (thread : ThreadCoord (geometry p)) (answers : LoopAnswers)
    (two : ∀ slice role element,(answers.payload slice role element).size=2) (tail : Oracle) :
    ∃ steps,(runState p profile initial thread (sourceOracle p initial thread answers tail) steps).status=.exited:=by
  let O:=sourceOracle p initial thread answers tail
  obtain ⟨entry,count,loopFinal,entryRun,loopRun,trace,pc,running,threadIndex,base,registers,tailAnswers⟩:=
    original_source_to_output p profile initial a b pre thread answers two tail
  obtain ⟨output,exitedRun,exited,query⟩:=original_output_exists p profile initial a b pre thread O loopFinal
    (prefillSteps p thread+6+count) (answers.result (p.slices.toNat-1)) loopRun pc running threadIndex base registers
  refine ⟨prefillSteps p thread+6+count+14,?_⟩
  rw [exitedRun]
  exact exited

/-- Assemble an actual Complete and FaultFree candidate for each original
Pre and typed answer family. This supplies the operational part of a future
joint witness. Consistent is deliberately absent: the same candidate must
still be checked against all22 original constraints and the matrix rules. -/
theorem original_complete_execution_exists
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (answers : ThreadCoord (geometry p) → LoopAnswers)
    (two : ∀ thread slice role element,((answers thread).payload slice role element).size=2)
    (tail : ThreadCoord (geometry p) → Oracle) :
    ∃ execution : ExecutionCandidate (kernel p profile initial),
      (∀ thread,execution.oracle thread=sourceOracle p initial thread (answers thread) (tail thread)) ∧
      execution.Complete ∧ execution.FaultFree:=by
  classical
  have exits (thread : ThreadCoord (geometry p)):=
    original_thread_execution_exists p profile initial a b pre thread (answers thread) (two thread) (tail thread)
  let execution : ExecutionCandidate (kernel p profile initial):=
    ⟨fun thread=>sourceOracle p initial thread (answers thread) (tail thread),fun thread=>Classical.choose (exits thread)⟩
  have complete : execution.Complete:=by
    intro thread
    change (runState p profile initial thread (sourceOracle p initial thread (answers thread) (tail thread))
      (Classical.choose (exits thread))).status=.exited
    exact Classical.choose_spec (exits thread)
  exact ⟨execution,fun _=>rfl,complete,execution.complete_faultFree complete⟩

#print axioms original_thread_execution_exists
#print axioms original_complete_execution_exists
end HopperMatmulParam.Witness
