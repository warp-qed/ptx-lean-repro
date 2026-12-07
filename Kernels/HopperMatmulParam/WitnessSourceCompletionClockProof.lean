import Kernels.HopperMatmulParam.WitnessSourceCopyCompletionProof
namespace HopperMatmulParam.Witness
open PTX.Model
set_option maxHeartbeats 8000000
set_option maxRecDepth 32768

theorem source_prefill_completion_at_clock
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (e : ObservedExecution (kernel p profile initial)) (w : ConsistencyWitness)
    (complete : e.execution.Complete)
    (snapshot : EntrySnapshot p initial profile (coord p 0) (e.execution.oracle (coord p 0)))
    (stage role : Fin 2) :
    SourceCopyCompletion e w (coord p 0) (14+3*stage.val+role.val) stage role := by
  have admitted := kernel_admitted p profile initial
  have producer : producerFlag p (coord p 0) = true := rfl
  obtain ⟨a0,b0,a1,da0,db0,da1,db1,ca0,cb0,ca1,cb1⟩ :=
    snapshot.source_prefill_copy_completions p profile initial a b pre e admitted complete w (coord p 0) producer
  have fixed := actual_fixed_entry p profile initial a b pre (coord p 0) (e.execution.oracle (coord p 0))
  change runState p profile initial (coord p 0) (e.execution.oracle (coord p 0)) 4 = fixedEntry p (coord p 0) at fixed
  have firstClock : (expectResult p (coord p 0) 0 (prefillEntry p (coord p 0)
      (runState p profile initial (coord p 0) (e.execution.oracle (coord p 0)) 4))).instruction = 14 := by
    rw [fixed]
    rfl
  have secondClock : a0.instruction = 15 := by rw [da0.instruction,firstClock]
  have thirdClock : (expectResult p (coord p 0) 1 b0).instruction = 17 := by
    change b0.instruction+1 = 17
    rw [db0.instruction,secondClock]
  have fourthClock : a1.instruction = 18 := by rw [da1.instruction,thirdClock]
  fin_cases stage <;> fin_cases role
  · simpa [firstClock] using ca0
  · simpa [secondClock,Nat.add_assoc] using cb0
  · simpa [thirdClock] using ca1
  · simpa [fourthClock] using cb1

theorem source_refill_completion_at_clock
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (e : ObservedExecution (kernel p profile initial)) (w : ConsistencyWitness)
    (complete : e.execution.Complete) (iteration : SourceIteration)
    (actual : SourceMapControlIteration p initial profile (coord p 0)
      (e.execution.oracle (coord p 0)) p.slices true iteration)
    (enabled : refillFlag iteration.1 p.slices = true) (role : Fin 2) :
    SourceCopyCompletion e w (coord p 0) (iteration.2+7+role.val) (stageIndex iteration.1) role := by
  obtain ⟨index,entry,snapshot,pc,running,clock,maps⟩ := actual
  have active : (refillFlag iteration.1 p.slices && true) = true := by rw [enabled]; rfl
  obtain ⟨first,second,firstEq,aTransfer,bTransfer,ca,cb⟩ :=
    snapshot.source_refill_copy_completions p profile initial a b pre e (kernel_admitted p profile initial)
      complete w (coord p 0) index iteration.1 p.slices true entry maps active
  have computedClock := (multiply_controls_frame p (coord p 0) snapshot.computed.issued).2.2.2.1
  change snapshot.computed.final.instruction = snapshot.computed.issued.instruction+3 at computedClock
  change snapshot.computed.issued.instruction+2 = iteration.2 at clock
  have firstClock : first.instruction = iteration.2+7 := by
    rw [firstEq]
    change (refillDispatch iteration.1 p.slices true snapshot.computed.final).instruction+1 = _
    rw [refill_dispatch_instruction,computedClock]
    have dispatchSteps : refillSteps iteration.1 p.slices true = 5 := by simp [refillSteps,enabled]
    rw [dispatchSteps]
    omega
  have secondClock : second.instruction = iteration.2+8 := by rw [aTransfer.instruction,firstClock]
  fin_cases role
  · simpa [firstClock] using ca
  · simpa [secondClock,Nat.add_assoc] using cb

#print axioms source_prefill_completion_at_clock
#print axioms source_refill_completion_at_clock
end HopperMatmulParam.Witness
