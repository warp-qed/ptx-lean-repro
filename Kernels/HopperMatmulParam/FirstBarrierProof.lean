import Kernels.HopperMatmulParam.ProducerInitProof
namespace HopperMatmulParam
open PTX.Model
set_option maxHeartbeats 3000000
set_option maxRecDepth 32768

def firstBarrierSteps (p : Params) (thread : ThreadCoord (geometry p)) : Nat :=
  if producerFlag p thread then 10 else 7

def firstBarrierState (p : Params) (thread : ThreadCoord (geometry p))
    (parameters : MachineState) : MachineState :=
  if producerFlag p thread then publishedInit p thread parameters
  else afterProducerGuard p thread parameters

theorem first_barrier_frame (p : Params) (thread : ThreadCoord (geometry p))
    (s : MachineState) (pc : s.pc=4) :
    (firstBarrierState p thread s).pc=10 ∧
    (firstBarrierState p thread s).status=s.status ∧
    (firstBarrierState p thread s).query=s.query ∧
    (firstBarrierState p thread s).instruction=s.instruction+
      (firstBarrierSteps p thread-4) := by
  cases h : producerFlag p thread <;>
    simp [firstBarrierState,firstBarrierSteps,publishedInit,initialized,initResult,
      afterProducerGuard,afterProducerCompare,afterThreadIndex,h,pc,
      MachineState.advance,MachineState.write]

theorem first_barrier_preserves_input (p : Params) (thread : ThreadCoord (geometry p))
    (s : MachineState) (register : Register)
    (input : register=4 ∨ register=20 ∨ register=21 ∨ register=22) :
    (firstBarrierState p thread s).registers register=s.registers register:=by
  have h:=header_preserves_input p thread s register input
  cases flag : producerFlag p thread <;>
    simpa only [firstBarrierState,flag,Bool.false_eq_true,reduceIte,publishedInit,initialized,
      initResult,MachineState.advance] using h

/-- The real entry reaches the initialization barrier for every data Oracle;
no Complete or desired-result premise is needed for these instructions. -/
theorem actual_to_first_barrier (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (thread : ThreadCoord (geometry p)) (oracle : Oracle) :
    runState p profile initial thread oracle (firstBarrierSteps p thread)=
      firstBarrierState p thread (fixedEntry p thread):=by
  have header:=actual_fixed_header p profile initial a b pre thread oracle
  cases flag : producerFlag p thread
  · simpa only [firstBarrierSteps,firstBarrierState,flag,Bool.false_eq_true,reduceIte] using header
  · have initialized:=run_producer_initialization p profile initial thread oracle
      (fixedEntry p thread) (fixed_entry_inputs p thread).2.2.2.2.1 rfl flag header
    simpa only [firstBarrierSteps,firstBarrierState,flag,reduceIte] using initialized

#print axioms first_barrier_frame
#print axioms first_barrier_preserves_input
#print axioms actual_to_first_barrier
end HopperMatmulParam
