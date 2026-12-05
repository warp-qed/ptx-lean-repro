import Kernels.HopperMatmul.ProducerInitProof
namespace HopperMatmul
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

theorem first_barrier_preserves_parameters (p : Params) (thread : ThreadCoord (geometry p))
    (s : MachineState) (slot : ParameterSlot) :
    (firstBarrierState p thread s).registers (slotDst slot)=s.registers (slotDst slot) := by
  have h:=header_preserves_parameters p thread s slot
  cases flag : producerFlag p thread <;>
    simpa only [firstBarrierState,flag,Bool.false_eq_true,reduceIte,publishedInit,initialized,initResult,
      MachineState.advance] using h

theorem complete_to_first_barrier (p : Params) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (steps : Nat)
    (complete : (runState p profile thread O steps).status=.exited) :
    runState p profile thread O (firstBarrierSteps p thread)=
      firstBarrierState p thread (runState p profile thread O 4) := by
  have params:=complete_parameter_prefix p profile thread O steps complete 4 (by decide)
  have h7:=complete_header p profile thread O steps complete
  cases flag : producerFlag p thread
  · simpa only [firstBarrierSteps,firstBarrierState,flag,Bool.false_eq_true,reduceIte] using h7
  · have producer:=run_producer_initialization p profile thread O
      (runState p profile thread O 4) params.1 params.2.1 flag h7
    simpa only [firstBarrierSteps,firstBarrierState,flag,Bool.false_eq_true,reduceIte] using producer

theorem complete_first_barrier_control (p : Params) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (steps : Nat)
    (complete : (runState p profile thread O steps).status=.exited) :
    (runState p profile thread O (firstBarrierSteps p thread)).pc=10 ∧
    (runState p profile thread O (firstBarrierSteps p thread)).status=.running ∧
    (runState p profile thread O (firstBarrierSteps p thread)).query=0 ∧
    (runState p profile thread O (firstBarrierSteps p thread)).instruction=
      firstBarrierSteps p thread+1 := by
  have params:=complete_parameter_prefix p profile thread O steps complete 4 (by decide)
  have frame:=first_barrier_frame p thread (runState p profile thread O 4) params.1
  rw [complete_to_first_barrier p profile thread O steps complete]
  refine ⟨frame.1,frame.2.1.trans params.2.1,frame.2.2.1.trans params.2.2.1,?_⟩
  rw [frame.2.2.2,params.2.2.2.1]
  unfold firstBarrierSteps
  cases producerFlag p thread <;> rfl

#print axioms first_barrier_frame
#print axioms first_barrier_preserves_parameters
#print axioms complete_to_first_barrier
#print axioms complete_first_barrier_control
end HopperMatmul
