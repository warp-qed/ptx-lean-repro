import Kernels.HopperMatmul.WitnessParameterProof
import Kernels.HopperMatmul.EntryFramesProof
namespace HopperMatmul.Witness
open PTX.Model
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

theorem actual_initialized_barrier (p : Params) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) :
    runState p profile thread O (firstBarrierSteps p thread)=
      firstBarrierState p thread (parameterPrefix p thread (parameterArguments p) 4) := by
  have frame:=parameter_prefix_frame p thread (parameterArguments p) 4 (by decide)
  have header:=actual_header p profile thread O
  cases flag : producerFlag p thread
  · simpa only [firstBarrierSteps,firstBarrierState,flag,Bool.false_eq_true,reduceIte] using header
  · have producer:=run_producer_initialization p profile thread O
      (parameterPrefix p thread (parameterArguments p) 4) frame.1 frame.2.1 flag header
    simpa only [firstBarrierSteps,firstBarrierState,flag,Bool.false_eq_true,reduceIte] using producer

theorem actual_prefill_dispatch (p : Params) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) :
    runState p profile thread O (firstBarrierSteps p thread+2)=
      prefillEntry p thread (parameterPrefix p thread (parameterArguments p) 4) := by
  have frame:=parameter_prefix_frame p thread (parameterArguments p) 4 (by decide)
  exact run_to_prefill_dispatch p profile thread O _ frame.1 frame.2.1
    (actual_initialized_barrier p profile thread O)

/-- The real state before producer TMA, with its clock and query position.
Consumers are already at pc18 and issue no prefill copy. -/
theorem prefill_dispatch_frame (p : Params) (thread : ThreadCoord (geometry p)) :
    let entry:=prefillEntry p thread (parameterPrefix p thread (parameterArguments p) 4)
    entry.pc=(if producerFlag p thread then 12 else 18) ∧
    entry.status=.running ∧ entry.query=0 ∧
    entry.instruction=firstBarrierSteps p thread+3 ∧
    entry.registers 20=some (.bits 64 p.mapA) ∧
    entry.registers 21=some (.bits 64 p.mapB) ∧
    entry.registers 22=some (.bits 64 p.c) ∧
    entry.registers 4=some (.bits 32 p.slices) := by
  dsimp only
  have parameterFrame:=parameter_prefix_frame p thread (parameterArguments p) 4 (by decide)
  have frame:=prefill_entry_control p thread _ parameterFrame.1
  have first:=first_barrier_frame p thread _ parameterFrame.1
  have query : (prefillEntry p thread (parameterPrefix p thread (parameterArguments p) 4)).query=0 := by
    cases flag : producerFlag p thread <;>
      simpa only [prefillEntry,flag,Bool.false_eq_true,reduceIte,afterFirstBarrier,
        MachineState.advance,MachineState.emitKinds] using first.2.2.1.trans parameterFrame.2.2.1
  have instruction : (prefillEntry p thread (parameterPrefix p thread (parameterArguments p) 4)).instruction=
      firstBarrierSteps p thread+3 := by
    cases flag : producerFlag p thread <;>
      simp [prefillEntry,flag,afterFirstBarrier,MachineState.advance,MachineState.emitKinds,
        first.2.2.2,parameterFrame.2.2.2,firstBarrierSteps]
  refine ⟨frame.1,frame.2.trans parameterFrame.2.1,query,instruction,?_,?_,?_,?_⟩
  · exact (prefill_entry_parameter p thread _ 0).trans
      (parameter_prefix_register p thread (parameterArguments p) 0)
  · exact (prefill_entry_parameter p thread _ 1).trans
      (parameter_prefix_register p thread (parameterArguments p) 1)
  · exact (prefill_entry_parameter p thread _ 2).trans
      (parameter_prefix_register p thread (parameterArguments p) 2)
  · exact (prefill_entry_parameter p thread _ 3).trans
      (parameter_prefix_register p thread (parameterArguments p) 3)

#print axioms actual_initialized_barrier
#print axioms actual_prefill_dispatch
#print axioms prefill_dispatch_frame
end HopperMatmul.Witness
