import Kernels.HopperMatmulParam.EntryFramesProof
namespace HopperMatmulParam.Witness
open PTX.Model
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768

theorem actual_prefill_dispatch
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (thread : ThreadCoord (geometry p)) (O : Oracle) :
    runState p profile initial thread O (firstBarrierSteps p thread+2)=
      prefillEntry p thread (fixedEntry p thread) :=
  run_to_prefill_dispatch p profile initial thread O (fixedEntry p thread) rfl rfl
    (actual_to_first_barrier p profile initial a b pre thread O)

theorem prefill_dispatch_frame (p : Params) (thread : ThreadCoord (geometry p)) :
    let entry:=prefillEntry p thread (fixedEntry p thread)
    entry.pc=(if producerFlag p thread then 12 else 18) ∧
    entry.status=.running ∧ entry.query=0 ∧ entry.instruction=firstBarrierSteps p thread+3 ∧
    entry.registers 20=some (.bits 64 p.parameterWindow.base) ∧
    entry.registers 21=some (.bits 64 (p.parameterWindow.base+128)) ∧
    entry.registers 22=some (.bits 64 p.c) ∧
    entry.registers 4=some (.bits 32 p.slices) := by
  dsimp only
  have frame:=prefill_entry_control p thread (fixedEntry p thread) rfl
  have first:=first_barrier_frame p thread (fixedEntry p thread) rfl
  have query : (prefillEntry p thread (fixedEntry p thread)).query=0 := by
    cases flag : producerFlag p thread <;>
      simpa only [prefillEntry,flag,Bool.false_eq_true,reduceIte,afterFirstBarrier,
        MachineState.advance,MachineState.emitKinds] using first.2.2.1.trans (show (fixedEntry p thread).query=0 from rfl)
  have instruction : (prefillEntry p thread (fixedEntry p thread)).instruction=firstBarrierSteps p thread+3 := by
    cases flag : producerFlag p thread <;>
      simp only [prefillEntry,flag,Bool.false_eq_true,reduceIte,afterFirstBarrier,MachineState.advance,
        MachineState.emitKinds,first.2.2.2,show (fixedEntry p thread).instruction=5 from rfl,firstBarrierSteps,flag] <;> omega
  have inputs:=fixed_entry_inputs p thread
  refine ⟨frame.1,frame.2,query,instruction,?_,?_,?_,?_⟩
  · exact (prefill_entry_input p thread _ 20 (by simp)).trans inputs.1
  · exact (prefill_entry_input p thread _ 21 (by simp)).trans inputs.2.1
  · exact (prefill_entry_input p thread _ 22 (by simp)).trans inputs.2.2.1
  · exact (prefill_entry_input p thread _ 4 (by simp)).trans inputs.2.2.2.1

#print axioms actual_prefill_dispatch
#print axioms prefill_dispatch_frame
end HopperMatmulParam.Witness
