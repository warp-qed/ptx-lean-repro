import Kernels.HopperMatmulParam.WitnessEntryProof
import Kernels.HopperMatmulParam.WitnessPrefillOracleProof
namespace HopperMatmulParam.Witness
open PTX.Model
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

/-- The actual dispatch state determined by the fixed entry arguments. -/
abbrev prefillStart (p : Params) (thread : ThreadCoord (geometry p)) : MachineState:=
  prefillEntry p thread (fixedEntry p thread)

/-- Forward source execution of expect-tx,A,B, using actual general-evaluator
transfers. No completed execution is assumed to manufacture this prefix. -/
theorem initial_pair_forward (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (index : Nat)
    (stage : Fin 2) (state aState bState : MachineState)
    (reached : runState p profile initial thread O index=state)
    (pc : state.pc=12+3*stage.val) (running : state.status=.running)
    (dataA : TmaTransfer p initial thread O (initialTmaSpec stage 0) (expectResult p thread stage state) aState)
    (dataB : TmaTransfer p initial thread O (initialTmaSpec stage 1) aState bState) :
    runState p profile initial thread O (index+3)=bState ∧
      bState.pc=state.pc+3 ∧ bState.registers=state.registers ∧
      bState.status=state.status ∧ bState.instruction=state.instruction+3:=by
  have expectRun:=MachineState.run_step_of_eval program (geometry p) thread profile (memory p initial) O
    index state (expectResult p thread stage state) (.mbarrier (expectSpec stage))
    reached running (by rw [pc];exact expect_source_fetch stage) (actual_expect p initial thread O stage state)
  change runState p profile initial thread O (index+1)=_ at expectRun
  have frame:=expect_frame p thread stage state
  have aPC : (expectResult p thread stage state).pc=13+3*stage.val+0:=by rw [frame.1,pc];omega
  have aRun:=MachineState.run_step_of_eval program (geometry p) thread profile (memory p initial) O
    (index+1) (expectResult p thread stage state) aState (.tma2D (initialTmaSpec stage 0))
    expectRun (frame.2.1.trans running) (by rw [aPC];exact initial_tma_source stage 0) dataA.evaluation
  change runState p profile initial thread O (index+2)=_ at aRun
  have bPC : aState.pc=13+3*stage.val+1:=by rw [dataA.pc,frame.1,pc];omega
  have bRun:=MachineState.run_step_of_eval program (geometry p) thread profile (memory p initial) O
    (index+2) aState bState (.tma2D (initialTmaSpec stage 1)) aRun
    (dataA.status.trans (frame.2.1.trans running)) (by rw [bPC];exact initial_tma_source stage 1)
    dataB.evaluation
  change runState p profile initial thread O (index+3)=_ at bRun
  refine ⟨bRun,?_,?_,?_,?_⟩
  · rw [dataB.pc,dataA.pc,frame.1]
  · exact dataB.registers.trans (dataA.registers.trans frame.2.2.1)
  · exact dataB.status.trans (dataA.status.trans frame.2.1)
  · rw [dataB.instruction,dataA.instruction,frame.2.2.2.1]

theorem producer_prefill_forward (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (producer : producerFlag p thread=true)
    (a0 b0 a1 final : MachineState)
    (dataA0 : TmaTransfer p initial thread O (initialTmaSpec 0 0) (expectResult p thread 0 (prefillStart p thread)) a0)
    (dataB0 : TmaTransfer p initial thread O (initialTmaSpec 0 1) a0 b0)
    (dataA1 : TmaTransfer p initial thread O (initialTmaSpec 1 0) (expectResult p thread 1 b0) a1)
    (dataB1 : TmaTransfer p initial thread O (initialTmaSpec 1 1) a1 final) :
    runState p profile initial thread O 18=final ∧
      PrefillData p initial thread O (prefillEntry p thread (runState p profile initial thread O 4)) final ∧
      final.pc=18 ∧ final.status=.running ∧ final.registers=(prefillStart p thread).registers:=by
  have frame:=prefill_dispatch_frame p thread
  have reached : runState p profile initial thread O 12=prefillStart p thread:=by
    simpa only [firstBarrierSteps,producer,↓reduceIte] using actual_prefill_dispatch p profile initial a b pre thread O
  have entryPC : (prefillStart p thread).pc=12:=by simpa only [producer,↓reduceIte] using frame.1
  have first:=initial_pair_forward p profile initial thread O 12 0 (prefillStart p thread) a0 b0
    reached (by simpa using entryPC) frame.2.1 dataA0 dataB0
  have bPC : b0.pc=15:=by rw [first.2.1,entryPC]
  have second:=initial_pair_forward p profile initial thread O 15 1 b0 a1 final first.1
    (by simpa using bPC) (first.2.2.2.1.trans frame.2.1) dataA1 dataB1
  refine ⟨second.1,?_,?_,?_,second.2.2.1.trans first.2.2.1⟩
  · have fixed:=actual_fixed_entry p profile initial a b pre thread O
    change runState p profile initial thread O 4=fixedEntry p thread at fixed
    rw [fixed]
    exact Or.inl ⟨producer,a0,b0,a1,dataA0,dataB0,dataA1,dataB1⟩
  · rw [second.2.1,bPC]
  · exact second.2.2.2.1.trans (first.2.2.2.1.trans frame.2.1)

theorem consumer_prefill_forward (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (consumer : producerFlag p thread=false) :
    runState p profile initial thread O 9=prefillStart p thread ∧
      PrefillData p initial thread O (prefillEntry p thread (runState p profile initial thread O 4)) (prefillStart p thread) ∧
      (prefillStart p thread).pc=18 ∧ (prefillStart p thread).status=.running ∧
      (prefillStart p thread).query=0:=by
  have frame:=prefill_dispatch_frame p thread
  refine ⟨?_,?_,?_,frame.2.1,frame.2.2.1⟩
  · simpa only [firstBarrierSteps,consumer,Bool.false_eq_true,↓reduceIte] using
      actual_prefill_dispatch p profile initial a b pre thread O
  · have fixed:=actual_fixed_entry p profile initial a b pre thread O
    change runState p profile initial thread O 4=fixedEntry p thread at fixed
    rw [fixed]
    exact Or.inr ⟨consumer,rfl⟩
  · simpa only [consumer,Bool.false_eq_true,↓reduceIte] using frame.1

#print axioms initial_pair_forward
#print axioms producer_prefill_forward
#print axioms consumer_prefill_forward
end HopperMatmulParam.Witness
