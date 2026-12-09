import Kernels.HopperMatmulParam.WitnessOrderedObjectLogProof
import Kernels.HopperMatmulParam.InitializationFenceEventsProof
import Common.Proof.Execution.Collectives.WgmmaControlProjectionRules
namespace HopperMatmulParam.Witness
open PTX.Model
set_option maxHeartbeats 6000000
set_option maxRecDepth 32768

def matrixCollectiveEvent (p : Params) (thread : ThreadCoord (geometry p))
    (clock : Nat) (slot : Fin 2) : Event SymbolicByte :=
  ⟨.program ⟨(geometry p).threadId thread,clock+slot.val,0,0⟩,
    .wgmmaControl ⟨40+slot.val,if slot.val = 0 then .commit else .wait 0⟩⟩

theorem collective_poll_projection (p : Params) (thread : ThreadCoord (geometry p))
    (counter : BitVec 32) (success : Bool) (state : MachineState) :
    wgmmaControlEvents (pollResult p thread counter success state).events =
      wgmmaControlEvents state.events := by
  cases success <;> simp [pollResult,waitResult,MachineState.advance,
    wgmmaControlEvents,Event.wgmmaControlOnly?]

theorem WaitTrace.collective_projection {p : Params} {thread : ThreadCoord (geometry p)}
    {O : Oracle} {counter : BitVec 32} {entry final : MachineState} {count : Nat}
    (trace : WaitTrace p thread O counter entry count final) :
    wgmmaControlEvents final.events = wgmmaControlEvents entry.events := by
  induction trace with
  | success state answer => exact collective_poll_projection p thread counter true state
  | retry state count final answer tail ih =>
    exact ih.trans (collective_poll_projection p thread counter false state)

theorem collective_compute_projection
    {p : Params} {initial : InitialMemory} {thread : ThreadCoord (geometry p)}
    {O : Oracle} {counter : BitVec 32} {entry : MachineState}
    (snapshot : ComputeSnapshot p initial thread O counter entry) (pc : entry.pc = 24) :
    wgmmaControlEvents snapshot.final.events = wgmmaControlEvents entry.events ++
      [matrixCollectiveEvent p thread snapshot.issued.instruction 0,
       matrixCollectiveEvent p thread snapshot.issued.instruction 1] := by
  have stageEvents := (stage_frame counter entry 8 (by decide)).2.2.2.2
  have inputEvents := (descriptor_frame counter snapshot.waited 5 (by decide)).2.2.2.2
  have inputPC := (snapshot.input_control pc).1
  have issuedPC : snapshot.issued.pc = 40 := by
    rw [snapshot.valid.nextState,(multiply_data_frame p thread _ snapshot.data).1,inputPC]
  have controls : wgmmaControlEvents snapshot.final.events = wgmmaControlEvents snapshot.issued.events ++
      [matrixCollectiveEvent p thread snapshot.issued.instruction 0,
       matrixCollectiveEvent p thread snapshot.issued.instruction 1] := by
    simp [ComputeSnapshot.final,computedState,afterMultiplyBarrier,afterWaitGroup,afterCommit,
      MachineState.emitKinds,MachineState.advance,wgmmaControlEvents,List.filterMap_append,
      Event.wgmmaControlOnly?,matrixCollectiveEvent,issuedPC,List.filterMap_cons,List.filterMap_nil]
  rw [controls,snapshot.data.wgmma_control_projection _ _ _ _ _ _ snapshot.valid,
    inputEvents,WaitTrace.collective_projection snapshot.trace,stageEvents]

theorem collective_expect_projection (p : Params) (thread : ThreadCoord (geometry p))
    (stage : Fin 2) (state : MachineState) :
    wgmmaControlEvents (expectResult p thread stage state).events =
      wgmmaControlEvents state.events := by
  simp [expectResult,MachineState.advance,wgmmaControlEvents,Event.wgmmaControlOnly?]

theorem collective_dispatch_projection (counter tripCount : BitVec 32) (producer : Bool)
    (state : MachineState) :
    wgmmaControlEvents (refillDispatch counter tripCount producer state).events =
      wgmmaControlEvents state.events := by
  cases flag : refillFlag counter tripCount <;> cases producer <;>
    simp [refillDispatch,refillCoordinate,refillProducerBranch,refillRangeBranch,refillCompare,
      refillAdd,flag,MachineState.write,MachineState.advance]

theorem RefillData.collective_projection
    {p : Params} {initial : InitialMemory} {thread : ThreadCoord (geometry p)}
    {O : Oracle} {counter tripCount : BitVec 32} {producer : Bool} {entry final : MachineState}
    (data : RefillData p initial thread O counter tripCount producer entry final) :
    wgmmaControlEvents final.events = wgmmaControlEvents entry.events := by
  rcases data with ⟨flag,first,second,firstEq,a,b⟩ | ⟨flag,same⟩
  · rw [MachineState.evalTma2D_wgmma_control_projection _ _ _ _ _ _ _ b.evaluation,
      MachineState.evalTma2D_wgmma_control_projection _ _ _ _ _ _ _ a.evaluation,
      firstEq,collective_expect_projection,collective_dispatch_projection]
  · rw [same,collective_dispatch_projection]

theorem collective_iteration_projection
    {p : Params} {initial : InitialMemory} {profile : MachineProfile}
    {thread : ThreadCoord (geometry p)} {O : Oracle} {index : Nat}
    {counter tripCount : BitVec 32} {producer : Bool} {entry : MachineState}
    (snapshot : IterationSnapshot p initial profile thread O index counter tripCount producer entry)
    (pc : entry.pc = 24) :
    wgmmaControlEvents snapshot.final.events = wgmmaControlEvents entry.events ++
      [matrixCollectiveEvent p thread snapshot.computed.issued.instruction 0,
       matrixCollectiveEvent p thread snapshot.computed.issued.instruction 1] := by
  have same : snapshot.final.events = snapshot.refilled.events := by
    cases flag : loopFlag counter tripCount <;>
      simp [IterationSnapshot.final,loopBackedge,loopCompare,loopIncrement,flag,
        MachineState.advance,MachineState.write]
  rw [same,RefillData.collective_projection snapshot.refillData,collective_compute_projection snapshot.computed pc]

theorem selected_iteration_commit_clock
    {p : Params} {initial : InitialMemory} {profile : MachineProfile}
    {thread : ThreadCoord (geometry p)} {O : Oracle} {index : Nat}
    {counter tripCount : BitVec 32} {producer : Bool} {entry : MachineState}
    (snapshot : IterationSnapshot p initial profile thread O index counter tripCount producer entry)
    (single : snapshot.computed.steps = 19) (admission : checkFoundationProgram program = .ok ()) :
    snapshot.computed.issued.instruction = index+17 := by
  have polls : snapshot.computed.polls = 2 := by unfold ComputeSnapshot.steps at single; omega
  have computedRunning : snapshot.computed.final.status = .running :=
    snapshot.refillData.source_status.symm.trans snapshot.refillRunning
  have issuedRunning : snapshot.computed.issued.status = .running :=
    (multiply_controls_frame p thread snapshot.computed.issued).2.1.symm.trans computedRunning
  have clock := MachineState.run_instruction_of_running program (geometry p) thread profile
    (memory p initial) O admission (index+8+snapshot.computed.polls+5+1) (by
      change (runState p profile initial thread O _).status = .running
      rw [snapshot.computeRun.issuedRun]
      exact issuedRunning)
  change (runState p profile initial thread O _).instruction = _ at clock
  rw [snapshot.computeRun.issuedRun,polls] at clock
  omega

#print axioms collective_iteration_projection
#print axioms selected_iteration_commit_clock
end HopperMatmulParam.Witness
