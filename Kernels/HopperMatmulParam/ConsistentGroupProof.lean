import Kernels.HopperMatmulParam.LoopArithmeticProof
import Common.Proof.Execution.Collectives.WgmmaRecordRules
import Common.Proof.Execution.Collectives.WgmmaExecutionRules
namespace HopperMatmulParam
open PTX.Model
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768

/-- Unified Consistent supplies an actual matched warpgroup for this exact
source-level issue record. The numerical conclusion retains the original
computed synchronization guard; no expected-value assumption is added. -/
theorem consistent_compute_group (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (e : ObservedExecution (kernel p profile initial)) (consistent : Consistent e)
    (complete : e.execution.Complete) (thread : ThreadCoord (geometry p)) (index : Nat)
    (counter : BitVec 32) (entry : MachineState)
    (snapshot : ComputeSnapshot p initial thread (e.execution.oracle thread) counter entry)
    (run : ComputeRun profile thread (e.execution.oracle thread) index snapshot)
    (finishedPC : snapshot.final.pc=43) (finishedRunning : snapshot.final.status=.running) :
    ∃ (w : ConsistencyWitness) (operation : Nat) (group : WgmmaGroup multiplySpec.n),
      CandidateConstraints e w ∧
      (w.graph e).wgmmaIssue? operation=some
        (⟨(geometry p).threadId thread,(descriptorPrefix counter snapshot.waited 5).instruction,0,0⟩,
          ⟨multiplySpec.n,snapshot.data.record (descriptorPrefix counter snapshot.waited 5)⟩) ∧
      (w.graph e).validWgmmaGroup w.wgmma operation
        ⟨(geometry p).threadId thread,(descriptorPrefix counter snapshot.waited 5).instruction,0,0⟩
        (snapshot.data.record (descriptorPrefix counter snapshot.waited 5)) group ∧
      (∀ lane,(group.point lane).thread∈(geometry p).threads) ∧
      ((w.graph e).wgmmaGroupSynchronized e.execution (w.cause e) group →
        ∀ element : Fin 4,snapshot.issued.registers (30+element.val)=some
          (.real .f32 (wgmma64Expected group.record (wgmmaThreadLane ((geometry p).threadId thread)) element))) := by
  let input:=descriptorPrefix counter snapshot.waited 5
  have dataFrame:=multiply_data_frame p thread input snapshot.data
  have issuedPC : snapshot.issued.pc=input.pc+1 := by
    rw [snapshot.valid.nextState];exact dataFrame.1
  have controlsFrame:=multiply_controls_frame p thread snapshot.issued
  have finalPC : snapshot.final.pc=snapshot.issued.pc+3 := controlsFrame.1
  have inputPC : input.pc=39 := by omega
  have issuedStatus : snapshot.issued.status=input.status := by
    rw [snapshot.valid.nextState];exact dataFrame.2.1
  have finalStatus : snapshot.final.status=snapshot.issued.status := controlsFrame.2.1
  have inputRunning : input.status=.running := by
    rw [←issuedStatus,←finalStatus];exact finishedRunning
  have evaluation:=MachineState.evalWgmma_of_data input snapshot.issued (geometry p) thread
    (memory p initial) (e.execution.oracle thread) multiplySpec snapshot.data snapshot.valid
  obtain ⟨w,actual,operation,group,constraints,actualValid,event,matched,launched,result⟩:=
    MachineState.consistent_completed_run_wgmma_group e consistent complete thread
      (index+8+snapshot.polls+5) input snapshot.issued multiplySpec run.inputRun inputRunning
      (by change program[input.pc]?=_;rw [inputPC];exact multiply_source) evaluation
  have sameRecord:=MachineState.WgmmaData.record_unique snapshot.data actual input snapshot.issued
    (geometry p) thread (memory p initial) (e.execution.oracle thread) snapshot.valid actualValid
  rw [←sameRecord] at event matched
  refine ⟨w,operation,group,constraints,event,matched,launched,?_⟩
  intro safe element
  simpa only [kernel,multiply_destination] using result safe element

#print axioms consistent_compute_group
end HopperMatmulParam
