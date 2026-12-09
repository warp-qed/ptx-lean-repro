import Kernels.HopperMatmulParam.AccumulatorUseProof
import Common.Proof.Execution.Collectives.WgmmaRecordExecutionRules
namespace HopperMatmulParam
open PTX.Model
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768

theorem ComputeSnapshot.input_control {p : Params} {initial : InitialMemory} {thread : ThreadCoord (geometry p)} {O : Oracle}
    {counter : BitVec 32} {entry : MachineState}
    (snapshot : ComputeSnapshot p initial thread O counter entry) (pc : entry.pc=24) :
    (descriptorPrefix counter snapshot.waited 5).pc=39 ∧
    (descriptorPrefix counter snapshot.waited 5).status=entry.status := by
  have stageFrame:=stage_frame counter entry 8 (by decide)
  obtain ⟨waitPC,waitStatus⟩:=snapshot.trace.control (by rw [stageFrame.1,pc])
  have descriptorFrame:=descriptor_frame counter snapshot.waited 5 (by decide)
  exact ⟨descriptorFrame.1.trans (by rw [waitPC]),
    descriptorFrame.2.1.trans (waitStatus.trans stageFrame.2.1)⟩

/-- Same fixed joint witness for all subsequent uses; neither rf/co nor
construct matching may be chosen independently for different iterations. -/
theorem compute_group_with_witness (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (e : ObservedExecution (kernel p profile initial)) (w : ConsistencyWitness)
    (constraints : CandidateConstraints e w) (admitted : KernelAdmitted (kernel p profile initial))
    (complete : e.execution.Complete) (thread : ThreadCoord (geometry p)) (index : Nat)
    (counter : BitVec 32) (entry : MachineState)
    (snapshot : ComputeSnapshot p initial thread (e.execution.oracle thread) counter entry)
    (run : ComputeRun profile thread (e.execution.oracle thread) index snapshot)
    (pc : entry.pc=24) (running : entry.status=.running) :
    ∃ (operation : Nat) (group : WgmmaGroup multiplySpec.n),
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
  obtain ⟨inputPC,inputStatus⟩:=snapshot.input_control pc
  obtain ⟨operation,group,event,matched,launched,result⟩:=
    MachineState.constraints_completed_run_wgmma_group e w constraints admitted complete thread
      (index+8+snapshot.polls+5) (descriptorPrefix counter snapshot.waited 5) snapshot.issued
      multiplySpec snapshot.data run.inputRun (inputStatus.trans running)
      (by change program[(descriptorPrefix counter snapshot.waited 5).pc]?=_
          rw [inputPC];exact multiply_source) snapshot.valid
  refine ⟨operation,group,event,matched,launched,?_⟩
  intro safe element
  simpa only [kernel,multiply_destination] using result safe element

#print axioms ComputeSnapshot.input_control
#print axioms compute_group_with_witness
end HopperMatmulParam
