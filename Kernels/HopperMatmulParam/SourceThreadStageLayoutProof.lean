import Kernels.HopperMatmulParam.SourceThreadIssueProof
import Kernels.HopperMatmulParam.ComputeObservedIssueProof
namespace HopperMatmulParam
open PTX.Model
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768

/-- The actual operation record uses the descriptors for this very source
counter. Clock/record equality follows from real execution and program-point
uniqueness; an arbitrary stage with the same parity is not assumed. -/
theorem source_thread_operation_stage_layout
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (e : ObservedExecution (kernel p profile initial)) (w : ConsistencyWitness)
    (constraints : CandidateConstraints e w)
    (admitted : KernelAdmitted (kernel p profile initial)) (complete : e.execution.Complete)
    (thread : ThreadCoord (geometry p))
    (source : SourceThreadInventory p profile initial e thread)
    (counter : BitVec 32) (clock : Nat) (member : (counter,clock)∈source.log)
    (operation : Nat)
    (operationPoint : (w.graph e).programPoint operation=
      some ⟨(geometry p).threadId thread,clock-3,0,0⟩) :
    ∃ actual : WgmmaIssueRecord multiplySpec.n,
      (w.graph e).wgmmaIssue? operation=some
        (⟨(geometry p).threadId thread,clock-3,0,0⟩,⟨multiplySpec.n,actual⟩) ∧
      actual.aStorage=.shared (tileDescriptor (aBufferStart (stageIndex counter))) false ∧
      actual.bDescriptor=tileDescriptor (bBufferStart (stageIndex counter)) ∧
      actual.format=.f16 ∧ actual.transposeB=false := by
  have control:=SourceMapControlIteration.to_source_control p initial profile thread
    (e.execution.oracle thread) p.slices (producerFlag p thread) (counter,clock) (source.actual _ member)
  obtain ⟨start,entry,snapshot,pc,running,cta⟩:=control
  have relation:=snapshot.wgmma_cta_clock
  dsimp only [Prod.fst,Prod.snd] at relation cta
  have actualClock : (descriptorPrefix counter snapshot.computed.waited 5).instruction=clock-3 := by omega
  obtain ⟨actualOperation,actualHere⟩:=compute_actual_issue_graph p profile initial e w admitted complete
    thread start counter entry snapshot.computed snapshot.computeRun pc running
  have eventHere:=(w.graph e).event_of_wgmma_issue actualOperation
    ⟨(geometry p).threadId thread,(descriptorPrefix counter snapshot.computed.waited 5).instruction,0,0⟩
      multiplySpec.n (snapshot.computed.data.record (descriptorPrefix counter snapshot.computed.waited 5)) actualHere
  have actualPoint:=(w.graph e).program_point_of_event actualOperation _ _
    eventHere (show (EventOrigin.program
      ⟨(geometry p).threadId thread,(descriptorPrefix counter snapshot.computed.waited 5).instruction,0,0⟩)=
        .program ⟨(geometry p).threadId thread,(descriptorPrefix counter snapshot.computed.waited 5).instruction,0,0⟩ from rfl)
  rw [actualClock] at actualPoint actualHere
  have same:=constraints.programPoints operation actualOperation
    ⟨(geometry p).threadId thread,clock-3,0,0⟩ operationPoint actualPoint
  rw [←same] at actualHere
  obtain ⟨aLayout,bLayout,format,transpose,accumulate⟩:=snapshot.computed.record_layout
  exact ⟨_,actualHere,aLayout,bLayout,format,transpose⟩

#print axioms source_thread_operation_stage_layout
end HopperMatmulParam
