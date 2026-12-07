import Kernels.HopperMatmulParam.SourceThreadIssueProof
import Kernels.HopperMatmulParam.ComputeSpecificRequiredWaitProof
namespace HopperMatmulParam
open PTX.Model
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768

/-- Every real input read of this source operation completes at its own real
following wait_group 0. It is linked to the joint CTA clock, not a schedule. -/
theorem source_thread_read_completion
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (e : ObservedExecution (kernel p profile initial)) (w : ConsistencyWitness)
    (constraints : CandidateConstraints e w)
    (admitted : KernelAdmitted (kernel p profile initial)) (complete : e.execution.Complete)
    (thread : ThreadCoord (geometry p))
    (source : SourceThreadInventory p profile initial e thread)
    (counter : BitVec 32) (clock : Nat) (member : (counter,clock)∈source.log)
    (operation : Nat) (point : ProgramPoint) (n : WgmmaN) (record : WgmmaIssueRecord n)
    (found : (w.graph e).wgmmaIssue? operation=some (point,⟨n,record⟩))
    (emitter : point.thread=(geometry p).threadId thread)
    (difference : point.instruction+3=clock)
    (read : Nat) (readOf : (w.graph e).wgmmaReadOf operation read) :
    ∃ waitId waitPoint,
      (w.graph e).asyncWait? waitId=some (waitPoint,⟨.wgmma,0,.full⟩) ∧
      waitPoint.thread=(geometry p).threadId thread ∧ waitPoint.instruction+1=clock ∧
      (w.graph e).groupCompletionOrder read waitId := by
  have actual:=SourceMapControlIteration.to_source_control p initial profile thread
    (e.execution.oracle thread) p.slices (producerFlag p thread) (counter,clock) (source.actual _ member)
  obtain ⟨start,entry,snapshot,pc,running,cta⟩:=actual
  have relation:=snapshot.wgmma_cta_clock
  dsimp only [Prod.fst,Prod.snd] at relation cta
  have clockEq : point.instruction=(descriptorPrefix counter snapshot.computed.waited 5).instruction := by omega
  obtain ⟨issue,memory,async,effect,memoryHere,kind,attributes⟩:=readOf
  obtain ⟨commit,waitId,commitHere,waitHere,required⟩:=
    compute_specific_required_wait_at_source_point p profile initial e w constraints.causalityOrderingEvidence
      admitted complete thread start counter entry snapshot.computed snapshot.computeRun pc running
        operation point n record emitter clockEq issue async found
  let waitPoint : ProgramPoint:=⟨(geometry p).threadId thread,snapshot.computed.issued.instruction+1,1,1⟩
  refine ⟨waitId,waitPoint,waitHere,rfl,?_,?_⟩
  · change (snapshot.computed.issued.instruction+1)+1=clock
    change snapshot.computed.issued.instruction+2=clock at cta
    omega
  · exact ⟨issue,waitPoint,⟨.wgmma,0,.full⟩,memory,required,effect,waitHere,memoryHere,Or.inl rfl⟩

#print axioms source_thread_read_completion
end HopperMatmulParam
