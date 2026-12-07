import Kernels.HopperMatmulParam.SourceThreadClockProof
import Kernels.HopperMatmulParam.SourceWgmmaLookupProof
namespace HopperMatmulParam
open PTX.Model
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768

/-- An actual WGMMA issue is attached to its actual joint source-log
iteration and CTA clock. Its tile number cannot be chosen from parity. -/
theorem source_thread_issue_iteration
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (e : ObservedExecution (kernel p profile initial)) (w : ConsistencyWitness)
    (complete : e.execution.Complete)
    (thread : ThreadCoord (geometry p))
    (source : SourceThreadInventory p profile initial e thread)
    (operation : Nat) (point : ProgramPoint) (n : WgmmaN) (record : WgmmaIssueRecord n)
    (found : (w.graph e).wgmmaIssue? operation=some (point,⟨n,record⟩))
    (emitter : point.thread=(geometry p).threadId thread) :
    ∃ counter clock,(counter,clock)∈source.log ∧ counter.toNat < p.slices.toNat ∧
      point=sourceComputePoint p thread (counter,clock-3) ∧ point.instruction+3=clock := by
  have member:=graph_wgmma_point_in_given_source_thread p profile initial a b pre e w
    complete thread operation point n record found emitter
  rw [source.wgmma] at member
  obtain ⟨iteration,inLog,equal⟩:=List.mem_map.mp member
  have positive : 0 < p.slices.toNat := by have lower:=pre.atLeastTwoSlices;omega
  have bound:=source.trace.member_counter_bound (by simpa using positive) iteration inLog
  have actual:=SourceMapControlIteration.to_source_control p initial profile thread
    (e.execution.oracle thread) p.slices (producerFlag p thread) iteration (source.actual _ inLog)
  obtain ⟨start,entry,snapshot,pc,running,clock⟩:=actual
  have relation:=snapshot.wgmma_cta_clock
  refine ⟨iteration.1,iteration.2,inLog,bound,equal.symm,?_⟩
  rw [←equal]
  change (iteration.2-3)+3=iteration.2
  omega

#print axioms source_thread_issue_iteration
end HopperMatmulParam
