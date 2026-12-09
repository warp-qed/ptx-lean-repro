import Common.Proof.Relations.CausalityOrderingEvidence
import Common.Proof.Execution.Collectives.WgmmaGenerationRules
import Kernels.HopperMatmulParam.GeometryProof

namespace HopperMatmulParam
open PTX.Model
set_option maxHeartbeats 4000000

/-- Every actual generation is present in every one of this kernel's 128
threads. Full-CTA exited-thread exemptions are not used for this conclusion. -/
theorem graph_wgmma_generation_presence_uniform
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (e : ObservedExecution (kernel p profile initial)) (w : ConsistencyWitness)
    (constraints : CausalityOrderingEvidence e w)
    (first second : ThreadCoord (geometry p)) (generation : Nat) :
    (w.graph e).wgmmaGenerationPresent w.wgmma ((geometry p).threadId first) generation ↔
      (w.graph e).wgmmaGenerationPresent w.wgmma ((geometry p).threadId second) generation :=
  constraints.wgmmaGroups.generation_presence_iff (w.graph e) (geometry p) w.wgmma
    ((geometry p).threadId first) ((geometry p).threadId second)
    (all_same_warpgroup p first second) generation

theorem graph_wgmma_issue_has_actual_participant
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (e : ObservedExecution (kernel p profile initial)) (w : ConsistencyWitness)
    (constraints : CausalityOrderingEvidence e w) (thread target : ThreadCoord (geometry p))
    (id : Nat) (point : ProgramPoint) (n : WgmmaN) (record : WgmmaIssueRecord n)
    (found : (w.graph e).wgmmaIssue? id=some (point,⟨n,record⟩))
    (emitter : point.thread=(geometry p).threadId thread) :
    ∃ (other : Nat) (otherPoint : ProgramPoint) (otherRecord : WgmmaIssueRecord n),
      (w.graph e).wgmmaIssue? other=some (otherPoint,⟨n,otherRecord⟩) ∧
      otherPoint.thread=(geometry p).threadId target ∧
      w.wgmma.generation other=w.wgmma.generation id := by
  have same : sameWarpgroup ((geometry p).threadId target) point.thread := by
    rw [emitter]
    exact all_same_warpgroup p target thread
  exact (constraints.wgmmaGroups.same_generation_in_thread (w.graph e) (geometry p) w.wgmma
    id point n record found ((geometry p).threadId target) same).2

#print axioms graph_wgmma_generation_presence_uniform
#print axioms graph_wgmma_issue_has_actual_participant
end HopperMatmulParam
