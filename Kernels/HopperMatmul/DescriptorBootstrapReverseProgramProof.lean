import Kernels.HopperMatmul.DescriptorBootstrapReverseIssueProof
import Kernels.HopperMatmul.NoStrongWriteProof
import Common.PTX.AsyncIssueIncomingRules
namespace HopperMatmul.DescriptorBootstrap
open PTX.Model
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768

/-- Further invert the SAME proposed reverse path: it must reach an earlier
program instruction of the actual producer before entering the copy issue.
The weak-write premise is proved from the whole actual source, not assumed
in Pre or Consistent. This reduction alone does not exclude that prefix. -/
theorem AccessPair.reverse_path_requires_earlier_producer
    {profile : MachineProfile} {initial : InitialMemory}
    {e : ObservedExecution (kernel params profile initial)} {w : ConsistencyWitness}
    (pair : AccessPair (w.graph e)) (copy : A1CompletionEvidence e w)
    (complete : e.execution.Complete) (constraints : CandidateConstraints e w)
    (owned : (w.graph e).asyncEffectOf copy.issue pair.writeId)
    (path : (w.graph e).wgmmaAwareBaseCausality w.barriers w.mbarriers pair.readId pair.writeId) :
    ∃ (previous : Nat) (point : ProgramPoint),
      (w.graph e).wgmmaAwareBaseCausality w.barriers w.mbarriers pair.readId previous ∧
      (w.graph e).po previous copy.issue ∧ (w.graph e).programPoint previous=some point ∧
      point.thread=(geometry params).threadId (coord params 0) ∧
      point.instruction<copy.state.instruction:=by
  have toIssue:=pair.reverse_base_requires_own_issue copy owned constraints path
  have found:=(w.graph e).event_of_async_issue copy.issue _ _ copy.issueHere
  obtain ⟨previous,prefixPath,before⟩:=(w.graph e).program_issue_base_has_program_predecessor constraints.scStructure
    (graph_no_strong_write params profile initial e complete w) w.barriers w.mbarriers copy.issue _ _ found pair.readId toIssue
  have noPo:=(w.graph e).async_not_in_po pair.readId _
    ((geometry params).threadId (coord params 8)) pair.readInstruction 0 8 pair.readHere rfl
  have prefixBase : (w.graph e).wgmmaAwareBaseCausality w.barriers w.mbarriers pair.readId previous:=by
    rcases prefixPath with equal | prefixBase
    · subst previous
      exact False.elim (noPo.1 copy.issue before)
    · exact prefixBase
  obtain ⟨point,last,pointHere,lastHere,threadEq,order⟩:=before
  have lastEq:=Option.some.inj (lastHere.symm.trans ((w.graph e).async_issue_program_point copy.issue _ _ copy.issueHere))
  subst last
  have clock : point.instruction<copy.state.instruction:=by
    rcases order with earlier | ⟨sameClock,phase⟩
    · exact earlier
    · change point.phase<0 at phase
      omega
  exact ⟨previous,point,prefixBase,⟨point,_,pointHere,lastHere,threadEq,order⟩,pointHere,threadEq,clock⟩

#print axioms AccessPair.reverse_path_requires_earlier_producer
end HopperMatmul.DescriptorBootstrap
