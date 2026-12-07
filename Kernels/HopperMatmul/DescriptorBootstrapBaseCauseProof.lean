import Kernels.HopperMatmul.DescriptorBootstrapCauseReductionProof
import Common.PTX.ProxyBasePathRules
namespace HopperMatmul.DescriptorBootstrap
open PTX.Model
set_option maxRecDepth 32768
set_option maxHeartbeats 8000000

private theorem base_transitive (g : ExecutionGraph SymbolicByte)
    (barriers : BarrierMatching) (mbarriers : MBarrierMatching) :
    Rel.Transitive (g.wgmmaAwareBaseCausality barriers mbarriers):=by
  intro x y z first last
  exact Rel.tc_trans first last
private theorem completion_base (g : ExecutionGraph SymbolicByte)
    (barriers : BarrierMatching) (mbarriers : MBarrierMatching) :
    Rel.Subset g.completionSW (g.wgmmaAwareBaseCausality barriers mbarriers):=by
  intro x y edge
  apply g.copy_aware_base_subset_wgmma_base barriers mbarriers
  exact Rel.TC.edge (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr edge)))))

/-- Exhaustive remaining forward obligations: either a real transitive base
path,or TMA's actual scoped acquiring completion and its wait-to-WGMMA path.
This does not assume either alternative exists or is absent. -/
theorem AccessPair.forward_cause_requires_base_or_bulk {g : ExecutionGraph SymbolicByte} (pair : AccessPair g)
    (barriers : BarrierMatching) (mbarriers : MBarrierMatching) (byte : PhysicalByte)
    (cause : g.wgmmaAwareCause barriers mbarriers byte pair.writeId pair.readId) :
    g.wgmmaAwareBaseCausality barriers mbarriers pair.writeId pair.readId ∨
      g.bulkCompletionCause mbarriers (g.wgmmaAwareBaseCausality barriers mbarriers) byte pair.writeId pair.readId ∨
      g.bulkToWgmmaCause mbarriers (g.wgmmaAwareBaseCausality barriers mbarriers) byte pair.writeId pair.readId:=by
  rcases (pair.forward_cause_cases barriers mbarriers byte).mp cause with path | bulk
  · exact Or.inl (g.proxyPreservedBaseFor_base_of_not_generic _ (base_transitive g barriers mbarriers)
      (completion_base g barriers mbarriers) byte _ _ pair.write_not_generic path)
  · exact Or.inr bulk

theorem AccessPair.reverse_cause_requires_base {g : ExecutionGraph SymbolicByte} (pair : AccessPair g)
    (barriers : BarrierMatching) (mbarriers : MBarrierMatching) (byte : PhysicalByte)
    (identities : g.AsyncIdentityRules) (operation : Nat) (readOf : g.wgmmaReadOf operation pair.readId)
    (cause : g.wgmmaAwareCause barriers mbarriers byte pair.readId pair.writeId) :
    g.wgmmaAwareBaseCausality barriers mbarriers pair.readId pair.writeId:=by
  exact g.proxyPreservedBaseFor_base_of_not_generic _ (base_transitive g barriers mbarriers)
    (completion_base g barriers mbarriers) byte _ _ pair.read_not_generic
    ((pair.reverse_cause_cases barriers mbarriers byte identities operation readOf).mp cause)
#print axioms AccessPair.forward_cause_requires_base_or_bulk
#print axioms AccessPair.reverse_cause_requires_base
end HopperMatmul.DescriptorBootstrap
