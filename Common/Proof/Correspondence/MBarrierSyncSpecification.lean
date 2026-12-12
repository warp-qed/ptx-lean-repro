import Common.Proof.Correspondence.MemoryStrengthSpecification
import Common.PTX.MemoryModel.Protocols.BulkCompletion

namespace PTX.Model.MBarrierSyncSpecification
universe u
variable {Byte : Type u}

/-- Release-capable object updates from the represented ISA forms. This
uses actual operation/semantics fields rather than hasRelease. -/
def Release (record : MBarrierRecord) : Prop :=
  record.semantics=.release ∧
    match record.operation with
    | .update (.arrive ..) _ | .update (.completeTx _) _ => True
    | _ => False

/-- A failed or relaxed wait supplies no acquire. Token/parity/report and
lifetime validity remain obligations of the existing object protocol. -/
def Acquire (record : MBarrierRecord) : Prop :=
  ∃ wait,record.operation=.wait wait ∧ wait.success=true ∧ record.semantics=.acquire

/-- Explicit mutual membership, including program order as in §8.7.
Object and phase identity are separate, mandatory synchronization guards. -/
def ScopeCompatible (po : Rel Nat) (first last : Nat) (left right : Event Byte)
    (source target : MBarrierRecord) : Prop :=
  po first last ∨ po last first ∨
    (ISAScopeContains source.scope left.origin.participant right.origin.participant ∧
      ISAScopeContains target.scope right.origin.participant left.origin.participant)

def ScopedPair (graph : ExecutionGraph Byte) (first last : Nat)
    (source target : MBarrierRecord) : Prop :=
  ∃ left right,graph.event? first=some left ∧ graph.event? last=some right ∧
    left.kind=.mbarrier source ∧ right.kind=.mbarrier target ∧
      ScopeCompatible graph.po first last left right source target

/-- Same original object histories, epochs and primary/report observation.
Only release/acquire and scope guards are independently expanded here;
this is not a new lifecycle or an alternative consistency predicate. -/
def PhaseSynchronization (graph : ExecutionGraph Byte) (matching : MBarrierMatching)
    (arrival waitId : Nat) : Prop :=
  ∃ object ai wi source target wait state,
    ExecutionGraph.mbarrierPosition matching object ai arrival ∧
    ExecutionGraph.mbarrierPosition matching object wi waitId ∧ ai<wi ∧
    graph.mbarrier? arrival=some source ∧ graph.mbarrier? waitId=some target ∧
    Release source ∧ target.operation=.wait wait ∧ wait.success=true ∧ target.semantics=.acquire ∧
    (matching.state object ai).active=some state ∧
    (matching.state object ai).epoch=(matching.state object wi).epoch ∧
    (matching.state object wi).waitObservesPrimary state.primary (matching.selectedPhase waitId) wait ∧
    ScopedPair graph arrival waitId source target

/-- Completion uses the real copy/complete-tx link and the actual waiting
object record; no ordinary issue-to-complete base edge is added. -/
def CompletionScope (graph : ExecutionGraph Byte) (issue waitId : Nat) : Prop :=
  ∃ complete source target,graph.bulkCompleteTxOf issue complete ∧
    graph.mbarrier? complete=some source ∧ graph.mbarrier? waitId=some target ∧
    ScopedPair graph complete waitId source target

end PTX.Model.MBarrierSyncSpecification
