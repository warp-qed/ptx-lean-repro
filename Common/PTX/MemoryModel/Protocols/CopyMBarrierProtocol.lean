import Common.PTX.MemoryModel.Protocols.BulkCompletion

namespace PTX.Model
universe u
namespace ExecutionGraph
variable {Byte : Type u}

def copyMBarrierArrivalOf (g : ExecutionGraph Byte) (issue arrival : Nat) : Prop :=
  ∃ point record address increment control,
    g.asyncIssue? issue = some (point, record) ∧
    record.completion = .copyMBarrier address increment ∧
    g.asyncEffectOf issue arrival ∧ g.mbarrier? arrival = some control ∧
    control.address = address ∧
    control.operation = .update (.arrive 1 false 0 false) none ∧
    control.semantics = .relaxed ∧ control.scope = .cta

def copyMBarrierReserveOf (g : ExecutionGraph Byte) (issue reserve : Nat) : Prop :=
  ∃ point record address event reservePoint control,
    g.asyncIssue? issue = some (point, record) ∧
    record.completion = .copyMBarrier address true ∧
    g.event? reserve = some event ∧ event.origin = .program reservePoint ∧
    reservePoint.thread = point.thread ∧ reservePoint.instruction = point.instruction ∧
    event.kind = .mbarrier control ∧ control.address = address ∧
    control.operation = .update (.expectArrival 1) none ∧
    control.semantics = .relaxed ∧ control.scope = .cta

/-- This protocol validates the internal reservation/arrival pair only.
The same MBarrierProtocol used by ordinary mbarrier instructions checks all
updates, including these two operations. Reservation affects pending only;
it does not change the expected count used by the next primary phase. -/
structure CopyMBarrierProtocol (g : ExecutionGraph Byte)
    (matching : MBarrierMatching) : Prop where
  arrival : ∀ issue point record address increment,
    g.asyncIssue? issue = some (point, record) →
    record.completion = .copyMBarrier address increment →
    ∃ arrival, g.copyMBarrierArrivalOf issue arrival
  uniqueArrival : ∀ issue a b,
    g.copyMBarrierArrivalOf issue a → g.copyMBarrierArrivalOf issue b → a = b
  reserve : ∀ issue point record address,
    g.asyncIssue? issue = some (point, record) →
    record.completion = .copyMBarrier address true →
    ∃ reserve, g.copyMBarrierReserveOf issue reserve
  uniqueReserve : ∀ issue a b,
    g.copyMBarrierReserveOf issue a → g.copyMBarrierReserveOf issue b → a = b
  reservationBeforeArrival : ∀ issue reserve arrival,
    g.copyMBarrierReserveOf issue reserve → g.copyMBarrierArrivalOf issue arrival →
    ∃ object ri ai state,
      mbarrierPosition matching object ri reserve ∧
      mbarrierPosition matching object ai arrival ∧ ri < ai ∧
      (matching.state object ri).active = some state ∧
      (matching.state object ri).epoch = (matching.state object ai).epoch ∧
      (matching.state object ai).active.map MBarrierCounts.primary = some state.primary
  arrivalProvenance : ∀ id event control count drop tx noComplete token,
    g.event? id = some event → event.origin.asyncIdentity?.isSome →
    event.kind = .mbarrier control →
    control.operation = .update (.arrive count drop tx noComplete) token →
    ∃ issue, g.copyMBarrierArrivalOf issue id
  reserveProvenance : ∀ id control count,
    g.mbarrier? id = some control →
    control.operation = .update (.expectArrival count) none →
    ∃ issue, g.copyMBarrierReserveOf issue id

/-- Every prior ordinary cp.async of the issuer is tracked, including already
committed or completed copies. Other threads and other families are excluded. -/
def copyMBarrierTracks (g : ExecutionGraph Byte)
    (copyIssue arrivalIssue arrival : Nat) : Prop :=
  ∃ point record,
    g.asyncIssue? copyIssue = some (point, record) ∧
    record.completion = .group .copy ∧ g.po copyIssue arrivalIssue ∧
    g.copyMBarrierArrivalOf arrivalIssue arrival

def observesCopyMBarrier (g : ExecutionGraph Byte) (matching : MBarrierMatching)
    (arrival waitId : Nat) : Prop :=
  ∃ object ai wi control waitRecord wait state,
    mbarrierPosition matching object ai arrival ∧
    mbarrierPosition matching object wi waitId ∧ ai < wi ∧
    g.mbarrier? arrival = some control ∧
    g.mbarrier? waitId = some waitRecord ∧ waitRecord.operation = .wait wait ∧
    wait.success = true ∧
    (matching.state object ai).active = some state ∧
    (matching.state object ai).epoch = (matching.state object wi).epoch ∧
    (matching.state object wi).waitObservesPrimary state.primary
      (matching.selectedPhase waitId) wait

/-- Visibility of tracked copy data is instruction-specific and nontransitive.
In particular, it does not publish unrelated ordinary memory accesses before
the cp.async.mbarrier.arrive issue. -/
def copyMBarrierAcquiringCompletion (g : ExecutionGraph Byte)
    (matching : MBarrierMatching) (effect waitId : Nat) : Prop :=
  ∃ copyIssue arrivalIssue arrival record,
    g.asyncEffectOf copyIssue effect ∧ (g.memory? effect).isSome ∧
    g.copyMBarrierTracks copyIssue arrivalIssue arrival ∧
    g.observesCopyMBarrier matching arrival waitId ∧
    g.mbarrier? waitId = some record ∧ record.hasAcquire = true

def copyMBarrierCause (g : ExecutionGraph Byte) (matching : MBarrierMatching)
    (base : Rel Nat) (b : PhysicalByte) (effect destination : Nat) : Prop :=
  ∃ waitId ax ay,
    g.copyMBarrierAcquiringCompletion matching effect waitId ∧
    g.accessesAddress effect ax b ∧ g.accessesAddress destination ay b ∧
    g.memoryProxy effect .generic ∧ g.memoryProxy destination .generic ∧
    g.genericProxyLeg base waitId destination ax ay

theorem copy_mbarrier_tracks_only_earlier_copy (g : ExecutionGraph Byte)
    (copyIssue arrivalIssue arrival : Nat)
    (h : g.copyMBarrierTracks copyIssue arrivalIssue arrival) :
    g.po copyIssue arrivalIssue := by
  obtain ⟨_, _, _, _, hpo, _⟩ := h
  exact hpo

theorem copy_mbarrier_needs_acquiring_wait (g : ExecutionGraph Byte)
    (matching : MBarrierMatching) (effect waitId : Nat)
    (h : g.copyMBarrierAcquiringCompletion matching effect waitId) :
    ∃ record, g.mbarrier? waitId = some record ∧ record.hasAcquire = true := by
  obtain ⟨_, _, _, record, _, _, _, _, hr, ha⟩ := h
  exact ⟨record, hr, ha⟩

end ExecutionGraph
end PTX.Model
