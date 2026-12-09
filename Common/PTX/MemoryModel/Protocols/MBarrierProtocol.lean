import Common.PTX.MemoryModel.Protocols.MBarrierLife
import Common.PTX.MemoryModel.Relations.Ordering

namespace PTX.Model
universe u

/-- Serialization belongs only to atomic operations on each opaque mbarrier.
Ordinary memory events retain the PTX axiomatic execution graph. -/
structure MBarrierMatching where
  history : PhysicalByte → List Nat
  state : PhysicalByte → Nat → MBarrierLife
  selectedPhase : Nat → Nat

namespace ExecutionGraph
variable {Byte : Type u}

def mbarrier? (g : ExecutionGraph Byte) (id : Nat) : Option MBarrierRecord :=
  match g.event? id with
  | some event => match event.kind with
    | .mbarrier record => some record
    | _ => none
  | none => none

def mbarrierPosition (matching : MBarrierMatching)
    (object : PhysicalByte) (index id : Nat) : Prop :=
  (matching.history object)[index]? = some id

/-- This component checks lifecycle, count updates, primary/parity waits and
opaque token provenance. Async transfer-completion provenance, v1 report-on
updates and full synchronization/proxy assembly remain required components. -/
structure MBarrierProtocol (g : ExecutionGraph Byte) (matching : MBarrierMatching) : Prop where
  uniqueHistory : ∀ object, (matching.history object).Nodup
  covers : ∀ id record, g.mbarrier? id = some record →
    ∃ object index, g.layoutAt id record.address = some object ∧
      mbarrierPosition matching object index id
  entries : ∀ object index id, mbarrierPosition matching object index id →
    ∃ record, g.mbarrier? id = some record ∧
      g.layoutAt id record.address = some object ∧ record.qualifiersValid
  initial : ∀ object, matching.state object 0 = MBarrierLife.initial
  transition : ∀ object index id record,
    mbarrierPosition matching object index id → g.mbarrier? id = some record →
    (matching.state object index).apply (matching.selectedPhase id) record.operation =
      .ok (matching.state object (index+1))
  programOrder : ∀ object i j a b,
    mbarrierPosition matching object i a → mbarrierPosition matching object j b →
    g.po a b → i < j
  tokenOrigin : ∀ object index id record wait token,
    mbarrierPosition matching object index id → g.mbarrier? id = some record →
    record.operation = .wait wait → wait.target = .token token →
    ∃ arrivalIndex arrival arrivalRecord count drop tx noComplete state,
      arrivalIndex < index ∧ mbarrierPosition matching object arrivalIndex arrival ∧
      g.mbarrier? arrival = some arrivalRecord ∧
      arrivalRecord.operation = .update (.arrive count drop tx noComplete) (some token) ∧
      (matching.state object arrivalIndex).active = some state ∧
      (matching.state object arrivalIndex).epoch = (matching.state object index).epoch ∧
      matching.selectedPhase id = state.primary
  primaryReuseWait : ∀ object index id record count drop tx noComplete token state,
    mbarrierPosition matching object index id → g.mbarrier? id = some record →
    record.operation = .update (.arrive count drop tx noComplete) token →
    (matching.state object index).active = some state → 0 < state.primary →
    ∃ waitIndex waitId waitRecord wait waitState,
      waitIndex < index ∧ mbarrierPosition matching object waitIndex waitId ∧
      g.mbarrier? waitId = some waitRecord ∧ waitRecord.operation = .wait wait ∧
      wait.success = true ∧
      (matching.state object waitIndex).waitObservesPrimary
        (state.primary - 1) (matching.selectedPhase waitId) wait ∧
      (matching.state object waitIndex).active = some waitState ∧
      (matching.state object waitIndex).epoch = (matching.state object index).epoch

/-- Primary-only specialization retained for compatibility. The integrated
assembly uses mbarrierPhaseSW; instruction-specific proxy visibility remains
a separate nontransitive component. -/
def primaryMBarrierSW (g : ExecutionGraph Byte) (matching : MBarrierMatching)
    (arrival waitId : Nat) : Prop :=
  ∃ object ai wi ar wr wait state,
    mbarrierPosition matching object ai arrival ∧
    mbarrierPosition matching object wi waitId ∧ ai < wi ∧
    g.mbarrier? arrival = some ar ∧ g.mbarrier? waitId = some wr ∧
    ar.hasRelease = true ∧ wr.hasAcquire = true ∧
    wr.operation = .wait wait ∧ wait.phaseKind = .primary ∧
    (matching.state object ai).active = some state ∧
    (matching.state object ai).epoch = (matching.state object wi).epoch ∧
    state.primary = matching.selectedPhase waitId ∧ g.strong arrival waitId


/-- An acquiring wait synchronizes with releases in a primary phase that it
actually observes. A conditional-phase wait is not identified with a primary
phase merely by parity: the lifecycle's completed zero-report phase must
justify the correspondence. -/
def mbarrierPhaseSW (g : ExecutionGraph Byte) (matching : MBarrierMatching)
    (arrival waitId : Nat) : Prop :=
  ∃ object ai wi ar wr wait state,
    mbarrierPosition matching object ai arrival ∧
    mbarrierPosition matching object wi waitId ∧ ai < wi ∧
    g.mbarrier? arrival = some ar ∧ g.mbarrier? waitId = some wr ∧
    ar.hasRelease = true ∧ wr.hasAcquire = true ∧ wr.operation = .wait wait ∧
    (matching.state object ai).active = some state ∧
    (matching.state object ai).epoch = (matching.state object wi).epoch ∧
    (matching.state object wi).waitObservesPrimary state.primary
      (matching.selectedPhase waitId) wait ∧ g.strong arrival waitId

theorem primary_mbarrier_sw_into_phase_sw (g : ExecutionGraph Byte)
    (matching : MBarrierMatching) {arrival waitId : Nat}
    (h : g.primaryMBarrierSW matching arrival waitId) :
    g.mbarrierPhaseSW matching arrival waitId := by
  obtain ⟨object,ai,wi,ar,wr,wait,state,ha,hw,hlt,har,hwr,hrel,hacq,
    hop,hprimary,hstate,hepoch,hphase,hstrong⟩ := h
  exact ⟨object,ai,wi,ar,wr,wait,state,ha,hw,hlt,har,hwr,hrel,hacq,hop,
    hstate,hepoch,Or.inl ⟨hprimary,hphase.symm⟩,hstrong⟩

theorem mbarrier_phase_sw_requires_success (g : ExecutionGraph Byte)
    (matching : MBarrierMatching) {arrival waitId : Nat}
    (h : g.mbarrierPhaseSW matching arrival waitId) :
    ∃ record wait, g.mbarrier? waitId = some record ∧
      record.operation = .wait wait ∧ wait.success = true ∧ record.semantics = .acquire := by
  obtain ⟨_,_,_,_,record,wait,_,_,_,_,_,hr,_,hacq,hop,_⟩ := h
  have hs : wait.success = true ∧ record.semantics = .acquire := by
    simpa [MBarrierRecord.hasAcquire,hop] using hacq
  exact ⟨record,wait,hr,hop,hs⟩

theorem mbarrier_history_initialized (g : ExecutionGraph Byte)
    (matching : MBarrierMatching) (rules : g.MBarrierProtocol matching)
    (object : PhysicalByte) (id : Nat) (record : MBarrierRecord)
    (hpos : mbarrierPosition matching object 0 id)
    (hrecord : g.mbarrier? id = some record)
    (operation : MBarrierCountUpdate) (token : Option (BitVec 64))
    (hop : record.operation = .update operation token) : False := by
  have h := rules.transition object 0 id record hpos hrecord
  rw [rules.initial object, hop] at h
  have hf := MBarrierLife.uninitialized_update MBarrierLife.initial
    (matching.selectedPhase id) operation token rfl
  rw [hf] at h
  cases h

/-- The final assembly must instantiate this with its actual base-causality
relation, including all construct edges, rather than program order alone. -/
def mbarrierCausalityCompatible (matching : MBarrierMatching) (base : Rel Nat) : Prop :=
  ∀ object i j a b,
    mbarrierPosition matching object i a → mbarrierPosition matching object j b →
    base a b → i < j

theorem successful_primary_wait_has_completed_phase (g : ExecutionGraph Byte)
    (matching : MBarrierMatching) (rules : g.MBarrierProtocol matching)
    (object : PhysicalByte) (index id : Nat) (record : MBarrierRecord)
    (wait : MBarrierWaitRecord) (state : MBarrierCounts)
    (hpos : mbarrierPosition matching object index id)
    (hrecord : g.mbarrier? id = some record) (hop : record.operation = .wait wait)
    (hactive : (matching.state object index).active = some state)
    (hkind : wait.phaseKind = .primary) (hsuccess : wait.success = true) :
    matching.selectedPhase id + 1 = state.primary := by
  have ht := rules.transition object index id record hpos hrecord
  cases hc : (matching.state object index).checkWait state (matching.selectedPhase id) wait with
  | error reason =>
      simp [MBarrierLife.apply, hop, hactive, hc] at ht
  | ok resultUnit =>
      cases resultUnit
      exact MBarrierLife.successful_primary_wait_precedes_current
        (matching.state object index) state (matching.selectedPhase id) wait hkind hsuccess hc

end ExecutionGraph
end PTX.Model
