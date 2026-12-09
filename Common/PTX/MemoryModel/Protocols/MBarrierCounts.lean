import Common.PTX.Base.Address

namespace PTX.Model

inductive MBarrierLayout where
  | v0 | v1
  deriving DecidableEq, Repr

def MBarrierLayout.arrivalLimit : MBarrierLayout → Nat
  | .v0 => 2^20 - 1
  | .v1 => 2^9 - 1

def mbarrierTransactionLimit : Int := 2^20 - 1

/-- Count/phase algebra only. The graph protocol must still establish object
initialization, operation order, phase matching and successful wait witnesses.
No shared mutable GPU heap or SC ordering of ordinary memory is introduced. -/
structure MBarrierCounts where
  layout : MBarrierLayout
  primary : Nat
  conditional : Nat
  expected : Nat
  pending : Nat
  transactions : Int
  reportPredicate : Bool
  reportValue : BitVec 8
  deriving DecidableEq, Repr

def MBarrierCounts.valid (s : MBarrierCounts) : Prop :=
  0 < s.expected ∧ s.expected ≤ s.layout.arrivalLimit ∧
  s.pending ≤ s.layout.arrivalLimit ∧
  -mbarrierTransactionLimit ≤ s.transactions ∧
  s.transactions ≤ mbarrierTransactionLimit ∧
  s.conditional ≤ s.primary ∧
  (s.reportPredicate = false → s.reportValue = 0) ∧
  (s.layout = .v0 →
    s.reportPredicate = false ∧ s.reportValue = 0 ∧ s.conditional = s.primary)

instance (s : MBarrierCounts) : Decidable s.valid := by
  unfold MBarrierCounts.valid
  infer_instance

def MBarrierCounts.complete (s : MBarrierCounts) : Bool :=
  s.pending == 0 && s.transactions == 0

def MBarrierCounts.zeroReport (s : MBarrierCounts) : Bool :=
  !s.reportPredicate && s.reportValue == 0

def MBarrierCounts.advancePhase (s : MBarrierCounts) : MBarrierCounts :=
  { s with
    primary := s.primary + 1
    conditional := s.conditional +
      (if s.layout == .v0 || s.zeroReport then 1 else 0)
    pending := s.expected
    transactions := 0
    reportPredicate := false
    reportValue := 0 }

inductive MBarrierCountFault where
  | invalidCounts
  | arrivalUnderflow
  | dropLastArrival
  | transactionOperandOutOfRange
  | forbiddenCompletion
  deriving DecidableEq, Repr

/-- Qualifier legality and register/space handling belong to the instruction
layer. Here combined expect_tx+arrive is one update, with no intermediate
phase transition. -/
inductive MBarrierCountUpdate where
  | arrive (count : Nat) (drop : Bool) (expectTransactions : Nat) (noComplete : Bool)
  | expectTx (count : Nat)
  /-- Internal pending-count reservation of cp.async.mbarrier.arrive. -/
  | expectArrival (count : Nat)
  | completeTx (count : Nat)
  deriving DecidableEq, Repr

def MBarrierCounts.finish (s : MBarrierCounts) (noComplete : Bool) :
    Except MBarrierCountFault MBarrierCounts :=
  if !decide s.valid then .error .invalidCounts
  else if s.complete then
    if noComplete then .error .forbiddenCompletion
    else .ok s.advancePhase
  else .ok s

def MBarrierCounts.rawUpdate (s : MBarrierCounts) (operation : MBarrierCountUpdate) :
    Except MBarrierCountFault (MBarrierCounts × Bool) := do
  if !decide s.valid then throw .invalidCounts
  match operation with
  | .arrive count drop tx noComplete =>
      if count > s.pending then throw .arrivalUnderflow
      if drop && count ≥ s.expected then throw .dropLastArrival
      if (tx : Int) > mbarrierTransactionLimit then throw .transactionOperandOutOfRange
      let next := { s with
        expected := if drop then s.expected - count else s.expected
        pending := s.pending - count
        transactions := s.transactions + tx }
      return (next, noComplete)
  | .expectArrival count =>
      return ({ s with pending := s.pending + count }, false)
  | .expectTx count =>
      if (count : Int) > mbarrierTransactionLimit then throw .transactionOperandOutOfRange
      return ({ s with transactions := s.transactions + count }, false)
  | .completeTx count =>
      if (count : Int) > mbarrierTransactionLimit then throw .transactionOperandOutOfRange
      return ({ s with transactions := s.transactions - count }, false)

def MBarrierCounts.update (s : MBarrierCounts) (operation : MBarrierCountUpdate) :
    Except MBarrierCountFault MBarrierCounts := do
  let (next, noComplete) ← s.rawUpdate operation
  next.finish noComplete

def MBarrierCounts.initialize (layout : MBarrierLayout) (count : Nat) :
    Except MBarrierCountFault MBarrierCounts :=
  if 0 < count ∧ count ≤ layout.arrivalLimit then
    .ok ⟨layout, 0, 0, count, count, 0, false, 0⟩
  else .error .invalidCounts

theorem MBarrierCounts.complete_iff (s : MBarrierCounts) :
    s.complete = true ↔ s.pending = 0 ∧ s.transactions = 0 := by
  simp [complete]

theorem MBarrierCounts.advance_resets (s : MBarrierCounts) :
    s.advancePhase.primary = s.primary + 1 ∧
    s.advancePhase.pending = s.expected ∧
    s.advancePhase.transactions = 0 := by
  exact ⟨rfl, rfl, rfl⟩

/-- An arrival alone cannot complete a phase with outstanding transactions. -/
theorem MBarrierCounts.finish_with_transactions (s : MBarrierCounts)
    (hvalid : s.valid) (htx : s.transactions ≠ 0) (noComplete : Bool) :
    s.finish noComplete = .ok s := by
  have hcomplete : s.complete = false := by simp [complete, htx]
  simp [finish, hvalid, hcomplete]

theorem MBarrierCounts.advance_valid (s : MBarrierCounts) (h : s.valid) :
    s.advancePhase.valid := by
  obtain ⟨hpos, hbound, _, _, _, hphase, _, hv0⟩ := h
  refine ⟨hpos, hbound, hbound, by change -mbarrierTransactionLimit ≤ (0 : Int); decide,
    by change (0 : Int) ≤ mbarrierTransactionLimit; decide, ?_, ?_, ?_⟩
  · change s.conditional + (if s.layout == .v0 || s.zeroReport then 1 else 0) ≤
      s.primary + 1
    split <;> omega
  · intro _
    rfl
  · intro hlayout
    have hl : s.layout = .v0 := hlayout
    have heq := (hv0 hl).2.2
    simp [advancePhase, hl, heq]

/-- Completion before expect-tx can temporarily make the signed count negative.
The algebra must retain that state instead of truncating it to zero. -/
theorem MBarrierCounts.early_complete_tx_retains_negative :
    (MBarrierCounts.mk .v0 0 0 1 1 0 false 0).update (.completeTx 16) =
      .ok (MBarrierCounts.mk .v0 0 0 1 1 (-16) false 0) := by rfl

theorem MBarrierCounts.finish_valid (s result : MBarrierCounts)
    (noComplete : Bool) (h : s.finish noComplete = .ok result) : result.valid := by
  by_cases hv : s.valid
  · cases hc : s.complete
    · have heq : s = result := by simpa [finish, hv, hc] using h
      simpa only [← heq] using hv
    · cases noComplete
      · have heq : s.advancePhase = result :=
          by simpa [finish, hv, hc] using h
        simpa only [← heq] using s.advance_valid hv
      · simp [finish, hv, hc] at h
  · simp [finish, hv] at h

theorem MBarrierCounts.update_valid (s result : MBarrierCounts)
    (operation : MBarrierCountUpdate) (h : s.update operation = .ok result) :
    result.valid := by
  cases hr : s.rawUpdate operation with
  | error reason =>
      simp only [update, hr] at h
      change Except.error reason = Except.ok result at h
      cases h
  | ok pair =>
      obtain ⟨next, noComplete⟩ := pair
      simp only [update, hr] at h
      change next.finish noComplete = .ok result at h
      exact next.finish_valid result noComplete h

end PTX.Model
