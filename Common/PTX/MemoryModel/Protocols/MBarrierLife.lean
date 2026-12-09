import Common.PTX.Syntax.MBarrierTypes
import Common.Functions

namespace PTX.Model

structure MBarrierLife where
  epoch : Nat
  active : Option MBarrierCounts
  reports : Nat → Option (Bool × BitVec 8)

def MBarrierLife.initial : MBarrierLife := ⟨0, none, fun _ => none⟩

inductive MBarrierLifeFault where
  | uninitialized | alreadyInitialized | counts (fault : MBarrierCountFault)
  | invalidWaitPhase | invalidWaitResult | invalidWaitReport
  deriving DecidableEq, Repr

/-- Selected natural phases are graph witnesses. Token-to-arrival matching is
checked separately; parity directly constrains the selected phase. -/
def MBarrierWaitRecord.targetParityValid (wait : MBarrierWaitRecord)
    (phase : Nat) : Bool :=
  match wait.target with
  | .token _ => true
  | .parity parity => parity.toNat % 2 == phase % 2

def MBarrierLife.checkWait (life : MBarrierLife) (state : MBarrierCounts)
    (phase : Nat) (wait : MBarrierWaitRecord) : Except MBarrierLifeFault Unit := do
  let current := match wait.phaseKind with
    | .primary => state.primary
    | .conditional => state.conditional
  if !wait.targetParityValid phase then throw .invalidWaitPhase
  if phase = current then
    if wait.success then throw .invalidWaitResult
    else return ()
  else if phase + 1 = current then
    if !wait.success then throw .invalidWaitResult
    if wait.phaseKind == .primary then
      if let some report := wait.report then
        if life.reports phase != some report then throw .invalidWaitReport
    else if wait.report.isSome then throw .invalidWaitReport
    return ()
  else throw .invalidWaitPhase

/-- Atomic object-control transition. This is local to one opaque mbarrier,
not a sequential interpretation of ordinary GPU memory. Invalidation starts a
new lifetime, so tokens from a previous initialization cannot be reused. -/
def MBarrierLife.apply (life : MBarrierLife) (phase : Nat)
    (operation : MBarrierOperation) : Except MBarrierLifeFault MBarrierLife := do
  match operation with
  | .initialize layout count =>
      match life.active with
      | some _ => throw .alreadyInitialized
      | none =>
          let state ← (MBarrierCounts.initialize layout count).mapError .counts
          return { life with active := some state, reports := fun _ => none }
  | .invalidate =>
      match life.active with
      | none => throw .uninitialized
      | some _ => return ⟨life.epoch + 1, none, fun _ => none⟩
  | .update operation _ =>
      match life.active with
      | none => throw .uninitialized
      | some state =>
          let next ← (state.update operation).mapError .counts
          let reports := if next.primary = state.primary + 1 then
            put life.reports state.primary (some (state.reportPredicate, state.reportValue))
            else life.reports
          return { life with active := some next, reports := reports }
  | .wait wait =>
      match life.active with
      | none => throw .uninitialized
      | some state =>
          life.checkWait state phase wait
          return life

theorem MBarrierLife.uninitialized_update (life : MBarrierLife)
    (phase : Nat) (operation : MBarrierCountUpdate) (token : Option (BitVec 64))
    (h : life.active = none) :
    life.apply phase (.update operation token) = .error .uninitialized := by
  simp [apply, h]
  rfl

theorem MBarrierLife.uninitialized_wait (life : MBarrierLife)
    (phase : Nat) (wait : MBarrierWaitRecord) (h : life.active = none) :
    life.apply phase (.wait wait) = .error .uninitialized := by
  simp [apply, h]
  rfl

theorem MBarrierLife.current_phase_cannot_succeed
    (life : MBarrierLife) (state : MBarrierCounts)
    (wait : MBarrierWaitRecord)
    (hphase : wait.phaseKind = .primary)
    (hparity : wait.targetParityValid state.primary = true)
    (hsuccess : wait.success = true) :
    life.checkWait state state.primary wait = .error .invalidWaitResult := by
  simp [checkWait, hphase, hparity, hsuccess]
  rfl

theorem MBarrierLife.invalidate_epoch (life : MBarrierLife)
    (state : MBarrierCounts) (phase : Nat) (h : life.active = some state) :
    life.apply phase .invalidate =
      .ok ⟨life.epoch + 1, none, fun _ => none⟩ := by
  simp [apply, h]
  rfl

/-- A successful conditional wait observes the latest completed primary phase
only if that primary phase actually advanced the conditional phase (zero report).
It must not discharge reuse by merely observing an older successful phase. -/
def MBarrierLife.waitObservesPrimary (life : MBarrierLife)
    (phase selected : Nat) (wait : MBarrierWaitRecord) : Prop :=
  (wait.phaseKind = .primary ∧ selected = phase) ∨
  (wait.phaseKind = .conditional ∧
    life.reports phase = some (false, 0) ∧
    ∃ state, life.active = some state ∧ state.primary = phase + 1 ∧
      selected + 1 = state.conditional)

theorem MBarrierLife.successful_primary_wait_precedes_current
    (life : MBarrierLife) (state : MBarrierCounts) (phase : Nat)
    (wait : MBarrierWaitRecord) (hkind : wait.phaseKind = .primary)
    (hsuccess : wait.success = true)
    (h : life.checkWait state phase wait = .ok ()) :
    phase + 1 = state.primary := by
  cases hp : wait.targetParityValid phase
  · simp [checkWait, hp] at h
    cases h
  · by_cases hcurrent : phase = state.primary
    · subst phase
      simp [checkWait, hp, hkind, hsuccess] at h
    · by_cases hprevious : phase + 1 = state.primary
      · exact hprevious
      · simp [checkWait, hp, hkind, hcurrent, hprevious] at h

end PTX.Model

namespace PTX.Model

theorem MBarrierLife.primary_wait_check_result
    (life : MBarrierLife) (state : MBarrierCounts) (phase : Nat) (wait : MBarrierWaitRecord)
    (hkind : wait.phaseKind=.primary) (h : life.checkWait state phase wait=.ok ()) :
    wait.targetParityValid phase=true ∧
      ((phase=state.primary ∧ wait.success=false) ∨
       (phase+1=state.primary ∧ wait.success=true)) := by
  cases hp : wait.targetParityValid phase
  · simp [MBarrierLife.checkWait,hp] at h
    cases h
  · refine ⟨rfl,?_⟩
    by_cases hc : phase=state.primary
    · left
      refine ⟨hc,?_⟩
      cases hs : wait.success
      · rfl
      · have hpcurrent : wait.targetParityValid state.primary=true := by simpa [hc] using hp
        simp [MBarrierLife.checkWait,hp,hpcurrent,hkind,hc,hs,throw,throwThe,bind,Except.bind] at h
    · by_cases hv : phase+1=state.primary
      · right
        refine ⟨hv,?_⟩
        cases hs : wait.success
        · simp [MBarrierLife.checkWait,hp,hkind,hc,hv,hs,throw,throwThe,bind,Except.bind] at h
        · rfl
      · simp [MBarrierLife.checkWait,hp,hkind,hc,hv] at h

theorem MBarrierLife.apply_wait_state
    (life next : MBarrierLife) (phase : Nat) (wait : MBarrierWaitRecord)
    (h : life.apply phase (.wait wait)=.ok next) :
    ∃ state,life.active=some state ∧ life.checkWait state phase wait=.ok () ∧ next=life := by
  cases ha : life.active with
  | none =>
    simp [MBarrierLife.apply,ha] at h
  | some state =>
    cases hc : life.checkWait state phase wait with
    | error fault =>
      simp [MBarrierLife.apply,ha,hc,bind,Except.bind] at h
    | ok result =>
      cases result
      have he : life=next := by
        simpa [MBarrierLife.apply,ha,hc,bind,Except.bind,pure,Except.pure] using h
      exact ⟨state,rfl,hc,he.symm⟩

#print axioms MBarrierLife.primary_wait_check_result
#print axioms MBarrierLife.apply_wait_state
end PTX.Model
