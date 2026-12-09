import Common.Proof.Execution.Collectives.TmaExecutionRules

namespace PTX.Model.MachineState

private theorem backing_error_bind {α β : Type} (fault : MachineFault)
    (f : α → Except MachineFault β) :
    (Except.error fault >>= f)=.error fault := rfl
private theorem backing_throw {α : Type} (fault : MachineFault) :
    (throw fault : Except MachineFault α)=.error fault := rfl
private theorem backing_bind_success {α β : Type} (input : Except MachineFault α)
    (action : α → Except MachineFault β) (value : β) (h : (input >>= action)=.ok value) :
    ∃ result,input=.ok result ∧ action result=.ok value := by
  cases input with
  | error fault=>cases h
  | ok result=>exact ⟨result,rfl,h⟩

/-- The actual TMA issue updates events/control/query, preserving all register
backing. This frame is needed to retain existing complete-state polling
proofs after adding the physical precision field; no protocol is changed. -/
theorem evalTma2D_integer16Backing (s next : MachineState) (geometry : LaunchGeometry)
    (thread : ThreadCoord geometry) (environment : MemoryEnvironment)
    (oracle : Oracle) (spec : Tma2DInstruction)
    (h : s.evalTma2D geometry thread environment oracle spec=.ok next) :
    next.integer16Backing=s.integer16Backing := by
  classical
  unfold evalTma2D at h
  repeat' first
    | contradiction
    | simp only [backing_error_bind,backing_throw] at h
    | obtain ⟨value,hvalue,h⟩:=backing_bind_success _ _ _ h
    | split at h
  all_goals cases h;rfl

#print axioms evalTma2D_integer16Backing
end PTX.Model.MachineState
