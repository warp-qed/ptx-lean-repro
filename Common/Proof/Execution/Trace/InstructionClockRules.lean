import Common.Proof
import Common.Proof.Execution.State.ScalarStateRules
import Common.Proof.Execution.Collectives.TmaExecutionRules
import Common.Proof.Execution.Collectives.WgmmaDataRules
namespace PTX.Model.MachineState
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768

private theorem clock_error_bind {α β : Type} (fault : MachineFault) (f : α → Except MachineFault β) :
    (Except.error fault >>= f)=.error fault := rfl
private theorem clock_throw {α : Type} (fault : MachineFault) :
    (throw fault : Except MachineFault α)=.error fault := rfl
private theorem clock_bind_success {α β : Type} (input : Except MachineFault α)
    (action : α → Except MachineFault β) (value : β) (h : (input >>= action)=.ok value) :
    ∃ result,input=.ok result ∧ action result=.ok value := by
  cases input with
  | error fault=>cases h
  | ok result=>exact ⟨result,rfl,h⟩

theorem writeRegisters_instruction (s : MachineState) (n : Nat)
    (destination : Fin n → Register) (values : Fin n → Scalar) :
    (s.writeRegisters n destination values).instruction=s.instruction := by
  unfold writeRegisters
  generalize List.finRange n=keys
  induction keys generalizing s with
  | nil=>rfl
  | cons i rest ih=>exact ih (s.write (destination i) (values i))

theorem evalWgmma_instruction (s next : MachineState) (geometry : LaunchGeometry)
    (thread : ThreadCoord geometry) (environment : MemoryEnvironment) (oracle : Oracle)
    (spec : WgmmaInstruction)
    (h : s.evalWgmma geometry thread environment oracle spec=.ok next) :
    next.instruction=s.instruction+1 := by
  obtain ⟨data,valid⟩:=evalWgmma_data_provenance s next geometry thread environment oracle spec h
  rw [valid.nextState]
  unfold WgmmaData.next
  dsimp only [advance]
  rw [writeRegisters_instruction]

theorem evalTma2D_instruction (s next : MachineState) (geometry : LaunchGeometry)
    (thread : ThreadCoord geometry) (environment : MemoryEnvironment) (oracle : Oracle)
    (spec : Tma2DInstruction)
    (h : s.evalTma2D geometry thread environment oracle spec=.ok next) :
    next.instruction=s.instruction+1 :=
  (evalTma2D_control_frame s next geometry thread environment oracle spec h).2.1

theorem evalMBarrier_instruction (s next : MachineState) (geometry : LaunchGeometry)
    (thread : ThreadCoord geometry) (environment : MemoryEnvironment) (oracle : Oracle)
    (spec : MBarrierInstruction)
    (h : s.evalMBarrier geometry thread environment oracle spec=.ok next) :
    next.instruction=s.instruction+1 := by
  classical
  unfold evalMBarrier at h
  repeat' first
    | contradiction
    | simp only [clock_error_bind,clock_throw] at h
    | obtain ⟨value,hvalue,h⟩:=clock_bind_success _ _ _ h
    | split at h
  all_goals simp only [pure,Except.pure,Except.ok.injEq] at h
  all_goals subst next
  all_goals simp only [pure,Except.pure,bind,Except.bind,Except.ok.injEq] at *
  all_goals subst_vars
  all_goals rfl

theorem evalShuffle_instruction (s next : MachineState) (geometry : LaunchGeometry)
    (thread : ThreadCoord geometry) (oracle : Oracle) (spec : ShuffleInstruction)
    (h : s.evalShuffle geometry thread oracle spec=.ok next) :
    next.instruction=s.instruction+1 := by
  classical
  unfold evalShuffle at h
  repeat' first
    | contradiction
    | simp only [clock_error_bind,clock_throw] at h
    | obtain ⟨value,hvalue,h⟩:=clock_bind_success _ _ _ h
    | split at h
  all_goals cases spec.predicateDst <;> simp only [pure,Except.pure,Except.ok.injEq] at h
  all_goals subst next
  all_goals rfl

#print axioms writeRegisters_instruction
#print axioms evalWgmma_instruction
#print axioms evalTma2D_instruction
#print axioms evalMBarrier_instruction
#print axioms evalShuffle_instruction
end PTX.Model.MachineState
