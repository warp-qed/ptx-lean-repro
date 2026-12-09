import Common.Proof.Execution.State.ControlMemoryEventInvariantRules
import Common.Proof.Relations.ScalarProxyEventRules

namespace PTX.Model.MachineState
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

private theorem control_bind_success {α β : Type} (input : Except MachineFault α)
    (action : α → Except MachineFault β) (value : β)
    (success : (input >>= action)=.ok value) :
    ∃ result,input=.ok result ∧ action result=.ok value := by
  cases input with
  | error fault=>cases success
  | ok result=>exact ⟨result,rfl,success⟩
private theorem control_error_bind {α β : Type} (fault : MachineFault)
    (action : α → Except MachineFault β) :
    (Except.error fault >>= action)=.error fault := rfl
private theorem control_throw {α : Type} (fault : MachineFault) :
    (throw fault : Except MachineFault α)=.error fault := rfl

theorem evalMBarrier_no_new_proxy_fences
    (s next : MachineState) (geometry : LaunchGeometry) (thread : ThreadCoord geometry)
    (environment : MemoryEnvironment) (oracle : Oracle) (spec : MBarrierInstruction)
    (success : s.evalMBarrier geometry thread environment oracle spec=.ok next) :
    NoNewProxyFenceEvents s next := by
  classical
  unfold evalMBarrier at success
  repeat' first
    | contradiction
    | fail_if_no_progress simp only [control_error_bind,control_throw] at success
    | obtain ⟨value,readValue,success⟩:=control_bind_success _ _ _ success
    | split at success
  all_goals simp only [pure,Except.pure,Except.ok.injEq] at success
  all_goals subst next
  all_goals apply proxy_fence_events_of_nonproxy_append _ _ _ rfl
  all_goals
    intro event member
    simp only [List.mem_singleton] at member
    subst event
    rfl

theorem evalShuffle_no_new_proxy_fences
    (s next : MachineState) (geometry : LaunchGeometry) (thread : ThreadCoord geometry)
    (oracle : Oracle) (spec : ShuffleInstruction)
    (success : s.evalShuffle geometry thread oracle spec=.ok next) :
    NoNewProxyFenceEvents s next := by
  classical
  unfold evalShuffle at success
  repeat' first
    | contradiction
    | fail_if_no_progress simp only [control_error_bind,control_throw] at success
    | obtain ⟨value,readValue,success⟩:=control_bind_success _ _ _ success
    | split at success
  all_goals cases spec.predicateDst <;> simp only [pure,Except.pure,Except.ok.injEq] at success
  all_goals subst next
  all_goals apply proxy_fence_events_of_nonproxy_append _ _ _ rfl
  all_goals
    intro event member
    simp only [List.mem_singleton] at member
    subst event
    rfl

theorem evalMma16816_no_new_proxy_fences
    (s next : MachineState) (geometry : LaunchGeometry) (thread : ThreadCoord geometry)
    (oracle : Oracle) (spec : Mma16816Instruction)
    (success : s.evalMma16816 geometry thread oracle spec=.ok next) :
    NoNewProxyFenceEvents s next := by
  obtain ⟨data,_,_,_,_,_,_,state⟩:=evalMma16816_data_provenance s next geometry thread oracle spec success
  apply proxy_fence_events_of_nonproxy_append _ _ _ (state ▸ data.emitted_event s geometry thread spec)
  intro event member
  simp only [List.mem_singleton] at member
  subst event
  rfl

theorem evalCopyMBarrier_no_new_proxy_fences
    (s next : MachineState) (geometry : LaunchGeometry) (thread : ThreadCoord geometry)
    (environment : MemoryEnvironment) (spec : CopyMBarrierInstruction)
    (success : s.evalCopyMBarrier geometry thread environment spec=.ok next) :
    NoNewProxyFenceEvents s next := by
  obtain ⟨address,_,frame,_⟩:=evalCopyMBarrier_event_provenance s next geometry thread environment spec success
  apply proxy_fence_events_of_nonproxy_append _ _ _ frame
  intro event member
  cases increment : spec.noIncrement <;>
    simp only [copyMBarrierControlEvents,increment,Bool.not_true,Bool.not_false,
      Bool.false_eq_true,ite_true,ite_false,List.cons_append,List.nil_append,
      List.mem_cons,List.not_mem_nil,or_false] at member
  all_goals
    rcases member with member | member
    all_goals first
      | (subst event; rfl)
      | (rcases member with member | member <;> subst event <;> rfl)

theorem evalBarrier_no_new_proxy_fences
    (s next : MachineState) (geometry : LaunchGeometry) (thread : ThreadCoord geometry)
    (spec : BarrierInstruction)
    (success : s.evalBarrier geometry thread spec=.ok next) :
    NoNewProxyFenceEvents s next := by
  unfold evalBarrier at success
  repeat' first
    | contradiction
    | fail_if_no_progress simp only [control_error_bind,control_throw] at success
    | obtain ⟨value,readValue,success⟩:=control_bind_success _ _ _ success
    | split at success
  all_goals cases mode : spec.mode <;>
    simp only [mode,pure,Except.pure,Except.ok.injEq] at success
  all_goals subst next
  all_goals apply proxy_fence_events_of_nonproxy_append _ _ _ rfl
  all_goals
    intro event member
    simp only [List.zipIdx,List.map_cons,List.map_nil,
      List.mem_cons,List.not_mem_nil,or_false] at member
  all_goals first
    | (rcases member with first | second; all_goals subst event; all_goals rfl)
    | (subst event; rfl)

#print axioms evalMBarrier_no_new_proxy_fences
#print axioms evalShuffle_no_new_proxy_fences
#print axioms evalMma16816_no_new_proxy_fences
#print axioms evalCopyMBarrier_no_new_proxy_fences
#print axioms evalBarrier_no_new_proxy_fences
end PTX.Model.MachineState
