import Common.Proof.Execution.State.EventLaunchOriginRules

namespace PTX.Model.MachineState
set_option maxHeartbeats 8000000
set_option maxRecDepth 32768
private theorem origin_bind_success {α β : Type} (input : Except MachineFault α)
    (action : α → Except MachineFault β) (value : β)
    (success : (input >>= action)=.ok value) :
    ∃ result,input=.ok result ∧ action result=.ok value := by
  cases input with
  | error fault=>cases success
  | ok result=>exact ⟨result,rfl,success⟩
private theorem origin_error_bind {α β : Type} (fault : MachineFault)
    (action : α → Except MachineFault β) :
    (Except.error fault >>= action)=.error fault := rfl
private theorem origin_throw {α : Type} (fault : MachineFault) :
    (throw fault : Except MachineFault α)=.error fault := rfl

theorem evalMBarrier_events_in_launch (s next : MachineState) (geometry : LaunchGeometry)
    (thread : ThreadCoord geometry) (environment : MemoryEnvironment) (oracle : Oracle)
    (spec : MBarrierInstruction) (success : s.evalMBarrier geometry thread environment oracle spec=.ok next)
    (prior : EventsInLaunch geometry.launch s.events) :
    EventsInLaunch geometry.launch next.events := by
  classical
  unfold evalMBarrier at success
  repeat' first
    | contradiction
    | fail_if_no_progress simp only [origin_error_bind,origin_throw] at success
    | obtain ⟨value,read,success⟩:=origin_bind_success _ _ _ success
    | split at success
  all_goals simp only [pure,Except.pure,Except.ok.injEq] at success
  all_goals subst next
  all_goals exact prior.append (program_singleton_in_launch geometry thread s.instruction 0 0 _)

theorem evalShuffle_events_in_launch (s next : MachineState) (geometry : LaunchGeometry)
    (thread : ThreadCoord geometry) (oracle : Oracle)
    (spec : ShuffleInstruction) (success : s.evalShuffle geometry thread oracle spec=.ok next)
    (prior : EventsInLaunch geometry.launch s.events) :
    EventsInLaunch geometry.launch next.events := by
  classical
  unfold evalShuffle at success
  repeat' first
    | contradiction
    | fail_if_no_progress simp only [origin_error_bind,origin_throw] at success
    | obtain ⟨value,read,success⟩:=origin_bind_success _ _ _ success
    | split at success
  all_goals cases spec.predicateDst <;> simp only [pure,Except.pure,Except.ok.injEq] at success
  all_goals subst next
  all_goals exact prior.append (program_singleton_in_launch geometry thread s.instruction 0 0 _)

theorem evalProxyFence_events_in_launch (s next : MachineState) (geometry : LaunchGeometry)
    (thread : ThreadCoord geometry) (environment : MemoryEnvironment)
    (spec : ProxyFenceInstruction) (success : s.evalProxyFence geometry thread environment spec=.ok next)
    (prior : EventsInLaunch geometry.launch s.events) :
    EventsInLaunch geometry.launch next.events := by
  obtain ⟨record,_,state⟩:=evalProxyFence_data_provenance s next geometry thread environment spec success
  rw [state]
  exact prior.append (program_singleton_in_launch geometry thread s.instruction 0 0 _)

theorem evalBarrier_events_in_launch (s next : MachineState) (geometry : LaunchGeometry)
    (thread : ThreadCoord geometry) (spec : BarrierInstruction)
    (success : s.evalBarrier geometry thread spec=.ok next)
    (prior : EventsInLaunch geometry.launch s.events) :
    EventsInLaunch geometry.launch next.events := by
  unfold evalBarrier at success
  repeat' first
    | contradiction
    | fail_if_no_progress simp only [origin_error_bind,origin_throw] at success
    | obtain ⟨value,read,success⟩:=origin_bind_success _ _ _ success
    | split at success
  all_goals cases mode : spec.mode <;> simp only [mode,pure,Except.pure,Except.ok.injEq] at success
  all_goals subst next
  all_goals exact emitKinds_events_in_launch s geometry thread _ prior

theorem evalCopyMBarrier_events_in_launch (s next : MachineState) (geometry : LaunchGeometry)
    (thread : ThreadCoord geometry) (environment : MemoryEnvironment)
    (spec : CopyMBarrierInstruction) (success : s.evalCopyMBarrier geometry thread environment spec=.ok next)
    (prior : EventsInLaunch geometry.launch s.events) :
    EventsInLaunch geometry.launch next.events := by
  obtain ⟨address,_,frame,_⟩:=evalCopyMBarrier_event_provenance s next geometry thread environment spec success
  rw [frame]
  apply prior.append
  intro event member
  cases increment : spec.noIncrement <;>
    simp only [copyMBarrierControlEvents,increment,Bool.not_true,Bool.not_false,
      Bool.false_eq_true,ite_true,ite_false,List.cons_append,List.nil_append,
      List.mem_cons,List.not_mem_nil,or_false] at member
  all_goals
    rcases member with member | member
    all_goals first
      | (subst event;exact geometry.threadId_launch thread)
      | (rcases member with member | member <;> subst event <;> exact geometry.threadId_launch thread)

#print axioms evalBarrier_events_in_launch
#print axioms evalCopyMBarrier_events_in_launch
end PTX.Model.MachineState
