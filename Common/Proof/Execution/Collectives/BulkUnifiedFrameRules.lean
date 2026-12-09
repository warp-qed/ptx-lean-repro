import Common.Proof.Execution.Collectives.BulkExecutionRules
import Common.Proof.Execution.State.CopyMBarrierDataRules
namespace PTX.Model.MachineState
set_option maxHeartbeats 6000000
set_option maxRecDepth 32768

private theorem bulkControl_error_bind {α β : Type} (fault : MachineFault) (f : α → Except MachineFault β) :
    (Except.error fault >>= f)=.error fault := rfl
private theorem bulkControl_throw {α : Type} (fault : MachineFault) :
    (throw fault : Except MachineFault α)=.error fault := rfl
private theorem bulkControl_bind_success {α β : Type} (input : Except MachineFault α)
    (action : α → Except MachineFault β) (value : β) (h : (input >>= action)=.ok value) :
    ∃ result,input=.ok result ∧ action result=.ok value := by
  cases input with
  | error fault=>cases h
  | ok result=>exact ⟨result,rfl,h⟩

/-- Generic interpreter frames needed to connect the retained bulk evaluator
to unified finite runs. Data events and all completion protocols are unchanged. -/
theorem evalBulkCopy_control_frame (s next : MachineState) (geometry : LaunchGeometry)
    (thread : ThreadCoord geometry) (environment : MemoryEnvironment) (oracle : Oracle)
    (spec : BulkCopyInstruction) (h : s.evalBulkCopy geometry thread environment oracle spec=.ok next) :
    next.pc=s.pc+1 ∧ next.instruction=s.instruction+1 ∧
      next.status=s.status ∧ next.registers=s.registers := by
  classical
  unfold evalBulkCopy at h
  repeat' first
    | contradiction
    | simp only [bulkControl_error_bind,bulkControl_throw] at h
    | obtain ⟨value,hvalue,h⟩:=bulkControl_bind_success _ _ _ h
    | split at h
  all_goals simp only [pure,Except.pure,Except.ok.injEq] at h
  all_goals subst next
  all_goals simp only [pure,Except.pure,bind,Except.bind,Except.ok.injEq] at *
  all_goals subst_vars
  all_goals exact ⟨rfl,rfl,rfl,rfl⟩

theorem evalBulkCopy_events_extend (s next : MachineState) (geometry : LaunchGeometry)
    (thread : ThreadCoord geometry) (environment : MemoryEnvironment) (oracle : Oracle)
    (spec : BulkCopyInstruction) (h : s.evalBulkCopy geometry thread environment oracle spec=.ok next) :
    ∃ tail,next.events=s.events++tail := by
  by_cases route : spec.route=.ctaToGlobal
  · obtain ⟨size,source,destination,effects,nextQuery,sizeRead,transfers,events,query⟩:=
      evalBulkCopy_outgoing_event_provenance s next geometry thread environment oracle spec route h
    rw [events]
    simp only [List.append_assoc]
    exact ⟨_,rfl⟩
  · obtain ⟨size,source,destination,effects,barrier,nextQuery,sizeRead,transfers,events,query⟩:=
      evalBulkCopy_incoming_event_provenance s next geometry thread environment oracle spec route h
    rw [events]
    simp only [List.append_assoc]
    exact ⟨_,rfl⟩

theorem evalCopyMBarrier_events_extend (s next : MachineState) (geometry : LaunchGeometry)
    (thread : ThreadCoord geometry) (environment : MemoryEnvironment) (spec : CopyMBarrierInstruction)
    (h : s.evalCopyMBarrier geometry thread environment spec=.ok next) :
    ∃ tail,next.events=s.events++tail := by
  obtain ⟨address,resolved,events,frame⟩:=evalCopyMBarrier_event_provenance s next geometry thread environment spec h
  exact ⟨_,events⟩

theorem evalCopyMBarrier_control_frame (s next : MachineState) (geometry : LaunchGeometry)
    (thread : ThreadCoord geometry) (environment : MemoryEnvironment) (spec : CopyMBarrierInstruction)
    (h : s.evalCopyMBarrier geometry thread environment spec=.ok next) :
    next.pc=s.pc+1 ∧ next.instruction=s.instruction+1 ∧ next.status=s.status ∧ next.registers=s.registers := by
  obtain ⟨address,resolved,events,pc,instruction,query,registers,status⟩:=
    evalCopyMBarrier_event_provenance s next geometry thread environment spec h
  exact ⟨pc,instruction,status,registers⟩

#print axioms evalCopyMBarrier_control_frame

#print axioms evalBulkCopy_control_frame
#print axioms evalBulkCopy_events_extend
#print axioms evalCopyMBarrier_events_extend
end PTX.Model.MachineState
