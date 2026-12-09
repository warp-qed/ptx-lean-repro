import Common.Proof.Execution.State.AtomicCopyMemoryWidthRules

namespace PTX.Model.MachineState
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

private theorem widths_bind_success {α β : Type} (input : Except MachineFault α)
    (action : α → Except MachineFault β) (value : β)
    (success : (input >>= action)=.ok value) :
    ∃ result,input=.ok result ∧ action result=.ok value := by
  cases input with
  | error fault=>cases success
  | ok result=>exact ⟨result,rfl,success⟩

theorem evalLdMatrix_preserves_memory_widths
    (s next : MachineState) (geometry : LaunchGeometry) (thread : ThreadCoord geometry)
    (environment : MemoryEnvironment) (oracle : Oracle) (spec : LdMatrixInstruction)
    (success : s.evalLdMatrix geometry thread environment oracle spec=.ok next)
    (prior : MemoryEventsTensorMapWidthSeparated s.events) :
    MemoryEventsTensorMapWidthSeparated next.events := by
  obtain ⟨data,valid⟩:=evalLdMatrix_data_provenance s next geometry thread environment oracle spec success
  intro event operation member selected
  rw [valid.nextState,data.emitted_events] at member
  simp only [List.mem_append,List.mem_singleton] at member
  rcases member with (old | control) | component
  · exact prior event operation old selected
  · subst event;cases selected
  · obtain ⟨i,_,same⟩:=List.mem_map.mp component
    subst event
    cases selected
    apply MemoryOperation.tensorMapWidthSeparated_of_not_tensormap _ (by intro impossible;cases impossible)
    intro chosen writing;cases writing

theorem readWgmmaA_memory_widths
    (s : MachineState) (geometry : LaunchGeometry) (thread : ThreadCoord geometry)
    (environment : MemoryEnvironment) (oracle : Oracle) (spec : WgmmaInstruction)
    (result : WgmmaAInputs)
    (success : s.readWgmmaA geometry thread environment oracle spec=.ok result) :
    MemoryEventsTensorMapWidthSeparated result.events := by
  cases form : spec.a with
  | registers fragments=>
    simp only [readWgmmaA,form] at success
    obtain ⟨values,_,success⟩:=widths_bind_success _ _ _ success
    simp only [pure,Except.pure,Except.ok.injEq] at success
    subst result
    intro event operation member selected
    cases member
  | shared descriptor transpose=>
    simp only [readWgmmaA,form] at success
    obtain ⟨operand,_,success⟩:=widths_bind_success _ _ _ success
    obtain ⟨raw,_,success⟩:=widths_bind_success _ _ _ success
    obtain ⟨reads,_,success⟩:=widths_bind_success _ _ _ success
    simp only [pure,Except.pure,Except.ok.injEq] at success
    subst result
    intro event operation member selected
    obtain ⟨i,_,same⟩:=List.mem_map.mp member
    subst event
    cases selected
    apply MemoryOperation.tensorMapWidthSeparated_of_not_tensormap _ (by intro impossible;cases impossible)
    intro chosen writing;cases writing

theorem evalWgmma_preserves_memory_widths
    (s next : MachineState) (geometry : LaunchGeometry) (thread : ThreadCoord geometry)
    (environment : MemoryEnvironment) (oracle : Oracle) (spec : WgmmaInstruction)
    (success : s.evalWgmma geometry thread environment oracle spec=.ok next)
    (prior : MemoryEventsTensorMapWidthSeparated s.events) :
    MemoryEventsTensorMapWidthSeparated next.events := by
  obtain ⟨data,valid⟩:=evalWgmma_data_provenance s next geometry thread environment oracle spec success
  intro event operation member selected
  rw [valid.nextState,data.emitted_events] at member
  simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with ((old | control | issue) | aRead) | bRead
  · exact prior event operation old selected
  · subst event;cases selected
  · subst event;cases selected
  · exact readWgmmaA_memory_widths s geometry thread environment oracle spec data.a
      valid.aInputs event operation aRead selected
  · obtain ⟨i,_,same⟩:=List.mem_map.mp bRead
    subst event
    cases selected
    apply MemoryOperation.tensorMapWidthSeparated_of_not_tensormap _ (by intro impossible;cases impossible)
    intro chosen writing;cases writing

/-- This is needed by the general conflict-shape proof,not a new async
program,Observer argument or completion/nonvacuity witness. -/
theorem evalTma2D_preserves_memory_widths
    (s next : MachineState) (geometry : LaunchGeometry) (thread : ThreadCoord geometry)
    (environment : MemoryEnvironment) (oracle : Oracle) (spec : Tma2DInstruction)
    (success : s.evalTma2D geometry thread environment oracle spec=.ok next)
    (prior : MemoryEventsTensorMapWidthSeparated s.events) :
    MemoryEventsTensorMapWidthSeparated next.events := by
  obtain ⟨map,barrier,descriptor,effects,query,x,y,destination,firstQuery,
    _,descriptorOK,effectsOK,frame,_⟩:=
    evalTma2D_event_provenance s next geometry thread environment oracle spec success
  intro event operation member selected
  rw [frame] at member
  simp only [tma2DEvents,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with old | ((firstIssue | descriptorIssue | descriptorEvent) | effect) | completion
  · exact prior event operation old selected
  · subst event;cases selected
  · subst event;cases selected
  · subst event
    obtain ⟨raw,access,_,made,equal⟩:=
      tensorMapRead_event_provenance s geometry thread environment spec map descriptor descriptorOK
    rw [equal] at selected
    cases selected
    refine ⟨?_,?_⟩
    · intro chosen writing;cases writing
    · intro proxy
      refine ⟨access,rfl,rfl,?_⟩
      obtain ⟨_,_,_,_,size,_⟩:=makeMemoryAccess_sound environment (geometry.threadId thread)
        .generic raw ⟨128,by decide,fun i=>.tensorMapFragment map i⟩ 64 access made
      exact size
  · have proxy : operation.attributes.proxy=.async := by
      obtain ⟨element,payload,_,_,form⟩:=tma2DElements_memory_form s geometry thread
        environment oracle spec map x y destination query effects event operation effectsOK effect selected
      rcases form with ⟨raw,access,made,rfl⟩ | ⟨access,made,rfl⟩
      all_goals rfl
    apply MemoryOperation.tensorMapWidthSeparated_of_not_tensormap _ (by rw [proxy];decide)
    intro chosen writing
    have width:=(tma2DElements_access_shape s geometry thread environment oracle spec map x y
      destination query effects event operation chosen effectsOK effect selected (Or.inr writing)).1
    have small : map.element.bytes≤8 := by cases map.element <;> decide
    omega
  · subst event;cases selected

#print axioms evalLdMatrix_preserves_memory_widths
#print axioms evalWgmma_preserves_memory_widths
#print axioms evalTma2D_preserves_memory_widths
end PTX.Model.MachineState
