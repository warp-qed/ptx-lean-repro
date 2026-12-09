import Common.Proof.Relations.ScalarProxyEventRules
import Common.Proof.Execution.Memory.MemoryEventInvariantRules

namespace PTX.Model.MachineState
set_option maxRecDepth 32768
set_option maxHeartbeats 6000000

private theorem bind_success {α β : Type} (input : Except MachineFault α)
    (action : α → Except MachineFault β) (value : β)
    (success : (input >>= action)=.ok value) :
    ∃ result,input=.ok result ∧ action result=.ok value := by
  cases input with
  | error fault=>cases success
  | ok result=>exact ⟨result,rfl,success⟩
private theorem error_bind {α β : Type} (fault : MachineFault)
    (action : α → Except MachineFault β) :
    (Except.error fault >>= action)=.error fault := rfl
private theorem throw_fault {α : Type} (fault : MachineFault) :
    (throw fault : Except MachineFault α)=.error fault := rfl

theorem evalLoad_no_new_proxy_fences (s next : MachineState) (geometry : LaunchGeometry)
    (thread : ThreadCoord geometry) (environment : MemoryEnvironment) (oracle : Oracle) (spec : ScalarLoad)
    (success : s.evalLoad geometry thread environment oracle spec=.ok next) :
    NoNewProxyFenceEvents s next := by
  obtain ⟨raw,value,encoded,access,_,_,_,_,_,_,_,_,_,state⟩:=
    evalLoad_data_provenance s next geometry thread environment oracle spec success
  apply proxy_fence_events_of_nonproxy_append _ _ _
    (by rw [state];simp only [writeMemoryValue_events];rfl)
  intro event member
  rw [List.mem_singleton.mp member]
  rfl

theorem evalStore_no_new_proxy_fences (s next : MachineState) (geometry : LaunchGeometry)
    (thread : ThreadCoord geometry) (environment : MemoryEnvironment) (spec : ScalarStore)
    (success : s.evalStore geometry thread environment spec=.ok next) :
    NoNewProxyFenceEvents s next := by
  obtain ⟨raw,value,encoded,access,_,_,_,_,_,_,_,_,_,_,_,_,state⟩:=
    evalStore_data_provenance s next geometry thread environment spec success
  apply proxy_fence_events_of_nonproxy_append _ _ _ (by rw [state];rfl)
  intro event member
  rw [List.mem_singleton.mp member]
  rfl

theorem evalVectorLoad_no_new_proxy_fences (s next : MachineState) (geometry : LaunchGeometry)
    (thread : ThreadCoord geometry) (environment : MemoryEnvironment) (oracle : Oracle) (spec : VectorLoad)
    (success : s.evalVectorLoad geometry thread environment oracle spec=.ok next) :
    NoNewProxyFenceEvents s next := by
  obtain ⟨raw,bytes,order,accesses,_,_,_,_,frame,_⟩:=
    evalVectorLoad_component_provenance s next geometry thread environment oracle spec success
  apply proxy_fence_events_of_nonproxy_append _ _ _ frame
  intro event member
  obtain ⟨i,_,same⟩:=List.mem_map.mp member
  subst event
  rfl

theorem evalVectorStore_no_new_proxy_fences (s next : MachineState) (geometry : LaunchGeometry)
    (thread : ThreadCoord geometry) (environment : MemoryEnvironment) (oracle : Oracle) (spec : VectorStore)
    (success : s.evalVectorStore geometry thread environment oracle spec=.ok next) :
    NoNewProxyFenceEvents s next := by
  obtain ⟨raw,bytes,order,accesses,_,_,_,_,frame,_⟩:=
    evalVectorStore_component_provenance s next geometry thread environment oracle spec success
  apply proxy_fence_events_of_nonproxy_append _ _ _ frame
  intro event member
  obtain ⟨i,_,same⟩:=List.mem_map.mp member
  subst event
  rfl

theorem evalRegisterMemory_no_new_proxy_fences (s next : MachineState) (geometry : LaunchGeometry)
    (thread : ThreadCoord geometry) (environment : MemoryEnvironment) (oracle : Oracle) (spec : RegisterMemoryOpcode)
    (success : s.evalRegisterMemory geometry thread environment oracle spec=.ok next) :
    NoNewProxyFenceEvents s next := by
  cases spec with
  | load spec=>
    obtain ⟨loaded,value,written,executed,_,_,state⟩:=
      evalRegisterLoad_provenance s next geometry thread environment oracle spec success
    have previous:=evalLoad_no_new_proxy_fences s loaded geometry thread environment oracle spec.load executed
    intro event fence member selected
    apply previous event fence _ selected
    rw [state, (declared_write_frame loaded spec.load.type spec.registerWidth spec.load.dst written).2.2.2] at member
    exact member
  | store spec=>
    obtain ⟨source,written,_,_,executed⟩:=
      evalRegisterStore_provenance s next geometry thread environment spec success
    exact evalStore_no_new_proxy_fences s next geometry thread environment
      {spec.store with value:=.immediate written} executed
  | vectorLoad spec=>
    obtain ⟨loaded,written,executed,_,state⟩:=
      evalRegisterVectorLoad_provenance s next geometry thread environment oracle spec success
    have previous:=evalVectorLoad_no_new_proxy_fences s loaded geometry thread environment oracle spec.load executed
    intro event fence member selected
    apply previous event fence _ selected
    rw [state,(declared_vector_write_frame loaded spec.load.type spec.load.count.lanes
      spec.registerWidth spec.load.destination written).2.2.2] at member
    exact member
  | vectorStore spec=>
    obtain ⟨values,_,executed⟩:=
      evalRegisterVectorStore_provenance s next geometry thread environment oracle spec success
    exact evalVectorStore_no_new_proxy_fences s next geometry thread environment oracle
      {spec.store with source:=fun i=>.immediate (values i)} executed

theorem evalAtomic_no_new_proxy_fences (s next : MachineState) (geometry : LaunchGeometry)
    (thread : ThreadCoord geometry) (environment : MemoryEnvironment) (oracle : Oracle) (spec : ScalarAtomic)
    (success : s.evalAtomic geometry thread environment oracle spec=.ok next) :
    NoNewProxyFenceEvents s next := by
  classical
  unfold evalAtomic at success
  repeat' first
    | contradiction
    | fail_if_no_progress simp only [error_bind,throw_fault] at success
    | obtain ⟨value,valueRead,success⟩:=bind_success _ _ _ success
    | split at success
  all_goals simp only [pure,Except.pure,Except.ok.injEq] at success
  all_goals subst next
  all_goals apply proxy_fence_events_of_nonproxy_append _ _ _ rfl
  all_goals
    intro event member
    rw [List.mem_singleton.mp member]
    rfl

#print axioms evalRegisterMemory_no_new_proxy_fences
#print axioms evalAtomic_no_new_proxy_fences
end PTX.Model.MachineState
