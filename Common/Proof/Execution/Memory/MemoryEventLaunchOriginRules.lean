import Common.Proof.Execution.State.EventLaunchOriginRules
import Common.Proof.Execution.Memory.VectorComponentProvenance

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

theorem evalLoad_events_in_launch (s next : MachineState) (geometry : LaunchGeometry)
    (thread : ThreadCoord geometry) (environment : MemoryEnvironment) (oracle : Oracle)
    (spec : ScalarLoad) (success : s.evalLoad geometry thread environment oracle spec=.ok next)
    (prior : EventsInLaunch geometry.launch s.events) :
    EventsInLaunch geometry.launch next.events := by
  obtain ⟨raw,value,encoded,access,_,_,_,_,_,_,_,_,_,state⟩:=
    evalLoad_data_provenance s next geometry thread environment oracle spec success
  rw [state]
  simp only [writeMemoryValue_events]
  exact prior.append (program_singleton_in_launch geometry thread s.instruction 0 0 _)

theorem evalStore_events_in_launch (s next : MachineState) (geometry : LaunchGeometry)
    (thread : ThreadCoord geometry) (environment : MemoryEnvironment)
    (spec : ScalarStore) (success : s.evalStore geometry thread environment spec=.ok next)
    (prior : EventsInLaunch geometry.launch s.events) :
    EventsInLaunch geometry.launch next.events := by
  obtain ⟨raw,value,encoded,access,_,_,_,_,_,_,_,_,_,_,_,_,state⟩:=
    evalStore_data_provenance s next geometry thread environment spec success
  rw [state]
  exact prior.append (program_singleton_in_launch geometry thread s.instruction 0 0 _)

theorem evalVectorLoad_events_in_launch (s next : MachineState) (geometry : LaunchGeometry)
    (thread : ThreadCoord geometry) (environment : MemoryEnvironment) (oracle : Oracle)
    (spec : VectorLoad) (success : s.evalVectorLoad geometry thread environment oracle spec=.ok next)
    (prior : EventsInLaunch geometry.launch s.events) :
    EventsInLaunch geometry.launch next.events := by
  obtain ⟨raw,bytes,order,accesses,_,_,_,_,frame,_⟩:=
    evalVectorLoad_component_provenance s next geometry thread environment oracle spec success
  rw [frame]
  apply prior.append
  intro event member
  obtain ⟨i,inside,same⟩:=List.mem_map.mp member
  subst event
  exact geometry.threadId_launch thread

theorem evalVectorStore_events_in_launch (s next : MachineState) (geometry : LaunchGeometry)
    (thread : ThreadCoord geometry) (environment : MemoryEnvironment) (oracle : Oracle)
    (spec : VectorStore) (success : s.evalVectorStore geometry thread environment oracle spec=.ok next)
    (prior : EventsInLaunch geometry.launch s.events) :
    EventsInLaunch geometry.launch next.events := by
  obtain ⟨raw,bytes,order,accesses,_,_,_,_,frame,_⟩:=
    evalVectorStore_component_provenance s next geometry thread environment oracle spec success
  rw [frame]
  apply prior.append
  intro event member
  obtain ⟨i,inside,same⟩:=List.mem_map.mp member
  subst event
  exact geometry.threadId_launch thread

theorem evalRegisterMemory_events_in_launch (s next : MachineState) (geometry : LaunchGeometry)
    (thread : ThreadCoord geometry) (environment : MemoryEnvironment) (oracle : Oracle)
    (spec : RegisterMemoryOpcode)
    (success : s.evalRegisterMemory geometry thread environment oracle spec=.ok next)
    (prior : EventsInLaunch geometry.launch s.events) :
    EventsInLaunch geometry.launch next.events := by
  cases spec with
  | load spec=>
    obtain ⟨loaded,value,written,executed,_,_,state⟩:=
      evalRegisterLoad_provenance s next geometry thread environment oracle spec success
    apply events_in_launch_of_equal _ loaded next
    · rw [state]
      exact (declared_write_frame loaded spec.load.type spec.registerWidth spec.load.dst written).2.2.2
    · exact evalLoad_events_in_launch s loaded geometry thread environment oracle spec.load executed prior
  | store spec=>
    obtain ⟨source,written,_,_,executed⟩:=
      evalRegisterStore_provenance s next geometry thread environment spec success
    exact evalStore_events_in_launch s next geometry thread environment
      {spec.store with value:=.immediate written} executed prior
  | vectorLoad spec=>
    obtain ⟨loaded,written,executed,_,state⟩:=
      evalRegisterVectorLoad_provenance s next geometry thread environment oracle spec success
    apply events_in_launch_of_equal _ loaded next
    · rw [state]
      exact (declared_vector_write_frame loaded spec.load.type spec.load.count.lanes
        spec.registerWidth spec.load.destination written).2.2.2
    · exact evalVectorLoad_events_in_launch s loaded geometry thread environment oracle spec.load executed prior
  | vectorStore spec=>
    obtain ⟨values,_,executed⟩:=
      evalRegisterVectorStore_provenance s next geometry thread environment oracle spec success
    exact evalVectorStore_events_in_launch s next geometry thread environment oracle
      {spec.store with source:=fun i=>.immediate (values i)} executed prior

theorem evalAtomic_events_in_launch (s next : MachineState) (geometry : LaunchGeometry)
    (thread : ThreadCoord geometry) (environment : MemoryEnvironment) (oracle : Oracle)
    (spec : ScalarAtomic) (success : s.evalAtomic geometry thread environment oracle spec=.ok next)
    (prior : EventsInLaunch geometry.launch s.events) :
    EventsInLaunch geometry.launch next.events := by
  classical
  unfold evalAtomic at success
  repeat' first
    | contradiction
    | fail_if_no_progress simp only [origin_error_bind,origin_throw] at success
    | obtain ⟨value,read,success⟩:=origin_bind_success _ _ _ success
    | split at success
  all_goals simp only [pure,Except.pure,Except.ok.injEq] at success
  all_goals subst next
  all_goals simpa only [writeMemoryValue_events,write,advance,emitMemory] using
    prior.append (program_singleton_in_launch geometry thread s.instruction 0 0 _)

#print axioms evalRegisterMemory_events_in_launch
#print axioms evalAtomic_events_in_launch
end PTX.Model.MachineState
