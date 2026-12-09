import Common.Proof.Execution.State.EventLaunchOriginRules
import Common.Proof.Execution.Collectives.TmaAsyncIdentityRules
import Common.Proof.Execution.Collectives.BulkDataRules

namespace PTX.Model
theorem EventOrigin.owningLaunch_of_asyncIdentity (origin : EventOrigin) (identity : AsyncIdentity)
    (actual : origin.asyncIdentity?=some identity) :
    origin.owningLaunch=identity.issuer.launch := by
  cases origin <;> simp_all [EventOrigin.asyncIdentity?,EventOrigin.owningLaunch]
  exact congrArg (fun selected : AsyncIdentity=>selected.issuer.launch) actual

namespace MachineState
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

theorem evalCpAsync_events_in_launch (s next : MachineState) (geometry : LaunchGeometry)
    (thread : ThreadCoord geometry) (environment : MemoryEnvironment) (oracle : Oracle)
    (spec : CpAsyncInstruction) (success : s.evalCpAsync geometry thread environment oracle spec=.ok next)
    (prior : EventsInLaunch geometry.launch s.events) :
    EventsInLaunch geometry.launch next.events := by
  obtain ⟨source,destination,count,read,write,query,_,_,_,_,_,frame,_⟩:=
    evalCpAsync_inputs_and_data_provenance s next geometry thread environment oracle spec success
  rw [frame]
  apply prior.append
  intro event member
  cases read with
  | none=>
    simp [cpAsyncEvents,List.mem_append] at member
    rcases member with rfl | rfl <;> exact geometry.threadId_launch thread
  | some access=>
    simp [cpAsyncEvents,List.mem_append] at member
    rcases member with rfl | rfl | rfl <;> exact geometry.threadId_launch thread

theorem bulkCopyChunks_events_in_launch (s : MachineState) (geometry : LaunchGeometry)
    (thread : ThreadCoord geometry) (environment : MemoryEnvironment) (oracle : Oracle)
    (spec : BulkCopyInstruction) (source destination : BitVec 64)
    (chunks query : Nat) (effects : List (Event SymbolicByte))
    (success : s.bulkCopyChunks geometry thread environment oracle spec source destination chunks=.ok (query,effects)) :
    EventsInLaunch geometry.launch effects := by
  intro event member
  obtain ⟨chunk,firstQuery,piece,_,executed,inside⟩:=
    bulkCopyChunks_effect_provenance s geometry thread environment oracle spec source destination
      chunks query effects success event member
  obtain ⟨payload,read,write,nextQuery,_,_,_,frame⟩:=
    bulkCopyChunk_event_provenance s geometry thread environment oracle spec source destination
      chunk firstQuery piece executed
  rw [frame] at inside
  simp only [List.mem_cons,List.not_mem_nil,or_false] at inside
  rcases inside with equal | equal <;> subst event <;> exact geometry.threadId_launch thread

theorem evalBulkCopy_events_in_launch (s next : MachineState) (geometry : LaunchGeometry)
    (thread : ThreadCoord geometry) (environment : MemoryEnvironment) (oracle : Oracle)
    (spec : BulkCopyInstruction) (success : s.evalBulkCopy geometry thread environment oracle spec=.ok next)
    (prior : EventsInLaunch geometry.launch s.events) :
    EventsInLaunch geometry.launch next.events := by
  by_cases outgoing : spec.route=.ctaToGlobal
  · obtain ⟨size,source,destination,effects,query,_,transfers,frame,_⟩:=
      evalBulkCopy_outgoing_event_provenance s next geometry thread environment oracle spec outgoing success
    rw [frame]
    exact (prior.append (program_singleton_in_launch geometry thread s.instruction 0 0 _)).append
      (bulkCopyChunks_events_in_launch s geometry thread environment oracle spec source destination
        (size/16) query effects transfers)
  · obtain ⟨size,source,destination,effects,barrier,query,_,transfers,frame,_⟩:=
      evalBulkCopy_incoming_event_provenance s next geometry thread environment oracle spec outgoing success
    rw [frame]
    exact ((prior.append (program_singleton_in_launch geometry thread s.instruction 0 0 _)).append
      (bulkCopyChunks_events_in_launch s geometry thread environment oracle spec source destination
        (size/16) query effects transfers)).append
      (asynchronous_singleton_in_launch geometry thread s.instruction 0 (2*(size/16)) _)

theorem evalTma2D_events_in_launch (s next : MachineState) (geometry : LaunchGeometry)
    (thread : ThreadCoord geometry) (environment : MemoryEnvironment) (oracle : Oracle)
    (spec : Tma2DInstruction) (success : s.evalTma2D geometry thread environment oracle spec=.ok next)
    (prior : EventsInLaunch geometry.launch s.events) :
    EventsInLaunch geometry.launch next.events := by
  obtain ⟨map,barrier,descriptor,effects,query,x,y,destination,firstQuery,
    _,descriptorOK,effectsOK,frame,_⟩:=
    evalTma2D_event_provenance s next geometry thread environment oracle spec success
  intro event member
  rw [frame] at member
  simp only [tma2DEvents,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with old | ((firstIssue | descriptorIssue | descriptorEvent) | effect) | completion
  · exact prior event old
  · subst event;exact geometry.threadId_launch thread
  · subst event;exact geometry.threadId_launch thread
  · subst event
    obtain ⟨raw,access,_,_,equal⟩:=
      tensorMapRead_event_provenance s geometry thread environment spec map descriptor descriptorOK
    rw [equal]
    exact geometry.threadId_launch thread
  · have identity:=tma2DElements_async_identity s geometry thread environment oracle
      spec map x y destination query effects effectsOK event effect
    exact (event.origin.owningLaunch_of_asyncIdentity _ identity).trans (geometry.threadId_launch thread)
  · subst event;exact geometry.threadId_launch thread

theorem evalMma16816_events_in_launch (s next : MachineState) (geometry : LaunchGeometry)
    (thread : ThreadCoord geometry) (oracle : Oracle) (spec : Mma16816Instruction)
    (success : s.evalMma16816 geometry thread oracle spec=.ok next)
    (prior : EventsInLaunch geometry.launch s.events) :
    EventsInLaunch geometry.launch next.events := by
  obtain ⟨data,valid⟩:=evalMma16816_data_provenance s next geometry thread oracle spec success
  rw [valid.2.2.2.2.2.2,data.emitted_event]
  exact prior.append (program_singleton_in_launch geometry thread s.instruction 0 0 _)

theorem evalLdMatrix_events_in_launch (s next : MachineState) (geometry : LaunchGeometry)
    (thread : ThreadCoord geometry) (environment : MemoryEnvironment) (oracle : Oracle)
    (spec : LdMatrixInstruction) (success : s.evalLdMatrix geometry thread environment oracle spec=.ok next)
    (prior : EventsInLaunch geometry.launch s.events) :
    EventsInLaunch geometry.launch next.events := by
  obtain ⟨data,valid⟩:=evalLdMatrix_data_provenance s next geometry thread environment oracle spec success
  intro event member
  rw [valid.nextState,data.emitted_events] at member
  simp only [List.mem_append,List.mem_singleton] at member
  rcases member with (old | control) | reading
  · exact prior event old
  · subst event;exact geometry.threadId_launch thread
  · obtain ⟨index,inside,same⟩:=List.mem_map.mp reading
    subst event
    exact geometry.threadId_launch thread

theorem readWgmmaA_events_in_launch (s : MachineState) (geometry : LaunchGeometry)
    (thread : ThreadCoord geometry) (environment : MemoryEnvironment) (oracle : Oracle)
    (spec : WgmmaInstruction) (result : WgmmaAInputs)
    (success : s.readWgmmaA geometry thread environment oracle spec=.ok result) :
    EventsInLaunch geometry.launch result.events := by
  cases form : spec.a with
  | registers fragments=>
    simp only [readWgmmaA,form] at success
    obtain ⟨values,_,success⟩:=origin_bind_success _ _ _ success
    simp only [pure,Except.pure,Except.ok.injEq] at success
    subst result
    intro event member
    cases member
  | shared descriptor transpose=>
    simp only [readWgmmaA,form] at success
    obtain ⟨operand,_,success⟩:=origin_bind_success _ _ _ success
    obtain ⟨raw,_,success⟩:=origin_bind_success _ _ _ success
    obtain ⟨reads,_,success⟩:=origin_bind_success _ _ _ success
    simp only [pure,Except.pure,Except.ok.injEq] at success
    subst result
    intro event member
    obtain ⟨index,inside,same⟩:=List.mem_map.mp member
    subst event
    exact geometry.threadId_launch thread

theorem evalWgmma_events_in_launch (s next : MachineState) (geometry : LaunchGeometry)
    (thread : ThreadCoord geometry) (environment : MemoryEnvironment) (oracle : Oracle)
    (spec : WgmmaInstruction) (success : s.evalWgmma geometry thread environment oracle spec=.ok next)
    (prior : EventsInLaunch geometry.launch s.events) :
    EventsInLaunch geometry.launch next.events := by
  obtain ⟨data,valid⟩:=evalWgmma_data_provenance s next geometry thread environment oracle spec success
  intro event member
  rw [valid.nextState,data.emitted_events] at member
  simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with ((old | control | issue) | aRead) | bRead
  · exact prior event old
  · subst event;exact geometry.threadId_launch thread
  · subst event;exact geometry.threadId_launch thread
  · exact readWgmmaA_events_in_launch s geometry thread environment oracle spec data.a valid.aInputs event aRead
  · obtain ⟨index,inside,same⟩:=List.mem_map.mp bRead
    subst event
    exact geometry.threadId_launch thread

#print axioms evalCpAsync_events_in_launch
#print axioms evalBulkCopy_events_in_launch
#print axioms evalTma2D_events_in_launch
#print axioms evalLdMatrix_events_in_launch
#print axioms evalWgmma_events_in_launch
end MachineState
end PTX.Model
