import Common.Proof.Execution.Collectives.TmaExecutionRules
import Common.Proof.Execution.Collectives.TmaDataRules
import Common.Proof.Execution.Collectives.WgmmaReadOnlyRules

namespace PTX.Model.MachineState
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768

private theorem proxy_bind_success {α β : Type} (input : Except MachineFault α)
    (action : α → Except MachineFault β) (value : β) (h : (input >>= action)=.ok value) :
    ∃ result,input=.ok result ∧ action result=.ok value := by
  cases input with
  | error fault=>cases h
  | ok result=>exact ⟨result,rfl,h⟩

/-- All operand reads emitted by the retained WGMMA reader use the async
proxy. This classifies its actual events, not their values or visibility. -/
theorem readWgmmaA_memory_proxy (s : MachineState) (geometry : LaunchGeometry)
    (thread : ThreadCoord geometry) (environment : MemoryEnvironment) (oracle : Oracle)
    (spec : WgmmaInstruction) (result : WgmmaAInputs)
    (success : s.readWgmmaA geometry thread environment oracle spec=.ok result) :
    ∀ event∈result.events,∀ operation,event.memory?=some operation →
      operation.attributes.proxy=.async := by
  cases form : spec.a with
  | registers fragments=>
    simp only [readWgmmaA,form] at success
    obtain ⟨values,readValues,success⟩:=proxy_bind_success _ _ _ success
    simp only [pure,Except.pure,Except.ok.injEq] at success
    subst result
    intro event member
    cases member
  | shared descriptorRegister transpose=>
    simp only [readWgmmaA,form] at success
    obtain ⟨operand,readOperand,success⟩:=proxy_bind_success _ _ _ success
    obtain ⟨raw,readBits,success⟩:=proxy_bind_success _ _ _ success
    obtain ⟨reads,readValues,success⟩:=proxy_bind_success _ _ _ success
    simp only [pure,Except.pure,Except.ok.injEq] at success
    subst result
    intro event member operation memory
    obtain ⟨i,member,rfl⟩:=List.mem_map.mp member
    cases memory
    rfl

theorem WgmmaData.tensormap_in_previous {spec : WgmmaInstruction} (data : WgmmaData spec)
    (s next : MachineState) (geometry : LaunchGeometry) (thread : ThreadCoord geometry)
    (environment : MemoryEnvironment) (oracle : Oracle)
    (valid : data.Valid s next geometry thread environment oracle)
    (event : Event SymbolicByte) (operation : MemoryOperation SymbolicByte)
    (member : event∈next.events) (memory : event.memory?=some operation)
    (proxy : operation.attributes.proxy=.tensormap) : event∈s.events := by
  rw [valid.nextState,data.emitted_events] at member
  simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with ((old | op | issue) | aRead) | bRead
  · exact old
  · subst event;cases memory
  · subst event;cases memory
  · have actual:=readWgmmaA_memory_proxy s geometry thread environment oracle spec data.a
      valid.aInputs event aRead operation memory
    rw [actual] at proxy
    cases proxy
  · obtain ⟨i,here,rfl⟩:=List.mem_map.mp bRead
    cases memory
    cases proxy

/-- TMA data effects use the async proxy. The descriptor event is separate,
and cannot be confused with one of these returned element effects. -/
theorem tma2DElements_memory_proxy
    (state : MachineState) (geometry : LaunchGeometry) (thread : ThreadCoord geometry)
    (environment : MemoryEnvironment) (oracle : Oracle) (spec : Tma2DInstruction)
    (map : TensorMap2D) (x y : Int) (destination : BitVec 64)
    {firstDataQuery : Nat} (query : Nat) (events : List (Event SymbolicByte))
    (success : state.tma2DElements geometry thread environment oracle spec map x y destination
      firstDataQuery=.ok (query,events))
    (event : Event SymbolicByte) (operation : MemoryOperation SymbolicByte)
    (member : event∈events) (memoryHere : event.memory?=some operation) :
    operation.attributes.proxy=.async := by
  obtain ⟨element,q,reversed,n,piece,bound,step,here⟩:=
    tma2DElements_event_provenance state geometry thread environment oracle
      spec map x y destination query events success event member
  cases source : map.sourceByte x y (element%map.boxWidth) (element/map.boxWidth) with
  | none=>
    obtain ⟨actual,made,next,pieces⟩:=
      tmaElementStep_oob_provenance state geometry thread environment oracle
        spec map x y destination q n element reversed (piece::reversed) source step
    rw [(List.cons.inj pieces).1] at here
    have equal:=List.mem_singleton.mp here
    subst event
    cases memoryHere
    rfl
  | some sourceAddress=>
    obtain ⟨payload,readAccess,writeAccess,readPayload,readMade,writeMade,next,pieces⟩:=
      tmaElementStep_inbounds_provenance state geometry thread environment oracle
        spec map x y destination q n element sourceAddress reversed (piece::reversed) source step
    rw [(List.cons.inj pieces).1] at here
    simp only [List.mem_cons,List.not_mem_nil,or_false] at here
    rcases here with rfl | rfl
    all_goals cases memoryHere;rfl

#print axioms readWgmmaA_memory_proxy
#print axioms WgmmaData.tensormap_in_previous
#print axioms tma2DElements_memory_proxy
end PTX.Model.MachineState
