import Common.Proof.Execution.Collectives.TmaDataRules
import Common.Proof.Execution.Collectives.TmaExecutionRules

namespace PTX.Model.MachineState
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768

/-- Every actual element effect is memory data, including OOB zero stores.
In particular, element enumeration cannot introduce a barrier lifecycle event. -/
theorem tmaElementStep_effect_memory (s : MachineState) (geometry : LaunchGeometry)
    (thread : ThreadCoord geometry) (memory : MemoryEnvironment) (oracle : Oracle)
    (spec : Tma2DInstruction) (map : TensorMap2D) (x y : Int) (destination : BitVec 64)
    (query nextQuery element : Nat) (reversed : List (List (Event SymbolicByte)))
    (piece : List (Event SymbolicByte))
    (success : s.tmaElementStep geometry thread memory oracle spec map x y destination
      (query,reversed) element=.ok (nextQuery,piece::reversed)) :
    ∀ event∈piece,∃ operation,event.kind=.memory operation := by
  intro event member
  cases source : map.sourceByte x y (element%map.boxWidth) (element/map.boxWidth) with
  | none=>
    obtain ⟨write,access,nextQueryEq,pieces⟩:=tmaElementStep_oob_provenance s geometry thread memory oracle
      spec map x y destination query nextQuery element reversed (piece::reversed) source success
    have headEq:=(List.cons.inj pieces).1
    rw [headEq] at member
    have eventEq:=List.mem_singleton.mp member
    subst event
    exact ⟨_,rfl⟩
  | some address=>
    obtain ⟨payload,read,write,readPayload,readAccess,writeAccess,nextQueryEq,pieces⟩:=
      tmaElementStep_inbounds_provenance s geometry thread memory oracle spec map x y destination
        query nextQuery element address reversed (piece::reversed) source success
    have headEq:=(List.cons.inj pieces).1
    rw [headEq] at member
    simp only [List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl | rfl <;> exact ⟨_,rfl⟩

theorem tma2DElements_effect_memory (s : MachineState) (geometry : LaunchGeometry)
    (thread : ThreadCoord geometry) (memory : MemoryEnvironment) (oracle : Oracle)
    (spec : Tma2DInstruction) (map : TensorMap2D) (x y : Int) (destination : BitVec 64) {firstDataQuery : Nat}
    (query : Nat) (effects : List (Event SymbolicByte))
    (success : s.tma2DElements geometry thread memory oracle spec map x y destination firstDataQuery=.ok (query,effects)) :
    ∀ event∈effects,∃ operation,event.kind=.memory operation := by
  intro event member
  obtain ⟨element,q,reversed,n,piece,bound,step,here⟩:=
    tma2DElements_event_provenance s geometry thread memory oracle spec map x y destination query effects
      success event member
  exact tmaElementStep_effect_memory s geometry thread memory oracle spec map x y destination
    q n element reversed piece step event here

/-- A new barrier event from a successful TMA is precisely that issue's
asynchronous complete-tx. Its object comes from the real barrier operand,
its count from the actual fixed/ordinary descriptor, and its origin from the real dynamic
instruction. No phase matching or desired input value is assumed. -/
theorem evalTma2D_mbarrier_event_provenance (s next : MachineState) (geometry : LaunchGeometry)
    (thread : ThreadCoord geometry) (memory : MemoryEnvironment) (oracle : Oracle)
    (spec : Tma2DInstruction)
    (success : s.evalTma2D geometry thread memory oracle spec=.ok next)
    (event : Event SymbolicByte) (member : event∈next.events)
    (record : MBarrierRecord) (kind : event.kind=.mbarrier record) :
    event∈s.events ∨ ∃ (map : TensorMap2D) (barrier : ByteAddress),
      (∃ address firstDataQuery,
        s.memoryPointer geometry thread spec.tensorMap=.ok address ∧
        readTensorMapInput memory (geometry.threadId thread) oracle s.query .generic address=
          .ok (map,firstDataQuery)) ∧
      s.mbarrierAddress geometry thread memory
        ⟨spec.barrierSpace,spec.barrier,.release,.cluster,
          .completeTx (.immediate (.bits 32 (BitVec.ofNat 32 map.transferBytes)))⟩=.ok barrier ∧
      event=⟨.asynchronous (geometry.threadId thread) s.instruction 0 (2*map.elements+1),
        .mbarrier ⟨barrier,.release,.cluster,.update (.completeTx map.transferBytes) none⟩⟩ := by
  obtain ⟨map,x,y,destination,barrier,descriptor,effects,query,firstDataQuery,
    mapRead,xRead,yRead,destinationRead,barrierRead,descriptorRead,data,events,queries⟩:=
    evalTma2D_inputs_and_data_provenance s next geometry thread memory oracle spec success
  rw [events] at member
  rcases List.mem_append.mp member with old | fresh
  · exact Or.inl old
  · simp only [tma2DEvents,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at fresh
    rcases fresh with ((issue | descriptorIssue | descriptorHere) | effect) | completion
    · subst event
      cases kind
    · subst event
      cases kind
    · subst event
      obtain ⟨raw,access,pointer,read,descriptorEq⟩:=
        tensorMapRead_event_provenance s geometry thread memory spec map descriptor descriptorRead
      rw [descriptorEq] at kind
      cases kind
    · obtain ⟨operation,form⟩:=tma2DElements_effect_memory s geometry thread memory oracle spec map
        x.toInt y.toInt destination query effects data event effect
      rw [form] at kind
      cases kind
    · exact Or.inr ⟨map,barrier,by obtain ⟨address,pointer,input⟩:=mapRead;exact ⟨address,firstDataQuery,pointer,input⟩,barrierRead,completion⟩

#print axioms tmaElementStep_effect_memory
#print axioms tma2DElements_effect_memory
#print axioms evalTma2D_mbarrier_event_provenance
end PTX.Model.MachineState
