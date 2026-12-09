import Common.Proof.Execution.Collectives.AsyncIdentityBuilderRules
import Common.Proof.Execution.Collectives.TmaProgramEventRules
namespace PTX.Model
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768
namespace MachineState

theorem tmaElementStep_async_identity (s : MachineState) (geometry : LaunchGeometry)
    (thread : ThreadCoord geometry) (memory : MemoryEnvironment) (oracle : Oracle)
    (spec : Tma2DInstruction) (map : TensorMap2D) (x y : Int) (destination : BitVec 64)
    (query nextQuery element : Nat) (reversed : List (List (Event SymbolicByte)))
    (piece : List (Event SymbolicByte))
    (success : s.tmaElementStep geometry thread memory oracle spec map x y destination
      (query,reversed) element=.ok (nextQuery,piece::reversed)) :
    ∀ event∈piece,event.origin.asyncIdentity?=some ⟨geometry.threadId thread,s.instruction,0⟩:=by
  intro event member
  cases source : map.sourceByte x y (element%map.boxWidth) (element/map.boxWidth) with
  | none=>
    obtain ⟨write,access,nextQueryEq,pieces⟩:=tmaElementStep_oob_provenance s geometry thread memory oracle
      spec map x y destination query nextQuery element reversed (piece::reversed) source success
    rw [(List.cons.inj pieces).1] at member
    rw [List.mem_singleton.mp member]
    rfl
  | some address=>
    obtain ⟨payload,read,write,readPayload,readAccess,writeAccess,nextQueryEq,pieces⟩:=
      tmaElementStep_inbounds_provenance s geometry thread memory oracle spec map x y destination
        query nextQuery element address reversed (piece::reversed) source success
    rw [(List.cons.inj pieces).1] at member
    simp only [List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl | rfl <;> rfl

theorem tma2DElements_async_identity (s : MachineState) (geometry : LaunchGeometry)
    (thread : ThreadCoord geometry) (memory : MemoryEnvironment) (oracle : Oracle)
    (spec : Tma2DInstruction) (map : TensorMap2D) (x y : Int) (destination : BitVec 64) {firstDataQuery : Nat}
    (query : Nat) (effects : List (Event SymbolicByte))
    (success : s.tma2DElements geometry thread memory oracle spec map x y destination firstDataQuery=.ok (query,effects)) :
    ∀ event∈effects,event.origin.asyncIdentity?=some ⟨geometry.threadId thread,s.instruction,0⟩:=by
  intro event member
  obtain ⟨element,q,reversed,n,piece,bound,step,here⟩:=
    tma2DElements_event_provenance s geometry thread memory oracle spec map x y destination query effects
      success event member
  exact tmaElementStep_async_identity s geometry thread memory oracle spec map x y destination
    q n element reversed piece step event here
end MachineState

theorem tma2DEvents_async_provenance (issuer : ThreadId) (instruction : Nat) (barrier : ByteAddress)
    (map : TensorMap2D) (access : MemoryAccess SymbolicByte) (effects : List (Event SymbolicByte))
    (dataIdentity : ∀ event∈effects,event.origin.asyncIdentity?=some ⟨issuer,instruction,0⟩) :
    AsyncIdentityProvenance (tma2DEvents issuer instruction barrier map
      ⟨.asynchronous issuer instruction 1 0,
        .memory ⟨.gpuThread issuer,.load,⟨.weak,none,.tensormap⟩,some access,none⟩⟩ effects):=by
  let issues : List (ProgramPoint×AsyncIssueRecord):=
    [(⟨issuer,instruction,0,0⟩,⟨⟨issuer,instruction,0⟩,.mbarrier barrier map.transferBytes⟩),
     (⟨issuer,instruction,1,0⟩,⟨⟨issuer,instruction,1⟩,.group .bulkCopy⟩)]
  let descriptor : Event SymbolicByte:=⟨.asynchronous issuer instruction 1 0,
    .memory ⟨.gpuThread issuer,.load,⟨.weak,none,.tensormap⟩,some access,none⟩⟩
  let completion : Event SymbolicByte:=⟨.asynchronous issuer instruction 0 (2*map.elements+1),
    .mbarrier ⟨barrier,.release,.cluster,.update (.completeTx map.transferBytes) none⟩⟩
  let asynchronous:=[descriptor]++effects++[completion]
  have effectsIdentity : ∀ event∈asynchronous,∃ identity,event.origin.asyncIdentity?=some identity:=by
    intro event member
    simp only [asynchronous,List.mem_append,List.mem_singleton] at member
    rcases member with (rfl | data) | rfl
    · exact ⟨_,rfl⟩
    · exact ⟨_,dataIdentity event data⟩
    · exact ⟨_,rfl⟩
  have provenance:=AsyncIdentityProvenance.issues_and_effects issues asynchronous
    (by
      intro point record member
      simp only [issues,List.mem_cons,List.not_mem_nil,or_false] at member
      rcases member with equal | equal <;> cases equal <;> exact ⟨rfl,rfl⟩)
    (by
      intro point actual first last left right same
      simp only [issues,List.mem_cons,List.not_mem_nil,or_false] at left right
      rcases left with left | left <;> rcases right with right | right
      all_goals cases left;cases right
      · rfl
      · cases same
      · cases same
      · rfl)
    (no_issue_of_async_origin asynchronous effectsIdentity)
    (by
      intro event member identity origin
      simp only [asynchronous,List.mem_append,List.mem_singleton] at member
      rcases member with (rfl | data) | rfl
      · have equal:=Option.some.inj origin
        exact ⟨⟨issuer,instruction,1,0⟩,⟨⟨issuer,instruction,1⟩,.group .bulkCopy⟩,by simp [issues],equal⟩
      · have equal:=Option.some.inj ((dataIdentity event data).symm.trans origin)
        exact ⟨⟨issuer,instruction,0,0⟩,⟨⟨issuer,instruction,0⟩,.mbarrier barrier map.transferBytes⟩,by simp [issues],equal⟩
      · have equal:=Option.some.inj origin
        exact ⟨⟨issuer,instruction,0,0⟩,⟨⟨issuer,instruction,0⟩,.mbarrier barrier map.transferBytes⟩,by simp [issues],equal⟩)
  simpa only [issueEvents,issues,asynchronous,descriptor,completion,tma2DEvents,
    List.map_cons,List.map_nil,List.cons_append,List.nil_append,List.append_assoc] using provenance


namespace MachineState
theorem async_identity_after_tma (s next : MachineState) (geometry : LaunchGeometry)
    (thread : ThreadCoord geometry) (memory : MemoryEnvironment) (O : Oracle) (spec : Tma2DInstruction)
    (points : StateProgramIdentity (geometry.threadId thread) s)
    (property : AsyncIdentityProvenance s.events)
    (success : s.evalTma2D geometry thread memory O spec=.ok next) :
    AsyncIdentityProvenance next.events:=by
  obtain ⟨map,x,y,destination,barrier,descriptor,effects,query,firstDataQuery,
    mapRead,xRead,yRead,destinationRead,barrierRead,descriptorRead,data,events,queries⟩:=
    evalTma2D_inputs_and_data_provenance s next geometry thread memory O spec success
  obtain ⟨raw,access,pointer,read,descriptorEq⟩:=tensorMapRead_event_provenance s geometry thread memory
    spec map descriptor descriptorRead
  have dataIdentity:=tma2DElements_async_identity s geometry thread memory O spec map x.toInt y.toInt destination query effects data
  have noEffectIssue:=no_issue_of_async_origin effects (by intro event member;exact ⟨_,dataIdentity event member⟩)
  rw [events,descriptorEq]
  apply AsyncIdentityProvenance.append_at_state s _ (geometry.threadId thread) points property
  · exact tma2DEvents_async_provenance _ _ _ _ access effects dataIdentity
  · intro point record member
    have noEffect : ¬(⟨.program point,.asyncIssue record⟩:Event SymbolicByte)∈effects:=noEffectIssue point record
    simp only [IssueIn,tma2DEvents,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with ((first | second | descriptor) | effect) | completion
    · cases first;rfl
    · cases second;rfl
    · cases descriptor
    · exact False.elim (noEffect effect)
    · cases completion
end MachineState
#print axioms MachineState.async_identity_after_tma
#print axioms MachineState.tmaElementStep_async_identity
#print axioms MachineState.tma2DElements_async_identity
#print axioms tma2DEvents_async_provenance
end PTX.Model
