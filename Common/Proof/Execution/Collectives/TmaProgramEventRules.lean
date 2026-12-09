import Common.Proof.Execution.Collectives.TmaDataRules
import Common.Proof.Execution.Collectives.TmaExecutionRules
namespace PTX.Model.MachineState
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768

theorem tmaElementStep_no_program (s : MachineState) (geometry : LaunchGeometry)
    (thread : ThreadCoord geometry) (memory : MemoryEnvironment) (oracle : Oracle)
    (spec : Tma2DInstruction) (map : TensorMap2D) (x y : Int) (destination : BitVec 64)
    (query nextQuery element : Nat) (reversed : List (List (Event SymbolicByte)))
    (piece : List (Event SymbolicByte))
    (success : s.tmaElementStep geometry thread memory oracle spec map x y destination
      (query,reversed) element=.ok (nextQuery,piece::reversed)) :
    ∀ event∈piece,event.programPoint=none := by
  intro event member
  cases source : map.sourceByte x y (element%map.boxWidth) (element/map.boxWidth) with
  | none=>
    obtain ⟨write,access,nextQueryEq,pieces⟩:=tmaElementStep_oob_provenance s geometry thread memory oracle
      spec map x y destination query nextQuery element reversed (piece::reversed) source success
    have headEq:=(List.cons.inj pieces).1
    rw [headEq] at member
    have eventEq:=List.mem_singleton.mp member
    subst event
    rfl
  | some address=>
    obtain ⟨payload,read,write,readPayload,readAccess,writeAccess,nextQueryEq,pieces⟩:=
      tmaElementStep_inbounds_provenance s geometry thread memory oracle spec map x y destination
        query nextQuery element address reversed (piece::reversed) source success
    have headEq:=(List.cons.inj pieces).1
    rw [headEq] at member
    simp only [List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl | rfl <;> rfl

theorem tma2DElements_no_program (s : MachineState) (geometry : LaunchGeometry)
    (thread : ThreadCoord geometry) (memory : MemoryEnvironment) (oracle : Oracle)
    (spec : Tma2DInstruction) (map : TensorMap2D) (x y : Int) (destination : BitVec 64)
    {firstDataQuery : Nat} (query : Nat) (effects : List (Event SymbolicByte))
    (success : s.tma2DElements geometry thread memory oracle spec map x y destination firstDataQuery=.ok (query,effects)) :
    ∀ event∈effects,event.programPoint=none := by
  intro event member
  obtain ⟨element,q,reversed,n,piece,bound,step,here⟩:=
    tma2DElements_event_provenance s geometry thread memory oracle spec map x y destination query effects
      success event member
  exact tmaElementStep_no_program s geometry thread memory oracle spec map x y destination
    q n element reversed piece step event here

/-- TMA's new program-agent events are async issues. Descriptor/data and
complete-tx events remain on their actual asynchronous agents. -/
theorem evalTma2D_program_events (s next : MachineState) (geometry : LaunchGeometry)
    (thread : ThreadCoord geometry) (memory : MemoryEnvironment) (oracle : Oracle)
    (spec : Tma2DInstruction)
    (success : s.evalTma2D geometry thread memory oracle spec=.ok next)
    (event : Event SymbolicByte) (member : event∈next.events)
    (point : ProgramPoint) (origin : event.origin=.program point) :
    event∈s.events ∨ ∃ record,event.kind=.asyncIssue record := by
  obtain ⟨map,barrier,descriptor,effects,query,x,y,destination,firstDataQuery,mapRead,descriptorRead,data,events,queries⟩:=
    evalTma2D_event_provenance s next geometry thread memory oracle spec success
  rw [events] at member
  rcases List.mem_append.mp member with old | fresh
  · exact Or.inl old
  · simp only [tma2DEvents,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at fresh
    rcases fresh with ((issue | descriptorIssue | descriptorHere) | effect) | completion
    · subst event;exact Or.inr ⟨_,rfl⟩
    · subst event;exact Or.inr ⟨_,rfl⟩
    · subst event
      obtain ⟨raw,access,pointer,read,descriptorEq⟩:=
        tensorMapRead_event_provenance s geometry thread memory spec map descriptor descriptorRead
      rw [descriptorEq] at origin
      cases origin
    · have noProgram:=tma2DElements_no_program s geometry thread memory oracle spec map x y destination
        query effects data event effect
      have programHere : event.programPoint=some point := by
        simp [Event.programPoint,origin,EventOrigin.programPoint]
      rw [noProgram] at programHere
      cases programHere
    · subst event
      cases origin

#print axioms tmaElementStep_no_program
#print axioms tma2DElements_no_program
#print axioms evalTma2D_program_events
end PTX.Model.MachineState
