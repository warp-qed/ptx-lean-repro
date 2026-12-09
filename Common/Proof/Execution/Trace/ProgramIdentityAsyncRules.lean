import Common.Proof.Execution.Trace.ProgramIdentityRules
import Common.Proof.Execution.Collectives.TmaProgramEventRules
import Common.Proof.Execution.Collectives.WgmmaInputShapeRules
import Common.Proof.Execution.Trace.InstructionClockRules
namespace PTX.Model
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768

theorem programPoints_empty_of_no_program (events : List (Event SymbolicByte))
    (none : ∀ event∈events,event.programPoint=none) : programPoints events=[]:=
  List.filterMap_eq_nil_iff.mpr none

namespace MachineState
/-- Real TMA input/data/completion events remain on asynchronous origins;
only its two actual issue records introduce program identities. -/
theorem program_identity_after_tma (s next : MachineState) (geometry : LaunchGeometry)
    (thread : ThreadCoord geometry) (memory : MemoryEnvironment) (O : Oracle) (spec : Tma2DInstruction)
    (property : StateProgramIdentity (geometry.threadId thread) s)
    (success : s.evalTma2D geometry thread memory O spec=.ok next) :
    StateProgramIdentity (geometry.threadId thread) next:=by
  obtain ⟨map,x,y,destination,barrier,descriptor,effects,query,firstDataQuery,
    mapRead,xRead,yRead,destinationRead,barrierRead,descriptorRead,data,events,queries⟩:=
    evalTma2D_inputs_and_data_provenance s next geometry thread memory O spec success
  obtain ⟨raw,access,pointer,read,descriptorEq⟩:=tensorMapRead_event_provenance s geometry thread memory
    spec map descriptor descriptorRead
  let fresh:=tma2DEvents (geometry.threadId thread) s.instruction barrier map descriptor effects
  have empty:=programPoints_empty_of_no_program effects
    (tma2DElements_no_program s geometry thread memory O spec map x.toInt y.toInt destination query effects data)
  have projected : programPoints fresh=
      [⟨geometry.threadId thread,s.instruction,0,0⟩,⟨geometry.threadId thread,s.instruction,1,0⟩]:=by
    simp only [fresh,tma2DEvents,programPoints_append,empty]
    simp [programPoints,descriptorEq,Event.programPoint,EventOrigin.programPoint]
  have clock:=evalTma2D_instruction s next geometry thread memory O spec success
  have eventsEq : next.events=s.events++fresh:=events
  apply state_program_identity_append (geometry.threadId thread) s next fresh eventsEq (by omega) property
  · rw [projected]
    simp [ProgramPoint.mk.injEq]
  · intro point member
    rw [projected] at member
    simp only [List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl | rfl <;> rfl
  · intro point member
    rw [projected] at member
    simp only [List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl | rfl <;> exact Nat.le_refl _
  · intro point member
    rw [projected] at member
    simp only [List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl | rfl <;> change s.instruction<next.instruction <;> omega
  · intro event member point use equal
    have origin : event.origin=.program point:=by rw [equal]
    have pointMember : point∈programPoints fresh:=List.mem_filterMap.mpr
      ⟨event,member,by simp [Event.programPoint,origin,EventOrigin.programPoint]⟩
    rw [projected] at pointMember
    simp only [List.mem_cons,List.not_mem_nil,or_false] at pointMember
    have pointClock : point.instruction=s.instruction:=by rcases pointMember with rfl | rfl <;> rfl
    have inNext : event∈next.events:=by rw [eventsEq];exact List.mem_append_right _ member
    rcases evalTma2D_program_events s next geometry thread memory O spec success event inNext point origin
      with old | ⟨record,kind⟩
    · have oldPoint : point∈programPoints s.events:=List.mem_filterMap.mpr
        ⟨event,old,by simp [Event.programPoint,origin,EventOrigin.programPoint]⟩
      have before:=property.before point oldPoint
      omega
    · rw [equal] at kind
      cases kind

/-- WGMMA memory inputs have no program point;its actual operation and
issue records have distinct slots even though they share the same phase. -/
theorem WgmmaData.program_identity {spec : WgmmaInstruction} (data : WgmmaData spec)
    (s next : MachineState) (geometry : LaunchGeometry) (thread : ThreadCoord geometry)
    (memory : MemoryEnvironment) (O : Oracle) (property : StateProgramIdentity (geometry.threadId thread) s)
    (valid : data.Valid s next geometry thread memory O) : StateProgramIdentity (geometry.threadId thread) next:=by
  let fresh:=[data.operation s geometry thread,WgmmaData.issue s geometry thread]++data.a.events++data.bEvents s geometry thread
  have aEmpty:=programPoints_empty_of_no_program data.a.events
    (readWgmmaA_form s geometry thread memory O spec data.a valid.aInputs).2
  have bEmpty : programPoints (data.bEvents s geometry thread)=[]:=by
    apply programPoints_empty_of_no_program
    intro event member
    obtain ⟨i,here,rfl⟩:=List.mem_map.mp member
    rfl
  have projected : programPoints fresh=
      [⟨geometry.threadId thread,s.instruction,0,0⟩,⟨geometry.threadId thread,s.instruction,1,0⟩]:=by
    simp only [fresh,programPoints_append,aEmpty,bEmpty,List.append_nil]
    simp [programPoints,WgmmaData.operation,WgmmaData.issue,Event.programPoint,EventOrigin.programPoint]
  have eventsEq : next.events=s.events++fresh:=by
    rw [valid.nextState,data.emitted_events]
    simp only [fresh,List.append_assoc]
  have evaluation:=evalWgmma_of_data s next geometry thread memory O spec data valid
  have clock:=evalWgmma_instruction s next geometry thread memory O spec evaluation
  apply state_program_identity_append (geometry.threadId thread) s next fresh eventsEq (by omega) property
  · rw [projected]
    simp [ProgramPoint.mk.injEq]
  · intro point member
    rw [projected] at member
    simp only [List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl | rfl <;> rfl
  · intro point member
    rw [projected] at member
    simp only [List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl | rfl <;> exact Nat.le_refl _
  · intro point member
    rw [projected] at member
    simp only [List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl | rfl <;> change s.instruction<next.instruction <;> omega
  · intro event member point use equal
    have origin : event.origin=.program point:=by rw [equal]
    have pointMember : point∈programPoints fresh:=List.mem_filterMap.mpr
      ⟨event,member,by simp [Event.programPoint,origin,EventOrigin.programPoint]⟩
    rw [projected] at pointMember
    simp only [List.mem_cons,List.not_mem_nil,or_false] at pointMember
    have pointClock : point.instruction=s.instruction:=by rcases pointMember with rfl | rfl <;> rfl
    have inNext : event∈next.events:=by rw [eventsEq];exact List.mem_append_right _ member
    rcases data.program_events s next geometry thread memory O valid event inNext point origin with old | operation | issue
    · have oldPoint : point∈programPoints s.events:=List.mem_filterMap.mpr
        ⟨event,old,by simp [Event.programPoint,origin,EventOrigin.programPoint]⟩
      have before:=property.before point oldPoint
      omega
    · rw [operation] at equal;cases equal
    · rw [issue] at equal;cases equal

#print axioms program_identity_after_tma
#print axioms WgmmaData.program_identity
end MachineState
#print axioms programPoints_empty_of_no_program
end PTX.Model
