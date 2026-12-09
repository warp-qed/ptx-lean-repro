import Common.Proof.Execution.Collectives.TmaBarrierEventRules
import Common.Proof.Execution.Collectives.WgmmaBarrierEventRules
namespace PTX.Model
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768

/-- Proof-only inventory of actual mbarrier-owned async issues, retaining the entire original event. It adds no ordering or admission rule. -/
def Event.bulkIssueOnly? (event : Event SymbolicByte) : Option (Event SymbolicByte):=
  match event.kind with
  | .asyncIssue record=>match record.completion with | .mbarrier ..=>some event | _=>none
  | _=>none

def bulkIssueEvents (events : List (Event SymbolicByte)) : List (Event SymbolicByte):=
  events.filterMap Event.bulkIssueOnly?

theorem bulkIssueEvents_append (first last : List (Event SymbolicByte)) :
    bulkIssueEvents (first++last)=bulkIssueEvents first++bulkIssueEvents last:=List.filterMap_append

theorem bulkIssueEvents_empty_of_memory (events : List (Event SymbolicByte))
    (memory : ∀ event∈events,∃ operation,event.kind=.memory operation) : bulkIssueEvents events=[]:=by
  apply List.filterMap_eq_nil_iff.mpr
  intro event member
  obtain ⟨operation,kind⟩:=memory event member
  simp [Event.bulkIssueOnly?,kind]

namespace MachineState
/-- A real successful TMA adds one mbarrier-owned issue. Its map and object come from the actual evaluator. -/
theorem evalTma2D_bulk_issue_projection (s next : MachineState) (geometry : LaunchGeometry)
    (thread : ThreadCoord geometry) (memory : MemoryEnvironment) (O : Oracle) (spec : Tma2DInstruction)
    (success : s.evalTma2D geometry thread memory O spec=.ok next) :
    ∃ (map : TensorMap2D) (barrier : ByteAddress),
      (∃ address firstDataQuery,
        s.memoryPointer geometry thread spec.tensorMap=.ok address ∧
        readTensorMapInput memory (geometry.threadId thread) O s.query .generic address=
          .ok (map,firstDataQuery)) ∧
      s.mbarrierAddress geometry thread memory
        ⟨spec.barrierSpace,spec.barrier,.release,.cluster,
          .completeTx (.immediate (.bits 32 (BitVec.ofNat 32 map.transferBytes)))⟩=.ok barrier ∧
      bulkIssueEvents next.events=bulkIssueEvents s.events++
        [⟨.program ⟨geometry.threadId thread,s.instruction,0,0⟩,
          .asyncIssue ⟨⟨geometry.threadId thread,s.instruction,0⟩,.mbarrier barrier map.transferBytes⟩⟩]:=by
  obtain ⟨map,x,y,destination,barrier,descriptor,effects,query,firstDataQuery,
    mapRead,xRead,yRead,destinationRead,barrierRead,descriptorRead,data,events,queries⟩:=
    evalTma2D_inputs_and_data_provenance s next geometry thread memory O spec success
  obtain ⟨raw,access,pointer,read,descriptorEq⟩:=tensorMapRead_event_provenance s geometry thread memory
    spec map descriptor descriptorRead
  have empty:=bulkIssueEvents_empty_of_memory effects
    (tma2DElements_effect_memory s geometry thread memory O spec map x.toInt y.toInt destination query effects data)
  refine ⟨map,barrier,by obtain ⟨address,pointer,input⟩:=mapRead;exact ⟨address,firstDataQuery,pointer,input⟩,barrierRead,?_⟩
  rw [events]
  simp only [tma2DEvents,bulkIssueEvents_append,empty,List.append_nil]
  simp [bulkIssueEvents,Event.bulkIssueOnly?,descriptorEq]

theorem WgmmaData.bulk_issue_projection {spec : WgmmaInstruction} (data : WgmmaData spec)
    (s next : MachineState) (geometry : LaunchGeometry) (thread : ThreadCoord geometry)
    (memory : MemoryEnvironment) (O : Oracle)
    (valid : data.Valid s next geometry thread memory O) :
    bulkIssueEvents next.events=bulkIssueEvents s.events:=by
  have aEmpty:=bulkIssueEvents_empty_of_memory data.a.events
    (readWgmmaA_memory_events s geometry thread memory O spec data.a valid.aInputs)
  have bEmpty : bulkIssueEvents (data.bEvents s geometry thread)=[]:=by
    apply bulkIssueEvents_empty_of_memory
    intro event member
    obtain ⟨i,here,rfl⟩:=List.mem_map.mp member
    exact ⟨_,rfl⟩
  rw [valid.nextState,data.emitted_events]
  simp only [bulkIssueEvents_append,aEmpty,bEmpty,List.append_nil]
  simp [bulkIssueEvents,Event.bulkIssueOnly?,WgmmaData.operation,WgmmaData.issue]
end MachineState
#print axioms bulkIssueEvents_append
#print axioms bulkIssueEvents_empty_of_memory
#print axioms MachineState.evalTma2D_bulk_issue_projection
#print axioms MachineState.WgmmaData.bulk_issue_projection
end PTX.Model
