import Common.Proof.Execution.Collectives.TmaBarrierEventRules
import Common.Proof.Execution.Collectives.WgmmaBarrierEventRules
namespace PTX.Model
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768

/-- Proof-only actual WGMMA collective control inventory. Full origin and control record are retained; no new event or synchronization edge is added. -/
def Event.wgmmaControlOnly? (event : Event SymbolicByte) : Option (Event SymbolicByte):=
  match event.kind with | .wgmmaControl _=>some event | _=>none

def wgmmaControlEvents (events : List (Event SymbolicByte)) : List (Event SymbolicByte):=
  events.filterMap Event.wgmmaControlOnly?

theorem wgmmaControlEvents_append (first last : List (Event SymbolicByte)) :
    wgmmaControlEvents (first++last)=wgmmaControlEvents first++wgmmaControlEvents last:=List.filterMap_append

theorem wgmmaControlEvents_empty_of_memory (events : List (Event SymbolicByte))
    (memory : ∀ event∈events,∃ operation,event.kind=.memory operation) : wgmmaControlEvents events=[]:=by
  apply List.filterMap_eq_nil_iff.mpr
  intro event member
  obtain ⟨operation,kind⟩:=memory event member
  simp [Event.wgmmaControlOnly?,kind]

namespace MachineState
/-- A successful TMA never fabricates WGMMA collective controls. -/
theorem evalTma2D_wgmma_control_projection (s next : MachineState) (geometry : LaunchGeometry)
    (thread : ThreadCoord geometry) (memory : MemoryEnvironment) (O : Oracle) (spec : Tma2DInstruction)
    (success : s.evalTma2D geometry thread memory O spec=.ok next) :
    wgmmaControlEvents next.events=wgmmaControlEvents s.events:=by
  obtain ⟨map,x,y,destination,barrier,descriptor,effects,query,firstDataQuery,
    mapRead,xRead,yRead,destinationRead,barrierRead,descriptorRead,data,events,queries⟩:=
    evalTma2D_inputs_and_data_provenance s next geometry thread memory O spec success
  obtain ⟨raw,access,pointer,read,descriptorEq⟩:=tensorMapRead_event_provenance s geometry thread memory
    spec map descriptor descriptorRead
  have empty:=wgmmaControlEvents_empty_of_memory effects
    (tma2DElements_effect_memory s geometry thread memory O spec map x.toInt y.toInt destination query effects data)
  rw [events]
  simp only [tma2DEvents,wgmmaControlEvents_append,empty,List.append_nil]
  simp [wgmmaControlEvents,Event.wgmmaControlOnly?,descriptorEq]

theorem WgmmaData.wgmma_control_projection {spec : WgmmaInstruction} (data : WgmmaData spec)
    (s next : MachineState) (geometry : LaunchGeometry) (thread : ThreadCoord geometry)
    (memory : MemoryEnvironment) (O : Oracle)
    (valid : data.Valid s next geometry thread memory O) :
    wgmmaControlEvents next.events=wgmmaControlEvents s.events:=by
  have aEmpty:=wgmmaControlEvents_empty_of_memory data.a.events
    (readWgmmaA_memory_events s geometry thread memory O spec data.a valid.aInputs)
  have bEmpty : wgmmaControlEvents (data.bEvents s geometry thread)=[]:=by
    apply wgmmaControlEvents_empty_of_memory
    intro event member
    obtain ⟨i,here,rfl⟩:=List.mem_map.mp member
    exact ⟨_,rfl⟩
  rw [valid.nextState,data.emitted_events]
  simp only [wgmmaControlEvents_append,aEmpty,bEmpty,List.append_nil]
  simp [wgmmaControlEvents,Event.wgmmaControlOnly?,WgmmaData.operation,WgmmaData.issue]
end MachineState
#print axioms wgmmaControlEvents_append
#print axioms wgmmaControlEvents_empty_of_memory
#print axioms MachineState.evalTma2D_wgmma_control_projection
#print axioms MachineState.WgmmaData.wgmma_control_projection
end PTX.Model
