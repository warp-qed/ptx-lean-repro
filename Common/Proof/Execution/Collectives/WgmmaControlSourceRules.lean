import Common.Proof.Execution.Collectives.WgmmaControlProjectionRules
import Common.PTX.MemoryModel.Protocols.WgmmaControl
namespace PTX.Model
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768

theorem mem_wgmmaControlEvents (events : List (Event SymbolicByte)) (event : Event SymbolicByte) :
    event∈wgmmaControlEvents events ↔ event∈events ∧ ∃ record,event.kind=.wgmmaControl record:=by
  constructor
  · intro member
    obtain ⟨actual,here,projected⟩:=List.mem_filterMap.mp member
    cases kind : actual.kind <;> simp [Event.wgmmaControlOnly?,kind] at projected
    all_goals subst event;exact ⟨here,_,kind⟩
  · rintro ⟨member,record,kind⟩
    exact List.mem_filterMap.mpr ⟨event,member,by simp [Event.wgmmaControlOnly?,kind]⟩

namespace ExecutionGraph
universe u
variable {Byte : Type u}

theorem event_of_wgmma_control (graph : ExecutionGraph Byte) (id : Nat)
    (point : ProgramPoint) (record : WgmmaControlRecord)
    (found : graph.wgmmaControl? id=some (point,record)) :
    graph.event? id=some ⟨.program point,.wgmmaControl record⟩:=by
  unfold wgmmaControl? at found
  cases here : graph.event? id with
  | none=>simp [here] at found
  | some event=>
    rcases event with ⟨origin,kind⟩
    cases origin <;> cases kind <;> simp_all
end ExecutionGraph

#print axioms mem_wgmmaControlEvents
#print axioms ExecutionGraph.event_of_wgmma_control
end PTX.Model
