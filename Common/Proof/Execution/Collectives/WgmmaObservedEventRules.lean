import Common.PTX.Observation.Observation
import Common.PTX.MemoryModel.Protocols.WgmmaProtocolCore
namespace PTX.Model
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768

theorem observed_program_event_in_execution {launch : KernelLaunch} (e : ObservedExecution launch)
    (event : Event SymbolicByte) (point : ProgramPoint) (member : event∈e.events)
    (origin : event.origin=.program point) : event∈e.execution.events := by
  simp only [ObservedExecution.events,List.mem_append,List.mem_singleton] at member
  rcases member with ((start | raw) | finish) | observer
  · subst event;cases origin
  · exact raw
  · subst event;cases origin
  · obtain ⟨site,siteHere,eventEq⟩:=List.mem_map.mp observer
    subst event
    cases origin

namespace ExecutionGraph
universe u
variable {Byte : Type u}

theorem event_of_wgmma_issue (g : ExecutionGraph Byte) (id : Nat) (point : ProgramPoint)
    (n : WgmmaN) (record : WgmmaIssueRecord n)
    (found : g.wgmmaIssue? id=some (point,⟨n,record⟩)) :
    g.event? id=some ⟨.program point,.wgmmaIssue n record⟩ := by
  unfold wgmmaIssue? at found
  cases eventHere : g.event? id with
  | none=>simp [eventHere] at found
  | some event=>
    rcases event with ⟨origin,kind⟩
    cases origin <;> cases kind <;> simp_all

#print axioms PTX.Model.observed_program_event_in_execution
#print axioms event_of_wgmma_issue
end ExecutionGraph
end PTX.Model
