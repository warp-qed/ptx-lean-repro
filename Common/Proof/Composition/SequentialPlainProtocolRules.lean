import Common.Proof.Execution.State.PlainEventRules
import Common.PTX.Composition.ProtocolView

namespace PTX.Model
set_option autoImplicit false

theorem plain_event_for_launch_protocols (event : Event SymbolicByte) (launch : LaunchId)
    (plain : PlainEvent event) : PlainEvent (event.forLaunchProtocols launch) := by
  unfold Event.forLaunchProtocols
  split
  · exact plain
  · split
    · exact plain
    · simp [protocolPlaceholder,PlainEvent]

theorem ExecutionGraph.plain_for_launch_protocols (graph : ExecutionGraph SymbolicByte)
    (plain : graph.PlainEvents) (launch : LaunchId) :
    (graph.forLaunchProtocols launch).PlainEvents := by
  intro id event found
  rw [ExecutionGraph.forLaunchProtocols_event] at found
  cases original : graph.event? id with
  | none=>simp [original] at found
  | some actual=>
    simp only [original,Option.map_some,Option.some.injEq] at found
    subst event
    exact plain_event_for_launch_protocols actual launch (plain id actual original)

#print axioms plain_event_for_launch_protocols
#print axioms ExecutionGraph.plain_for_launch_protocols
end PTX.Model
