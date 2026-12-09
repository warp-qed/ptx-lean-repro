import Common.PTX.Events.Event
namespace PTX.Model.ExecutionGraph
/-- Selects the index of an already present event. The index enumerates a
fixed candidate graph; it imposes no order or consistency requirement. -/
noncomputable def indexOfEvent (graph : ExecutionGraph SymbolicByte) (event : Event SymbolicByte) : Nat:=by
  classical
  exact if member : event∈graph.events then Classical.choose (List.mem_iff_getElem?.mp member) else 0

theorem eventAt_indexOfEvent (graph : ExecutionGraph SymbolicByte) (event : Event SymbolicByte)
    (member : event∈graph.events) : graph.event? (graph.indexOfEvent event)=some event:=by
  classical
  unfold indexOfEvent
  rw [dif_pos member]
  exact Classical.choose_spec (List.mem_iff_getElem?.mp member)

#print axioms eventAt_indexOfEvent
end PTX.Model.ExecutionGraph
