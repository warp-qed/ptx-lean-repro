import Kernels.MoEExperts.EventTraceProof
namespace MoEExperts
open PTX.Model
set_option maxHeartbeats 3000000
set_option maxRecDepth 32768

theorem final_events (p : Params) (thread : ThreadCoord (geometry p)) (d : ThreadData) (O : Oracle)
    (valid : d.valid p thread O) : (d.final p thread).events=d.events p thread := by
  have frame:=parameter_prefix_frame p thread d.answers 9 (by omega)
  have clock:=frame.2.2.2
  have parameters:=parameter_prefix_events p thread d.answers
  have coords:=expert_state_frame p thread (d.state p thread)
  simp only [ThreadData.state] at coords
  rcases valid with ⟨values,outcome⟩
  cases kind : d.outcome with
  | rowInactive=>
    rw [kind] at outcome
    simp [ThreadData.final,ThreadData.events,ThreadData.exitInstruction,kind,ThreadData.state,
      exitResult,afterRowGuard,afterRowCompare,outcome,MachineState.advance,MachineState.write,
      coords.2.2.2.1,coords.2.2.2.2,ThreadData.state,clock,parameters,exitEvent]
  | colInactive=>
    rw [kind] at outcome
    simp [ThreadData.final,ThreadData.events,ThreadData.exitInstruction,kind,ThreadData.state,
      exitResult,afterColGuard,afterColCompare,afterRowGuard,afterRowCompare,outcome.1,outcome.2,
      MachineState.advance,MachineState.write,coords.2.2.2.1,coords.2.2.2.2,
      ThreadData.state,clock,parameters,exitEvent]
  | unselected value route write=>
    rw [kind] at outcome
    have actual:=unselected_final_events p thread (d.state p thread) value route write outcome.1 outcome.2.1
    simpa [ThreadData.final,ThreadData.events,ThreadData.exitInstruction,kind,
      ThreadData.state,clock,parameters,List.append_assoc] using actual
  | selected value route history write=>
    rw [kind] at outcome
    have actual:=selected_final_events p thread O (d.state p thread) value route write history
      outcome.1 outcome.2.1 outcome.2.2.2.2.2.1
    simpa [ThreadData.final,ThreadData.events,ThreadData.exitInstruction,kind,
      ThreadData.state,clock,parameters,List.append_assoc] using actual

#print axioms final_events
end MoEExperts
