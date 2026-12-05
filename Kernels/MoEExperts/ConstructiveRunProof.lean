import Kernels.MoEExperts.ConstructivePrefixProof
import Kernels.MoEExperts.ConstructiveLoopExitProof
namespace MoEExperts
open PTX.Model
set_option maxHeartbeats 3000000
set_option maxRecDepth 32768

theorem freeze_exited_result (p : Params) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (current target : Nat) (s : MachineState)
    (reached : runState p profile thread O current=s) (exited : s.status=.exited) (bound : current≤target) :
    runState p profile thread O target=s:=by
  have actualExit : (runState p profile thread O current).status=.exited:=by rw [reached];exact exited
  have freeze:=MachineState.run_after_exit program (geometry p) thread profile (memory p) O
    current (target-current) actualExit
  have total : current+(target-current)=target:=by omega
  rw [total] at freeze
  exact freeze.trans reached

theorem run_thread_data (p : Params) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (d : ThreadData)
    (valid : d.valid p thread O) (answers : d.launchAndQueries p O) :
    runState p profile thread O (47+9*p.arena.d.toNat)=d.final p thread:=by
  let s:=d.state p thread
  have reached : runState p profile thread O 9=s:=
    run_parameters_of_answers p profile thread O d.answers answers.1 9 (by omega)
  have frame:=parameter_prefix_frame p thread d.answers 9 (by omega)
  have pc : s.pc=9:=frame.1
  have running : s.status=.running:=frame.2.1
  have query : s.query=0:=frame.2.2.1
  have params : ∀ slot : ParameterSlot,s.registers (slotDst slot)=some (parameterArguments p slot).value:=by
    intro slot
    exact (parameter_prefix_register p thread d.answers slot).trans (congrArg some (valid.1 slot))
  have rowGuard:=run_row_guard_of_data p profile thread O s pc running params reached
  have facts:=valid.2
  have routeAnswer:=answers.2
  cases kind : d.outcome with
  | rowInactive=>
    rw [kind] at facts
    have final:=row_out_of_range_exits p profile thread O s p.arena.n running facts rowGuard
    have frozen:=freeze_exited_result p profile thread O 21 (47+9*p.arena.d.toNat) _ final rfl (by omega)
    simpa only [ThreadData.final,kind] using frozen
  | colInactive=>
    rw [kind] at facts
    have colGuard:=col_guard_of_row_prefix p profile thread O s p.arena.n p.arena.h pc running (params 8) facts.1 rowGuard
    have final:=col_out_of_range_exits p profile thread O s p.arena.n p.arena.h running facts.1 facts.2 colGuard
    have frozen:=freeze_exited_result p profile thread O 23 (47+9*p.arena.d.toNat) _ final rfl (by omega)
    simpa only [ThreadData.final,kind] using frozen
  | unselected value route write=>
    rw [kind] at facts routeAnswer
    have routeRun:=run_route_of_data p profile thread O s value route pc running params facts.1 facts.2.1 reached
      (by rw [query];exact routeAnswer) facts.2.2.2.1
    have dispatch:=route_stage_frame p thread s value route facts.1 facts.2.1
    have indices:=route_stage_indices p thread s value route
    have bases:=route_stage_selected p thread s value route
    have hparam : (routeStageState p thread s value route).registers 7=some (.bits 32 p.arena.h):=
      (route_stage_parameters p thread s value route 8).trans (params 8)
    have final:=run_output_and_exit p profile thread O 31 (routeStageState p thread s value route)
      (rowWord p thread) (colWord p thread) p.arena.h (selectedOutput p thread) 0 write
      routeRun (by rw [dispatch.1,facts.2.2.1];rfl) (dispatch.2.1.trans running)
      indices.2.1 indices.1 hparam bases.2 dispatch.2.2.2.2.2 facts.2.2.2.2
    have frozen:=freeze_exited_result p profile thread O 38 (47+9*p.arena.d.toNat) _ final rfl (by omega)
    simpa only [ThreadData.final,kind,unselectedFinal] using frozen
  | selected value route history write=>
    rw [kind] at facts routeAnswer
    have routeRun:=run_route_of_data p profile thread O s value route pc running params facts.1 facts.2.1 reached
      (by rw [query];exact routeAnswer) facts.2.2.2.1
    obtain ⟨run38,inv,hr,hc,hh,hp⟩:=selected_entry_of_route p profile thread O s value route pc running params
      facts.1 facts.2.1 facts.2.2.1 routeRun
    have final:=run_dot_loop_and_exit p profile thread O (selectedEntry p thread s value route)
      (p.arena.pointer 3+xRowBytes p thread) (selectedWeight p thread+columnBytes p thread) (strideBytes p)
      (rowWord p thread) (colWord p thread) (selectedOutput p thread) history write
      run38 inv hr hc hh hp facts.2.2.2.2.1 facts.2.2.2.2.2.1 facts.2.2.2.2.2.2
    simpa only [ThreadData.final,kind,selectedFinal] using final

#print axioms freeze_exited_result
#print axioms run_thread_data
end MoEExperts
