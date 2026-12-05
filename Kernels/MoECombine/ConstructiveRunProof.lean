import Kernels.MoECombine.ConstructiveRunRules
namespace MoECombine
open PTX.Model
set_option maxHeartbeats 3000000
set_option maxRecDepth 32768

theorem run_thread_data (p : Params) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (d : ThreadData)
    (hd : d.valid p thread) (ha : d.launchAndQueries p O) :
    runState p profile thread O 29=d.final p thread := by
  let s:=d.state p thread
  have h5 : runState p profile thread O 5=s:=
    run_parameters_of_answers p profile thread O d.answers ha.1 5 (by omega)
  obtain ⟨hpc,hs,hq,hi⟩:=parameter_prefix_frame p thread d.answers 5 (by omega)
  change s.pc=5 at hpc
  change s.status=.running at hs
  change s.query=0 at hq
  have parameters : ∀ slot,s.registers (slotDst slot)=some (parameterArguments p slot).value:=by
    intro slot
    exact (parameter_prefix_register p thread d.answers slot).trans (congrArg some (hd.1 slot))
  have h13:=run_coordinates_of_prefix p profile thread O s hpc hs h5 8 (by omega)
  have h15:=row_guard_of_coordinate_prefix p profile thread O s p.arena.n hpc hs (parameters 3) h13
  have valid:=hd.2
  have answers:=ha.2
  cases outcome : d.outcome with
  | rowInactive=>
    rw [outcome] at valid
    have final:=row_out_of_range_exits p profile thread O s p.arena.n hs valid h15
    have exited : (runState p profile thread O 16).status=.exited:=by rw [final];rfl
    have freeze:=MachineState.run_after_exit program (geometry p) thread profile (memory p) O 16 13 exited
    change runState p profile thread O 29=runState p profile thread O 16 at freeze
    simpa only [ThreadData.final,outcome] using freeze.trans final
  | colInactive=>
    rw [outcome] at valid
    have h17:=col_guard_of_row_prefix p profile thread O s p.arena.n p.arena.h hpc hs
      (parameters 4) valid.1 h15
    have final:=col_out_of_range_exits p profile thread O s p.arena.n p.arena.h hs valid.1 valid.2 h17
    have exited : (runState p profile thread O 18).status=.exited:=by rw [final];rfl
    have freeze:=MachineState.run_after_exit program (geometry p) thread profile (memory p) O 18 11 exited
    change runState p profile thread O 29=runState p profile thread O 18 at freeze
    simpa only [ThreadData.final,outcome] using freeze.trans final
  | active left right readA readB write=>
    rw [outcome] at valid answers
    have h17:=col_guard_of_row_prefix p profile thread O s p.arena.n p.arena.h hpc hs
      (parameters 4) valid.1 h15
    have guard:=active_guard_frame p thread s p.arena.n p.arena.h valid.1 valid.2.1
    have indices:=guard_indices p thread s p.arena.n p.arena.h
    have guardParameters : ∀ slot,(afterColGuard p thread s p.arena.n p.arena.h).registers
        (slotDst slot)=some (parameterArguments p slot).value:=by
      intro slot
      rw [guard_keeps_parameter_registers]
      exact parameters slot
    have entry:=run_address_of_prefix p profile thread O
      (afterColGuard p thread s p.arena.n p.arena.h) 17 (rowWord p thread) (colWord p thread) p.arena.h
      (p.arena.pointer 6) (p.arena.pointer 7) (p.arena.pointer 8)
      (guard.2.1.trans hs) (by rw [guard.1,hpc]) indices.2 indices.1 (guardParameters 4)
      (guardParameters 0) (guardParameters 1) (guardParameters 2) h17 7 (by omega)
    have frame:=active_entry_frame p thread s valid.1 valid.2.1
    have registers:=address_registers (afterColGuard p thread s p.arena.n p.arena.h)
      (rowWord p thread) (colWord p thread) p.arena.h
      (p.arena.pointer 6) (p.arena.pointer 7) (p.arena.pointer 8)
    have oracleA : O (activeEntry p thread s).query=.scalar (.real .f32 left):=by
      rw [frame.2.2.1,hq];exact answers.1
    have oracleB : O ((activeEntry p thread s).query+1)=.scalar (.real .f32 right):=by
      rw [frame.2.2.1,hq];exact answers.2
    have final:=run_active_body p profile thread O (activeEntry p thread s)
      (p.arena.pointer 6+byteOffset (rowWord p thread) (colWord p thread) p.arena.h)
      (p.arena.pointer 7+byteOffset (rowWord p thread) (colWord p thread) p.arena.h)
      (p.arena.pointer 8+byteOffset (rowWord p thread) (colWord p thread) p.arena.h)
      left right readA readB write entry (frame.2.1.trans hs) (by rw [frame.1,hpc])
      registers.1 registers.2.1 registers.2.2 oracleA oracleB valid.2.2.1 valid.2.2.2.1 valid.2.2.2.2
      (global_access_writable p thread _ (left+right) write valid.2.2.2.2)
    simpa only [ThreadData.final,outcome,activeFinal] using final

#print axioms run_thread_data
end MoECombine
