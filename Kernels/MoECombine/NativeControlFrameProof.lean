import Kernels.MoECombine.NativeRunFrameProof

namespace MoECombine.NativeFrame
open PTX.Model
set_option maxRecDepth 32768
set_option maxHeartbeats 200000

theorem run_row_guard (p : Params) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (oracle : Oracle) :
    runState p profile thread oracle 15=
      afterRowGuard p thread (runState p profile thread oracle 5) p.arena.n := by
  let s:=entryState p thread
  have reached : runState p profile thread oracle 5=s:=actual_parameter_prefix p profile thread oracle 5 (by omega)
  have frame:=parameter_prefix_frame p thread (parameterArguments p) 5 (by omega)
  have result:=row_guard_of_coordinate_prefix p profile thread oracle s p.arena.n frame.1 frame.2.1
    (parameter_prefix_register p thread (parameterArguments p) 3)
    (run_coordinates_of_prefix p profile thread oracle s frame.1 frame.2.1 reached 8 (by omega))
  exact result.trans (congrArg (fun state=>afterRowGuard p thread state p.arena.n) reached.symm)

theorem run_col_guard (p : Params) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (oracle : Oracle)
    (activeRow : rowInactive p thread p.arena.n=false) :
    runState p profile thread oracle 17=
      afterColGuard p thread (runState p profile thread oracle 5) p.arena.n p.arena.h := by
  let s:=entryState p thread
  have reached : runState p profile thread oracle 5=s:=actual_parameter_prefix p profile thread oracle 5 (by omega)
  have frame:=parameter_prefix_frame p thread (parameterArguments p) 5 (by omega)
  have rowGuard : runState p profile thread oracle 15=afterRowGuard p thread s p.arena.n:=
    (run_row_guard p profile thread oracle).trans (congrArg (fun state=>afterRowGuard p thread state p.arena.n) reached)
  have result:=col_guard_of_row_prefix p profile thread oracle s p.arena.n p.arena.h frame.1 frame.2.1
    (parameter_prefix_register p thread (parameterArguments p) 4) activeRow rowGuard
  exact result.trans (congrArg (fun state=>afterColGuard p thread state p.arena.n p.arena.h) reached.symm)

theorem run_active_entry (p : Params) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (oracle : Oracle)
    (activeRow : rowInactive p thread p.arena.n=false)
    (activeCol : colInactive p thread p.arena.h=false) :
    runState p profile thread oracle 24=activeEntry p thread (runState p profile thread oracle 5) := by
  let s:=entryState p thread
  have reached : runState p profile thread oracle 5=s:=actual_parameter_prefix p profile thread oracle 5 (by omega)
  have frame:=parameter_prefix_frame p thread (parameterArguments p) 5 (by omega)
  have guard:=active_guard_frame p thread s p.arena.n p.arena.h activeRow activeCol
  have indices:=guard_indices p thread s p.arena.n p.arena.h
  have parameters (slot : ParameterSlot) :
      (afterColGuard p thread s p.arena.n p.arena.h).registers (slotDst slot)=some (parameterArguments p slot).value:=by
    rw [guard_keeps_parameter_registers]
    exact parameter_prefix_register p thread (parameterArguments p) slot
  have colGuard : runState p profile thread oracle 17=afterColGuard p thread s p.arena.n p.arena.h:=
    (run_col_guard p profile thread oracle activeRow).trans
      (congrArg (fun state=>afterColGuard p thread state p.arena.n p.arena.h) reached)
  have result:=run_address_of_prefix p profile thread oracle (afterColGuard p thread s p.arena.n p.arena.h) 17
    (rowWord p thread) (colWord p thread) p.arena.h (p.arena.pointer 6) (p.arena.pointer 7) (p.arena.pointer 8)
    (guard.2.1.trans frame.2.1) (by rw [guard.1,frame.1]) indices.2 indices.1
    (parameters 4) (parameters 0) (parameters 1) (parameters 2)
    colGuard 7 (by omega)
  exact result.trans (congrArg (activeEntry p thread) reached.symm)


#print axioms run_row_guard
#print axioms run_col_guard
#print axioms run_active_entry
end MoECombine.NativeFrame
