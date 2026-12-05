import Kernels.MoEExperts.ConstructiveRunRules
namespace MoEExperts
open PTX.Model
set_option maxHeartbeats 3000000
set_option maxRecDepth 32768

theorem run_expert_of_parameters (p : Params) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (s : MachineState)
    (pc : s.pc=9) (running : s.status=.running) (reached : runState p profile thread O 9=s) :
    runState p profile thread O 18=expertState p thread s:=by
  have coordinates:=run_coordinates_of_prefix p profile thread O s pc running reached 8 (by omega)
  have frame:=coordinate_prefix_frame p thread s 8 (by omega)
  exact MachineState.run_step_of_eval program (geometry p) thread profile (memory p) O 17
    (coordinatePrefix p thread s 8) (expertState p thread s)
    (.scalar (.move (.unsigned .w32) 16 (.special .ctaidZ))) coordinates
    (frame.2.1.trans running) (by rw [frame.1,pc];exact expert_source_fetch)
    (actual_expert_coordinate p profile thread O s)

theorem run_row_guard_of_data (p : Params) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (s : MachineState)
    (pc : s.pc=9) (running : s.status=.running)
    (params : ∀ slot : ParameterSlot,s.registers (slotDst slot)=some (parameterArguments p slot).value)
    (reached : runState p profile thread O 9=s) :
    runState p profile thread O 20=afterRowGuard p thread s p.arena.n:=
  row_guard_of_coordinate_prefix p profile thread O s p.arena.n pc running (params 6)
    (run_expert_of_parameters p profile thread O s pc running reached)

theorem run_route_of_data (p : Params) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (s : MachineState)
    (value : BitVec 32) (access : MemoryAccess SymbolicByte)
    (pc : s.pc=9) (running : s.status=.running)
    (params : ∀ slot : ParameterSlot,s.registers (slotDst slot)=some (parameterArguments p slot).value)
    (activeRow : rowInactive p thread p.arena.n=false) (activeCol : colInactive p thread p.arena.h=false)
    (reached : runState p profile thread O 9=s)
    (answer : O s.query=.scalar (.bits 32 value))
    (actual : MachineState.makeMemoryAccess (memory p) ((geometry p).threadId thread) .global
      (p.arena.pointer 2+routeOffset p thread) (encodeInteger .w32 value) 4=.ok access) :
    runState p profile thread O 31=routeStageState p thread s value access:=by
  have rowGuard:=run_row_guard_of_data p profile thread O s pc running params reached
  have colGuard:=col_guard_of_row_prefix p profile thread O s p.arena.n p.arena.h pc running (params 8) activeRow rowGuard
  have guard:=active_guard_frame p thread s p.arena.n p.arena.h activeRow activeCol
  have indices:=guard_indices p thread s p.arena.n p.arena.h
  have parameters : ∀ slot : ParameterSlot,
      (afterColGuard p thread s p.arena.n p.arena.h).registers (slotDst slot)=some (parameterArguments p slot).value:=by
    intro slot
    exact (guard_keeps_parameter_registers p thread s p.arena.n p.arena.h slot).trans (params slot)
  have headerRun:=run_header_of_prefix p profile thread O (afterColGuard p thread s p.arena.n p.arena.h)
    22 (by rw [guard.1,pc]) (guard.2.1.trans running) indices.2.2 indices.2.1
    (parameters 0) (parameters 2) (parameters 3) (parameters 4) (parameters 5) colGuard 5 (by omega)
  have header:=header_state_frame p thread s activeRow activeCol
  have regs:=header_registers p thread (afterColGuard p thread s p.arena.n p.arena.h)
  have ptr : (headerState p thread s).registers 48=some (.bits 64 (p.arena.pointer 2+routeOffset p thread)):=regs.2.2
  have pointer : (headerState p thread s).memoryPointer (geometry p) thread routeLoad.address=
      .ok (p.arena.pointer 2+routeOffset p thread):=by
    simp [routeLoad,MachineState.memoryPointer,MachineState.operand,MachineState.pointerBits,ptr,
      bind,Except.bind,pure,Except.pure]
  have load:=MachineState.run_step_of_eval program (geometry p) thread profile (memory p) O 27
    (headerState p thread s) (routeResult p thread (headerState p thread s) value access) (.load routeLoad)
    headerRun (header.2.1.trans running) (by rw [header.1,pc];exact route_source_fetch)
    (actual_route_load p thread O _ _ value access pointer (by rw [header.2.2.1];exact answer) actual)
  have valueReg : (routeResult p thread (headerState p thread s) value access).registers 17=some (.bits 32 value):=by
    simp [routeResult,MachineState.write,PTX.put]
  have expertReg : (routeResult p thread (headerState p thread s) value access).registers 16=
      some (.bits 32 (expertWord p thread)):=
    (route_result_register_frame p thread (headerState p thread s) value access 16 (by decide)).trans
      (header_state_indices p thread s).2.2
  exact route_dispatch_of_prefix p profile thread O (routeResult p thread (headerState p thread s) value access)
    value (by change (headerState p thread s).pc+1=28;rw [header.1,pc])
    (header.2.1.trans running) expertReg valueReg load

#print axioms run_expert_of_parameters
#print axioms run_row_guard_of_data
#print axioms run_route_of_data
end MoEExperts
