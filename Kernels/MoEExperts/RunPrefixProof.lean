import Kernels.MoEExperts.DispatchProof
import Kernels.MoEExperts.RouteDispatchProof
namespace MoEExperts
open PTX.Model
set_option maxHeartbeats 3000000
set_option maxRecDepth 32768

def headerState (p : Params) (thread : ThreadCoord (geometry p)) (s : MachineState) : MachineState :=
  headerPrefix p thread (afterColGuard p thread s p.arena.n p.arena.h) 5
def routeStageState (p : Params) (thread : ThreadCoord (geometry p)) (s : MachineState)
    (value : BitVec 32) (access : MemoryAccess SymbolicByte) : MachineState :=
  afterRouteDispatch p thread (routeResult p thread (headerState p thread s) value access) value

theorem header_state_frame (p : Params) (thread : ThreadCoord (geometry p)) (s : MachineState)
    (activeRow : rowInactive p thread p.arena.n=false) (activeCol : colInactive p thread p.arena.h=false) :
    (headerState p thread s).pc=s.pc+18 ∧ (headerState p thread s).status=s.status ∧
    (headerState p thread s).query=s.query ∧ (headerState p thread s).instruction=s.instruction+18 ∧
    (headerState p thread s).events=s.events := by
  have hg:=active_guard_frame p thread s p.arena.n p.arena.h activeRow activeCol
  have hh:=header_frame p thread (afterColGuard p thread s p.arena.n p.arena.h) 5 (by omega)
  exact ⟨by dsimp only [headerState];omega,hh.2.1.trans hg.2.1,hh.2.2.1.trans hg.2.2.1,
    by dsimp only [headerState];omega,hh.2.2.2.2.trans hg.2.2.2.2⟩

theorem header_state_parameters (p : Params) (thread : ThreadCoord (geometry p)) (s : MachineState)
    (slot : ParameterSlot) : (headerState p thread s).registers (slotDst slot)=s.registers (slotDst slot) := by
  have frame:=header_register_frame p thread (afterColGuard p thread s p.arena.n p.arena.h)
    (slotDst slot) (by fin_cases slot <;> decide) (by fin_cases slot <;> decide)
    (by fin_cases slot <;> decide) (by fin_cases slot <;> decide) (by fin_cases slot <;> decide)
  exact frame.trans (guard_keeps_parameter_registers p thread s p.arena.n p.arena.h slot)

theorem header_state_indices (p : Params) (thread : ThreadCoord (geometry p)) (s : MachineState) :
    (headerState p thread s).registers 11=some (.bits 32 (colWord p thread)) ∧
    (headerState p thread s).registers 15=some (.bits 32 (rowWord p thread)) ∧
    (headerState p thread s).registers 16=some (.bits 32 (expertWord p thread)) := by
  have indices:=guard_indices p thread s p.arena.n p.arena.h
  refine ⟨?_,?_,?_⟩
  · exact (header_register_frame p thread (afterColGuard p thread s p.arena.n p.arena.h) 11
      (by decide) (by decide) (by decide) (by decide) (by decide)).trans indices.1
  · exact (header_register_frame p thread (afterColGuard p thread s p.arena.n p.arena.h) 15
      (by decide) (by decide) (by decide) (by decide) (by decide)).trans indices.2.1
  · exact (header_register_frame p thread (afterColGuard p thread s p.arena.n p.arena.h) 16
      (by decide) (by decide) (by decide) (by decide) (by decide)).trans indices.2.2

theorem route_result_register_frame (p : Params) (thread : ThreadCoord (geometry p)) (s : MachineState)
    (value : BitVec 32) (access : MemoryAccess SymbolicByte) (r : Register) (different : r≠17) :
    (routeResult p thread s value access).registers r=s.registers r := by
  simp [routeResult,MachineState.write,MachineState.advance,MachineState.emitMemory,PTX.put,different]

theorem route_dispatch_register_frame (p : Params) (thread : ThreadCoord (geometry p))
    (s : MachineState) (value : BitVec 32) (r : Register) (h100 : r≠100) (h2 : r≠2) :
    (afterRouteDispatch p thread s value).registers r=s.registers r := by
  cases different : routeDifferent p thread value <;>
    simp [afterRouteDispatch,afterRouteCompare,afterRouteAccumulator,different,
      MachineState.write,MachineState.advance,PTX.put,h100,h2]

theorem route_dispatch_frame (p : Params) (thread : ThreadCoord (geometry p)) (s : MachineState)
    (value : BitVec 32) :
    (afterRouteDispatch p thread s value).pc=(if routeDifferent p thread value then 47 else s.pc+3) ∧
    (afterRouteDispatch p thread s value).status=s.status ∧
    (afterRouteDispatch p thread s value).query=s.query ∧
    (afterRouteDispatch p thread s value).instruction=s.instruction+3 ∧
    (afterRouteDispatch p thread s value).events=s.events ∧
    (afterRouteDispatch p thread s value).registers 100=some (.real .f32 0) := by
  cases different : routeDifferent p thread value <;>
    simp [afterRouteDispatch,afterRouteCompare,afterRouteAccumulator,different,
      MachineState.write,MachineState.advance,PTX.put,Nat.add_assoc]

theorem consistent_route_dispatch (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (routes : Fin p.arena.n.toNat → Fin 2)
    (inputs : Fin p.arena.n.toNat → Fin p.arena.d.toNat → ℝ)
    (weights : Fin 2 → Fin p.arena.d.toNat → Fin p.arena.h.toNat → ℝ)
    (pre : Pre p initial routes inputs weights)
    (e : ObservedExecution (kernel p profile initial)) (consistent : Consistent e)
    (complete : e.execution.Complete) (thread : ThreadCoord (geometry p))
    (activeRow : rowInactive p thread p.arena.n=false) (activeCol : colInactive p thread p.arena.h=false) :
    ∃ (value : BitVec 32) (access : MemoryAccess SymbolicByte),
      e.execution.oracle thread 0=.scalar (.bits 32 value) ∧
      MachineState.makeMemoryAccess (memory p) ((geometry p).threadId thread) .global
        (p.arena.pointer 2+routeOffset p thread) (encodeInteger .w32 value) 4=.ok access ∧
      runState p profile thread (e.execution.oracle thread) 31=
        routeStageState p thread (runState p profile thread (e.execution.oracle thread) 9) value access := by
  let s:=runState p profile thread (e.execution.oracle thread) 9
  have base:=complete_parameter_prefix p profile thread (e.execution.oracle thread)
    (e.execution.steps thread) (complete thread) 9 (by omega)
  have frame:=header_state_frame p thread s activeRow activeCol
  have selected:=header_registers p thread (afterColGuard p thread s p.arena.n p.arena.h)
  obtain ⟨raw,value,access,pointer,answer,actual,loaded⟩:=complete_route_read p profile thread
    (e.execution.oracle thread) (e.execution.steps thread) (headerState p thread s) (complete thread)
    (consistent_header_prefix p profile initial routes inputs weights pre e consistent complete thread activeRow activeCol)
    (by rw [frame.1,base.1]) (frame.2.1.trans base.2.1)
  have pointerReg : (headerState p thread s).registers 48=
      some (.bits 64 (p.arena.pointer 2+routeOffset p thread)):=selected.2.2
  have expectedPointer : (headerState p thread s).memoryPointer (geometry p) thread routeLoad.address=
      .ok (p.arena.pointer 2+routeOffset p thread):=by
    simp [routeLoad,MachineState.memoryPointer,MachineState.operand,MachineState.pointerBits,
      pointerReg,bind,Except.bind,pure,Except.pure]
  have same : raw=p.arena.pointer 2+routeOffset p thread:=Except.ok.inj (pointer.symm.trans expectedPointer)
  subst raw
  have valueHere : (routeResult p thread (headerState p thread s) value access).registers 17=some (.bits 32 value):=by
    simp [routeResult,MachineState.write,PTX.put]
  have expertHere : (routeResult p thread (headerState p thread s) value access).registers 16=
      some (.bits 32 (expertWord p thread)):=
    (route_result_register_frame p thread (headerState p thread s) value access 16 (by decide)).trans
      (header_state_indices p thread s).2.2
  have dispatch:=route_dispatch_of_prefix p profile thread (e.execution.oracle thread)
    (routeResult p thread (headerState p thread s) value access) value
    (by change (headerState p thread s).pc+1=28;rw [frame.1,base.1])
    (frame.2.1.trans base.2.1) expertHere valueHere loaded
  rw [frame.2.2.1,base.2.2.1] at answer
  exact ⟨value,access,answer,actual,dispatch⟩

#print axioms header_state_frame
#print axioms header_state_parameters
#print axioms header_state_indices
#print axioms route_result_register_frame
#print axioms route_dispatch_register_frame
#print axioms route_dispatch_frame
#print axioms consistent_route_dispatch
end MoEExperts
