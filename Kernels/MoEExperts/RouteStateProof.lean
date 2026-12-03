import Kernels.MoEExperts.RunPrefixProof
namespace MoEExperts
open PTX.Model
set_option maxHeartbeats 3000000
set_option maxRecDepth 32768

def routeEvent (p : Params) (thread : ThreadCoord (geometry p)) (clock : Nat)
    (access : MemoryAccess SymbolicByte) : Event SymbolicByte :=
  ⟨.program ⟨(geometry p).threadId thread,clock,0,0⟩,
    .memory ⟨.gpuThread ((geometry p).threadId thread),.load,⟨.weak,none,.generic⟩,some access,none⟩⟩

theorem route_stage_frame (p : Params) (thread : ThreadCoord (geometry p)) (s : MachineState)
    (value : BitVec 32) (access : MemoryAccess SymbolicByte)
    (activeRow : rowInactive p thread p.arena.n=false) (activeCol : colInactive p thread p.arena.h=false) :
    (routeStageState p thread s value access).pc=(if routeDifferent p thread value then 47 else s.pc+22) ∧
    (routeStageState p thread s value access).status=s.status ∧
    (routeStageState p thread s value access).query=s.query+1 ∧
    (routeStageState p thread s value access).instruction=s.instruction+22 ∧
    (routeStageState p thread s value access).events=
      s.events++[routeEvent p thread (s.instruction+18) access] ∧
    (routeStageState p thread s value access).registers 100=some (.real .f32 0) := by
  have header:=header_state_frame p thread s activeRow activeCol
  have result:=route_dispatch_frame p thread (routeResult p thread (headerState p thread s) value access) value
  refine ⟨?_,result.2.1.trans header.2.1,?_,?_,?_,result.2.2.2.2.2⟩
  · change (afterRouteDispatch p thread (routeResult p thread (headerState p thread s) value access) value).pc=_
    rw [result.1]
    change (if routeDifferent p thread value then 47 else (headerState p thread s).pc+1+3)=_
    rw [header.1]
  · change (afterRouteDispatch p thread (routeResult p thread (headerState p thread s) value access) value).query=_
    rw [result.2.2.1]
    change (headerState p thread s).query+1=s.query+1
    rw [header.2.2.1]
  · change (afterRouteDispatch p thread (routeResult p thread (headerState p thread s) value access) value).instruction=_
    rw [result.2.2.2.1]
    change (headerState p thread s).instruction+1+3=s.instruction+22
    rw [header.2.2.2.1]
  · change (afterRouteDispatch p thread (routeResult p thread (headerState p thread s) value access) value).events=_
    rw [result.2.2.2.2.1]
    change (headerState p thread s).events++
      [routeEvent p thread (headerState p thread s).instruction access]=_
    rw [header.2.2.2.2,header.2.2.2.1]

theorem route_stage_parameters (p : Params) (thread : ThreadCoord (geometry p)) (s : MachineState)
    (value : BitVec 32) (access : MemoryAccess SymbolicByte) (slot : ParameterSlot) :
    (routeStageState p thread s value access).registers (slotDst slot)=s.registers (slotDst slot) := by
  exact (route_dispatch_register_frame p thread (routeResult p thread (headerState p thread s) value access)
    value (slotDst slot) (by fin_cases slot <;> decide) (by fin_cases slot <;> decide)).trans
      ((route_result_register_frame p thread (headerState p thread s) value access (slotDst slot)
        (by fin_cases slot <;> decide)).trans (header_state_parameters p thread s slot))

theorem route_stage_register_frame (p : Params) (thread : ThreadCoord (geometry p)) (s : MachineState)
    (value : BitVec 32) (access : MemoryAccess SymbolicByte) (r : Register)
    (h100 : r≠100) (h2 : r≠2) (h17 : r≠17) :
    (routeStageState p thread s value access).registers r=(headerState p thread s).registers r :=
  (route_dispatch_register_frame p thread (routeResult p thread (headerState p thread s) value access)
    value r h100 h2).trans (route_result_register_frame p thread (headerState p thread s) value access r h17)

theorem route_stage_indices (p : Params) (thread : ThreadCoord (geometry p)) (s : MachineState)
    (value : BitVec 32) (access : MemoryAccess SymbolicByte) :
    (routeStageState p thread s value access).registers 11=some (.bits 32 (colWord p thread)) ∧
    (routeStageState p thread s value access).registers 15=some (.bits 32 (rowWord p thread)) ∧
    (routeStageState p thread s value access).registers 16=some (.bits 32 (expertWord p thread)) := by
  have indices:=header_state_indices p thread s
  exact ⟨(route_stage_register_frame p thread s value access 11 (by decide) (by decide) (by decide)).trans indices.1,
    (route_stage_register_frame p thread s value access 15 (by decide) (by decide) (by decide)).trans indices.2.1,
    (route_stage_register_frame p thread s value access 16 (by decide) (by decide) (by decide)).trans indices.2.2⟩

theorem route_stage_selected (p : Params) (thread : ThreadCoord (geometry p)) (s : MachineState)
    (value : BitVec 32) (access : MemoryAccess SymbolicByte) :
    (routeStageState p thread s value access).registers 45=some (.bits 64 (selectedWeight p thread)) ∧
    (routeStageState p thread s value access).registers 46=some (.bits 64 (selectedOutput p thread)) := by
  have selected:=header_registers p thread (afterColGuard p thread s p.arena.n p.arena.h)
  exact ⟨(route_stage_register_frame p thread s value access 45 (by decide) (by decide) (by decide)).trans selected.1,
    (route_stage_register_frame p thread s value access 46 (by decide) (by decide) (by decide)).trans selected.2.1⟩

#print axioms route_stage_frame
#print axioms route_stage_parameters
#print axioms route_stage_register_frame
#print axioms route_stage_indices
#print axioms route_stage_selected
end MoEExperts
