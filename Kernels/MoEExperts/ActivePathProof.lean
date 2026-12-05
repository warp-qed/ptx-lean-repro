import Kernels.MoEExperts.RouteStateProof
import Kernels.MoEExperts.LoopExitProof
namespace MoEExperts
open PTX.Model
set_option maxHeartbeats 3000000
set_option maxRecDepth 32768

def selectedEntry (p : Params) (thread : ThreadCoord (geometry p)) (s : MachineState)
    (value : BitVec 32) (access : MemoryAccess SymbolicByte) : MachineState :=
  initialPrefix p thread (routeStageState p thread s value access) 7

theorem initial_register_frame (p : Params) (thread : ThreadCoord (geometry p))
    (s : MachineState) (r : Register) (h49 : r≠49) (h50 : r≠50)
    (h51 : r≠51) (h52 : r≠52) (h53 : r≠53) (h18 : r≠18) :
    (initialPrefix p thread s 7).registers r=s.registers r:=by
  simp [initialPrefix,initialDst,MachineState.write,MachineState.advance,PTX.put,h49,h50,h51,h52,h53,h18]

theorem selected_entry_of_route (p : Params) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (s : MachineState)
    (value : BitVec 32) (access : MemoryAccess SymbolicByte)
    (pc : s.pc=9) (running : s.status=.running)
    (params : ∀ slot : ParameterSlot,s.registers (slotDst slot)=some (parameterArguments p slot).value)
    (activeRow : rowInactive p thread p.arena.n=false) (activeCol : colInactive p thread p.arena.h=false)
    (selected : routeDifferent p thread value=false)
    (reached : runState p profile thread O 31=routeStageState p thread s value access) :
    runState p profile thread O 38=selectedEntry p thread s value access ∧
    LoopInvariant (selectedEntry p thread s value access) p.arena.d 0 0
      (p.arena.pointer 3+xRowBytes p thread)
      (selectedWeight p thread+columnBytes p thread) (strideBytes p) ∧
    (selectedEntry p thread s value access).registers 15=some (.bits 32 (rowWord p thread)) ∧
    (selectedEntry p thread s value access).registers 11=some (.bits 32 (colWord p thread)) ∧
    (selectedEntry p thread s value access).registers 7=some (.bits 32 p.arena.h) ∧
    (selectedEntry p thread s value access).registers 46=some (.bits 64 (selectedOutput p thread)):=by
  let s31:=routeStageState p thread s value access
  have frame:=route_stage_frame p thread s value access activeRow activeCol
  have pc31 : s31.pc=31:=by change (routeStageState p thread s value access).pc=31;rw [frame.1,selected,pc];rfl
  have running31 : s31.status=.running:=frame.2.1.trans running
  have parameters (slot : ParameterSlot) :
      s31.registers (slotDst slot)=some (parameterArguments p slot).value:=
    (route_stage_parameters p thread s value access slot).trans (params slot)
  have indices:=route_stage_indices p thread s value access
  have bases:=route_stage_selected p thread s value access
  have run38:=run_initial_of_prefix p profile thread O s31 31 pc31 running31 indices.2.1 indices.1
    (parameters 7) (parameters 8) (parameters 1) bases.1 reached 7 (by omega)
  have inv:=initial_loop_invariant p thread s31 pc31 running31 (parameters 7) 0 frame.2.2.2.2.2
  have kept (reg : Register) (h49 : reg≠49) (h50 : reg≠50)
      (h51 : reg≠51) (h52 : reg≠52) (h53 : reg≠53) (h18 : reg≠18) :
      (selectedEntry p thread s value access).registers reg=s31.registers reg:=
    initial_register_frame p thread s31 reg h49 h50 h51 h52 h53 h18
  exact ⟨run38,inv,
    (kept 15 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans indices.2.1,
    (kept 11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans indices.1,
    (kept 7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans (parameters 8),
    (kept 46 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans bases.2⟩

theorem complete_unselected_route (p : Params) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (steps : Nat) (s : MachineState)
    (value : BitVec 32) (access : MemoryAccess SymbolicByte)
    (running : s.status=.running)
    (params : ∀ slot : ParameterSlot,s.registers (slotDst slot)=some (parameterArguments p slot).value)
    (activeRow : rowInactive p thread p.arena.n=false) (activeCol : colInactive p thread p.arena.h=false)
    (unselected : routeDifferent p thread value=true)
    (complete : (runState p profile thread O steps).status=.exited)
    (reached : runState p profile thread O 31=routeStageState p thread s value access) :
    ∃ write : MemoryAccess SymbolicByte,
      MachineState.makeMemoryAccess (memory p) ((geometry p).threadId thread) .global
        (outputAddress (rowWord p thread) (colWord p thread) p.arena.h (selectedOutput p thread))
        ⟨4,by decide,realBytes .f32 0⟩ 4=.ok write ∧
      38≤steps ∧ runState p profile thread O steps=
        exitResult p thread (outputResult p thread
          (outputPrefix (routeStageState p thread s value access)
            (rowWord p thread) (colWord p thread) p.arena.h (selectedOutput p thread) 5) write):=by
  have frame:=route_stage_frame p thread s value access activeRow activeCol
  have indices:=route_stage_indices p thread s value access
  have bases:=route_stage_selected p thread s value access
  have hparam : (routeStageState p thread s value access).registers 7=some (.bits 32 p.arena.h):=
    (route_stage_parameters p thread s value access 8).trans (params 8)
  exact complete_output_and_exit p profile thread O steps 31 _ _ _ _ _ 0 complete reached
    (by rw [frame.1,unselected];rfl) (frame.2.1.trans running)
    indices.2.1 indices.1 hparam bases.2 frame.2.2.2.2.2

#print axioms initial_register_frame
#print axioms selected_entry_of_route
#print axioms complete_unselected_route
end MoEExperts
