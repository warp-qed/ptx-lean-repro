import Kernels.AmpereTiledMatmul.BootstrapForward

namespace AmpereTiledMatmul.ParameterDependencyForward
open PTX.Model
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

def entry (cta : Fin 2) (lane : Fin 32) : MachineState :=
  sharedInitPrefix params (thread cta lane) params.m params.n (inputs cta).k
    params.a params.b (start cta lane) 29

theorem entry_control (cta : Fin 2) (lane : Fin 32) :
    (entry cta lane).pc=75 ∧ (entry cta lane).status=.running ∧
      (entry cta lane).query=6 ∧ (entry cta lane).instruction=76 := by
  have first:=start_control cta lane
  have active:=all_tiles_active cta lane
  have t:=tile_address_prefix_frame params (thread cta lane) params.m params.n
    (inputs cta).k (start cta lane) 6 (by decide)
  have c:=copy_pointer_prefix_frame params (thread cta lane) params.m params.n
    (inputs cta).k params.a params.b (start cta lane) 20 (by decide)
  have s:=shared_init_prefix_frame params (thread cta lane) params.m params.n
    (inputs cta).k params.a params.b (start cta lane) 29 (by decide)
  have pc:=active_dispatch_pc params (thread cta lane) params.m params.n
    (start cta lane) first.1 active
  refine ⟨?_,?_,?_,?_⟩
  · change (sharedInitPrefix _ _ _ _ _ _ _ _ _).pc=75
    rw [s.1,c.1,t.1,pc]
  · exact s.2.1.trans (c.2.1.trans (t.2.1.trans first.2.1))
  · exact s.2.2.1.trans (c.2.2.1.trans (t.2.2.1.trans first.2.2.1))
  · change (sharedInitPrefix _ _ _ _ _ _ _ _ _).instruction=76
    rw [s.2.2.2.1,c.2.2.2.1,t.2.2.2.1,first.2.2.2]

theorem entry_registers (cta : Fin 2) (lane : Fin 32) :
    InitialLoopRegisters params (thread cta lane) params.n (inputs cta).k
      params.a params.b (entry cta lane) :=
  initialized_loop_registers params (thread cta lane) params.m params.n (inputs cta).k
    params.a params.b (start cta lane) (start_registers cta lane 5) (all_tiles_active cta lane)

theorem entry_parameters (cta : Fin 2) (lane : Fin 32) (slot : ParameterSlot) :
    (entry cta lane).registers (slotDst slot)=some ((inputs cta).value slot) := by
  have keep:=(coordinates_keep_parameters params (thread cta lane) params.m params.n
    (start cta lane) slot).trans (start_registers cta lane slot)
  have active:=all_tiles_active cta lane
  fin_cases slot <;>
    simpa [entry,sharedInitPrefix,sharedInitDst,sharedInitValue,
      copyPointerPrefix,copyPointerDst,tileAddressPrefix,tileAddressDst,
      afterTileGuard,afterTileCompare,active,slotDst,
      MachineState.write,MachineState.advance,PTX.put] using keep

def guarded (cta : Fin 2) (lane : Fin 32) : MachineState :=
  afterFirstLoopGuard (entry cta lane) (inputs cta).k

theorem actual_guarded (profile : MachineProfile) (cta : Fin 2) (lane : Fin 32) (tail : Oracle) :
    runState params profile (thread cta lane) (oracle cta tail) 77=guarded cta lane :=
  actual_first_loop_guard params profile (thread cta lane) (oracle cta tail)
    params.n (inputs cta).k params.a params.b (entry cta lane) (entry_registers cta lane)
    (entry_control cta lane).1 (entry_control cta lane).2.1
    (actual_initial_loop_entry profile cta lane tail)

theorem guarded_control (cta : Fin 2) (lane : Fin 32) :
    (guarded cta lane).pc=(if cta.val=0 then 90 else 77) ∧
    (guarded cta lane).status=.running ∧ (guarded cta lane).query=6 ∧
    (guarded cta lane).instruction=78 := by
  fin_cases cta
  · simpa [guarded,afterFirstLoopGuard,afterFirstLoopCompare,inputs,params,
      firstLoopInactive,integerCompare,MachineState.advance,MachineState.write]
      using (entry_control (0 : Fin 2) lane).2
  · simpa [guarded,afterFirstLoopGuard,afterFirstLoopCompare,inputs,params,
      firstLoopInactive,integerCompare,MachineState.advance,MachineState.write]
      using entry_control (1 : Fin 2) lane

theorem guarded_registers (cta : Fin 2) (lane : Fin 32) :
    InitialLoopRegisters params (thread cta lane) params.n (inputs cta).k
      params.a params.b (guarded cta lane) :=
  first_guard_keeps_loop_registers params (thread cta lane) params.n (inputs cta).k
    params.a params.b (entry cta lane) (entry_registers cta lane)

theorem guarded_parameters (cta : Fin 2) (lane : Fin 32) (slot : ParameterSlot) :
    (guarded cta lane).registers (slotDst slot)=some ((inputs cta).value slot) := by
  have before:=entry_parameters cta lane slot
  fin_cases slot
  all_goals cases active : firstLoopInactive (inputs cta).k <;>
    simpa [guarded,afterFirstLoopGuard,afterFirstLoopCompare,active,
      MachineState.advance,MachineState.write,PTX.put,slotDst] using before

#print axioms entry_control
#print axioms entry_registers
#print axioms entry_parameters
#print axioms actual_guarded
#print axioms guarded_control
#print axioms guarded_registers
#print axioms guarded_parameters
end AmpereTiledMatmul.ParameterDependencyForward
