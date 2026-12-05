import Kernels.AmpereTiledMatmul.WitnessLaunchProof
import Kernels.AmpereTiledMatmul.LaunchKHistoryProof

namespace AmpereTiledMatmul.Witness
open PTX.Model
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

def entry (p : Params) (thread : ThreadCoord (geometry p)) : MachineState:=
  sharedInitPrefix p thread p.m p.n p.k p.a p.b (start p thread) 29

theorem entry_control (p : Params) (thread : ThreadCoord (geometry p))
    (active : tileInactive p thread p.m p.n=false) :
    (entry p thread).pc=75 ∧ (entry p thread).status=.running ∧
    (entry p thread).query=0 ∧ (entry p thread).instruction=76 := by
  have first:=start_control p thread
  have t:=tile_address_prefix_frame p thread p.m p.n p.k (start p thread) 6 (by decide)
  have c:=copy_pointer_prefix_frame p thread p.m p.n p.k p.a p.b (start p thread) 20 (by decide)
  have s:=shared_init_prefix_frame p thread p.m p.n p.k p.a p.b (start p thread) 29 (by decide)
  have pc:=active_dispatch_pc p thread p.m p.n (start p thread) first.1 active
  refine ⟨?_,?_,?_,?_⟩
  · change (sharedInitPrefix _ _ _ _ _ _ _ _ _).pc=75
    rw [s.1,c.1,t.1,pc]
  · exact s.2.1.trans (c.2.1.trans (t.2.1.trans first.2.1))
  · exact s.2.2.1.trans (c.2.2.1.trans (t.2.2.1.trans first.2.2.1))
  · change (sharedInitPrefix _ _ _ _ _ _ _ _ _).instruction=76
    rw [s.2.2.2.1,c.2.2.2.1,t.2.2.2.1,first.2.2.2]

theorem entry_registers (p : Params) (thread : ThreadCoord (geometry p))
    (active : tileInactive p thread p.m p.n=false) :
    LoopRegisters p thread (inputs p)
      (aCopySource p thread p.n p.k p.a) (bCopySource p thread p.n p.k p.b)
      0 (fun _=>0) (entry p thread) := by
  apply LoopRegisters.initial p thread (inputs p)
  · exact initialized_loop_registers p thread p.m p.n p.k p.a p.b
      (start p thread) (start_registers p thread 5) active
  · intro slot
    exact (Verification.shared_initial_keeps_parameters p thread p.m p.n p.k
      p.a p.b (start p thread) active slot).trans (start_registers p thread slot)

/-- Positive finite inactive path, without Consistent or Complete premises. -/
theorem actual_inactive_exit (p : Params) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (tail : Oracle)
    (inactive : tileInactive p thread p.m p.n=true) :
    runState p profile thread tail 21=
      exitResult p thread (afterTileGuard p thread p.m p.n (start p thread)) :=
  inactive_actual_exit p profile thread tail p.m p.n
    (start p thread) (start_control p thread).2.1 inactive
    (actual_dispatch profile p thread tail)

theorem actual_entry (p : Params) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (tail : Oracle)
    (active : tileInactive p thread p.m p.n=false) :
    runState p profile thread tail 75=entry p thread :=
  actual_initial_loop_entry profile p thread tail active

#print axioms entry_control
#print axioms entry_registers
#print axioms actual_inactive_exit
#print axioms actual_entry
end AmpereTiledMatmul.Witness
