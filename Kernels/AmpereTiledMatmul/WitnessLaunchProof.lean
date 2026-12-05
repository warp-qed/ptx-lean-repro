import Kernels.AmpereTiledMatmul.ActualPrefixProof
import Kernels.AmpereTiledMatmul.SharedLayoutProof

namespace AmpereTiledMatmul.Witness
open PTX.Model
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

/-- Fixed launch inputs, shared by all candidates. -/
def inputs (p : Params) : ReadParams:=launchReadParams p

def answers (p : Params) : ∀ slot : ParameterSlot,ParameterArgument slot :=
  parameterArguments p

theorem answers_value (p : Params) (slot : ParameterSlot) :
    (answers p slot).value=(inputs p).value slot := launch_parameter_value p slot

/-- Actual deterministic parameter instructions, for an arbitrary oracle. -/
theorem actual_parameter_prefix (profile : MachineProfile)
    (p : Params) (thread : ThreadCoord (geometry p)) (tail : Oracle) :
    ∀ count,count≤6 →
      runState p profile thread tail count=
        parameterPrefix p thread (answers p) count :=
  AmpereTiledMatmul.actual_parameter_prefix p profile thread tail

theorem actual_parameter_registers (profile : MachineProfile)
    (p : Params) (thread : ThreadCoord (geometry p)) (tail : Oracle) (slot : ParameterSlot) :
    (runState p profile thread tail 6).registers (slotDst slot)=
      some ((inputs p).value slot) := by
  rw [actual_parameter_prefix profile p thread tail 6 (by decide),
    parameter_prefix_register,answers_value]

#print axioms answers_value
#print axioms actual_parameter_prefix
#print axioms actual_parameter_registers
def start (p : Params) (thread : ThreadCoord (geometry p)) : MachineState:=
  parameterPrefix p thread (answers p) 6

theorem start_control (p : Params) (thread : ThreadCoord (geometry p)) :
    (start p thread).pc=6 ∧ (start p thread).status=.running ∧
    (start p thread).query=0 ∧ (start p thread).instruction=7 :=
  parameter_prefix_frame p thread (answers p) 6 (by decide)

theorem start_registers (p : Params) (thread : ThreadCoord (geometry p)) (slot : ParameterSlot) :
    (start p thread).registers (slotDst slot)=some ((inputs p).value slot) := by
  rw [start,parameter_prefix_register,answers_value]

theorem actual_coordinates (profile : MachineProfile)
    (p : Params) (thread : ThreadCoord (geometry p)) (tail : Oracle) :
    ∀ count,count≤12 →
      runState p profile thread tail (6+count)=
        coordinatePrefix p thread p.m p.n (start p thread) count := by
  have frame:=start_control p thread
  have rm : (start p thread).registers 1=some (.bits 32 p.m):=
    start_registers p thread 3
  have rn : (start p thread).registers 2=some (.bits 32 p.n):=
    start_registers p thread 4
  intro count hc
  induction count with
  | zero=>exact actual_parameter_prefix profile p thread tail 6 (by decide)
  | succ count ih=>
    let i : Fin 12:=⟨count,by omega⟩
    have current:=coordinate_prefix_frame p thread p.m p.n
      (start p thread) count (by omega)
    exact MachineState.run_step_of_eval program (geometry p) thread profile (memory p)
      tail (6+count) _ _ (.scalar (coordinateOpcode i)) (ih (by omega))
      (current.2.1.trans frame.2.1)
      (by rw [current.1,frame.1];exact coordinate_source_fetch i)
      (actual_coordinate_step p profile thread tail
        (start p thread) p.m p.n rm rn i)

theorem actual_dispatch (profile : MachineProfile)
    (p : Params) (thread : ThreadCoord (geometry p)) (tail : Oracle) :
    runState p profile thread tail 20=
      afterTileGuard p thread p.m p.n (start p thread) := by
  have frame:=start_control p thread
  have h18:=actual_coordinates profile p thread tail 12 (by decide)
  exact tile_guard_of_coordinates p profile thread tail
    p.m p.n (start p thread) frame.1 frame.2.1 h18

theorem actual_initial_loop_entry (profile : MachineProfile)
    (p : Params) (thread : ThreadCoord (geometry p)) (tail : Oracle)
    (active : tileInactive p thread p.m p.n=false) :
    runState p profile thread tail 75=
      sharedInitPrefix p thread p.m p.n (inputs p).k
        p.a p.b (start p thread) 29 := by
  have frame:=start_control p thread
  have rk : (start p thread).registers 3=some (.bits 32 (inputs p).k):=
    start_registers p thread 5
  have ra : (start p thread).registers 25=some (.bits 64 p.a):=
    start_registers p thread 0
  have rb : (start p thread).registers 26=some (.bits 64 p.b):=
    start_registers p thread 1
  have dispatch:=actual_dispatch profile p thread tail
  have h26:=actual_tile_addresses_of_dispatch p profile thread tail
    p.m p.n (inputs p).k (start p thread) frame.1 frame.2.1 rk active dispatch 6 (by decide)
  have h46:=actual_copy_pointers_of_tile_addresses p profile thread tail
    p.m p.n (inputs p).k p.a p.b (start p thread) frame.1 frame.2.1
      ra rb active h26 20 (by decide)
  exact actual_shared_init_of_copy_pointers p profile thread tail
    p.m p.n (inputs p).k p.a p.b (start p thread) frame.1 frame.2.1
      active h46 29 (by decide)


#print axioms start_control
#print axioms start_registers
#print axioms actual_coordinates
#print axioms actual_dispatch
#print axioms actual_initial_loop_entry
end AmpereTiledMatmul.Witness
