import Kernels.AmpereTiledMatmul.ActualPrefixProof
import Kernels.AmpereTiledMatmul.SharedLayoutProof

namespace AmpereTiledMatmul.ParameterDependencyForward
open PTX.Model
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

/-- Original admissible launch and selected raw reads. The full consistency
and failed Post are proved in BootstrapCounterexample, using the unchanged
public model; this file constructs the initial actual execution prefix only. -/
def params : Params:=⟨⟨0,0⟩,2,1,32,8,16,4096,8192,12288⟩
def a : Matrix params.m.toNat params.k.toNat:=fun _ _=>1
def b : Matrix params.k.toNat params.n.toNat:=fun _ _=>1
noncomputable def initial : InitialMemory:=initialFor params a b (fun _=>.bits 0)

theorem original_pre : Pre params initial a b := by
  apply initialFor_pre
  · simp [geometry,params,LaunchGeometry.structuralValidity]
  · decide
  · decide
  · decide
  · decide
  · decide
  · intro buffer positive;cases buffer <;> decide
  · intro buffer;cases buffer <;> decide
  · intro first second distinct
    cases first <;> cases second <;>
      first | exact False.elim (distinct rfl) | decide

def thread (cta : Fin 2) (lane : Fin 32) : ThreadCoord (geometry params):=
  ⟨⟨cta,⟨0,by decide⟩,⟨0,by decide⟩⟩,⟨lane,⟨0,by decide⟩,⟨0,by decide⟩⟩⟩
def inputs (cta : Fin 2) : ReadParams:=
  ⟨params.a,params.b,(if cta.val=0 then params.a+512 else params.c),
    params.m,params.n,(if cta.val=0 then 0 else params.k)⟩

def answers (cta : Fin 2) : ∀ slot : ParameterSlot,ParameterAnswer slot :=
  Fin.cases ⟨.bits 64 (inputs cta).a,encodeInteger .w64 (inputs cta).a,rfl,rfl,rfl⟩ (Fin.cases ⟨.bits 64 (inputs cta).b,encodeInteger .w64 (inputs cta).b,rfl,rfl,rfl⟩ (Fin.cases ⟨.bits 64 (inputs cta).c,encodeInteger .w64 (inputs cta).c,rfl,rfl,rfl⟩ (Fin.cases ⟨.bits 32 (inputs cta).m,encodeInteger .w32 (inputs cta).m,rfl,rfl,rfl⟩ (Fin.cases ⟨.bits 32 (inputs cta).n,encodeInteger .w32 (inputs cta).n,rfl,rfl,rfl⟩ (Fin.cases ⟨.bits 32 (inputs cta).k,encodeInteger .w32 (inputs cta).k,rfl,rfl,rfl⟩ (fun i=>Fin.elim0 i))))))

theorem answers_value (cta : Fin 2) (slot : ParameterSlot) :
    (answers cta slot).value=(inputs cta).value slot := by
  fin_cases slot <;> rfl

def oracle (cta : Fin 2) (tail : Oracle) : Oracle:=fun query=>
  if h : query<6 then .scalar (answers cta ⟨query,h⟩).value else tail query

theorem oracle_parameter (cta : Fin 2) (tail : Oracle) (slot : ParameterSlot) :
    oracle cta tail slot.val=.scalar (answers cta slot).value := by
  simp [oracle,slot.isLt]

/-- Construct the six actual ld.param steps positively; do not assume exit
and do not normalize the entire noncomputable interpreter at once. -/
theorem actual_parameter_prefix (profile : MachineProfile)
    (cta : Fin 2) (lane : Fin 32) (tail : Oracle) :
    ∀ count,count≤6 →
      runState params profile (thread cta lane) (oracle cta tail) count=
        parameterPrefix params (thread cta lane) (answers cta) count := by
  intro count
  induction count with
  | zero=>intro _;rfl
  | succ count ih=>
    intro bound
    have low : count<6:=by omega
    let slot : ParameterSlot:=⟨count,low⟩
    let start:=parameterPrefix params (thread cta lane) (answers cta) count
    have frame:=parameter_prefix_frame params (thread cta lane) (answers cta) count (by omega)
    obtain ⟨pc,status,query,instruction⟩:=frame
    have answer : oracle cta tail start.query=.scalar (answers cta slot).value := by
      change oracle cta tail (parameterPrefix params (thread cta lane) (answers cta) count).query=_
      rw [query]
      exact oracle_parameter cta tail slot
    have load:=actual_parameter_load params (thread cta lane) start slot
      (answers cta slot).value (answers cta slot).encoded (answers cta slot).size
      (answers cta slot).typed (answers cta slot).encoding (oracle cta tail) answer
    have fetch : program[count]?=some ⟨none,.load (parameterLoad slot)⟩:=
      source_parameter_fetch slot
    change MachineState.tick program (geometry params) (thread cta lane) profile (memory params)
      (oracle cta tail) (runState params profile (thread cta lane) (oracle cta tail) count)=_
    rw [ih (by omega)]
    simp only [parameterPrefix,low,↓reduceDIte]
    change MachineState.tick program (geometry params) (thread cta lane) profile (memory params)
      (oracle cta tail) start=_
    change start.pc=count at pc
    change start.status=.running at status
    simp only [MachineState.tick,status,pc,fetch,MachineState.step,MachineState.evalOpcode,load]
    rfl

theorem actual_parameter_registers (profile : MachineProfile)
    (cta : Fin 2) (lane : Fin 32) (tail : Oracle) (slot : ParameterSlot) :
    (runState params profile (thread cta lane) (oracle cta tail) 6).registers (slotDst slot)=
      some ((inputs cta).value slot) := by
  rw [actual_parameter_prefix profile cta lane tail 6 (by decide),
    parameter_prefix_register,answers_value]

#print axioms original_pre
#print axioms answers_value
#print axioms oracle_parameter
#print axioms actual_parameter_prefix
#print axioms actual_parameter_registers
end AmpereTiledMatmul.ParameterDependencyForward

namespace AmpereTiledMatmul.ParameterDependencyForward
open PTX.Model
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

def start (cta : Fin 2) (lane : Fin 32) : MachineState:=
  parameterPrefix params (thread cta lane) (answers cta) 6

theorem start_control (cta : Fin 2) (lane : Fin 32) :
    (start cta lane).pc=6 ∧ (start cta lane).status=.running ∧
    (start cta lane).query=6 ∧ (start cta lane).instruction=7 :=
  parameter_prefix_frame params (thread cta lane) (answers cta) 6 (by decide)

theorem start_registers (cta : Fin 2) (lane : Fin 32) (slot : ParameterSlot) :
    (start cta lane).registers (slotDst slot)=some ((inputs cta).value slot) := by
  rw [start,parameter_prefix_register,answers_value]

theorem actual_coordinates (profile : MachineProfile)
    (cta : Fin 2) (lane : Fin 32) (tail : Oracle) :
    ∀ count,count≤12 →
      runState params profile (thread cta lane) (oracle cta tail) (6+count)=
        coordinatePrefix params (thread cta lane) params.m params.n (start cta lane) count := by
  have frame:=start_control cta lane
  have rm : (start cta lane).registers 1=some (.bits 32 params.m):=
    start_registers cta lane 3
  have rn : (start cta lane).registers 2=some (.bits 32 params.n):=
    start_registers cta lane 4
  intro count hc
  induction count with
  | zero=>exact actual_parameter_prefix profile cta lane tail 6 (by decide)
  | succ count ih=>
    let i : Fin 12:=⟨count,by omega⟩
    have current:=coordinate_prefix_frame params (thread cta lane) params.m params.n
      (start cta lane) count (by omega)
    exact MachineState.run_step_of_eval program (geometry params) (thread cta lane) profile (memory params)
      (oracle cta tail) (6+count) _ _ (.scalar (coordinateOpcode i)) (ih (by omega))
      (current.2.1.trans frame.2.1)
      (by rw [current.1,frame.1];exact coordinate_source_fetch i)
      (actual_coordinate_step params profile (thread cta lane) (oracle cta tail)
        (start cta lane) params.m params.n rm rn i)

theorem all_tiles_active (cta : Fin 2) (lane : Fin 32) :
    tileInactive params (thread cta lane) params.m params.n=false := by
  fin_cases cta <;> fin_cases lane <;> decide

theorem actual_dispatch (profile : MachineProfile)
    (cta : Fin 2) (lane : Fin 32) (tail : Oracle) :
    runState params profile (thread cta lane) (oracle cta tail) 20=
      afterTileGuard params (thread cta lane) params.m params.n (start cta lane) := by
  have frame:=start_control cta lane
  have h18:=actual_coordinates profile cta lane tail 12 (by decide)
  exact tile_guard_of_coordinates params profile (thread cta lane) (oracle cta tail)
    params.m params.n (start cta lane) frame.1 frame.2.1 h18

theorem actual_initial_loop_entry (profile : MachineProfile)
    (cta : Fin 2) (lane : Fin 32) (tail : Oracle) :
    runState params profile (thread cta lane) (oracle cta tail) 75=
      sharedInitPrefix params (thread cta lane) params.m params.n (inputs cta).k
        params.a params.b (start cta lane) 29 := by
  have frame:=start_control cta lane
  have rk : (start cta lane).registers 3=some (.bits 32 (inputs cta).k):=
    start_registers cta lane 5
  have ra : (start cta lane).registers 25=some (.bits 64 params.a):=
    start_registers cta lane 0
  have rb : (start cta lane).registers 26=some (.bits 64 params.b):=
    start_registers cta lane 1
  have active:=all_tiles_active cta lane
  have dispatch:=actual_dispatch profile cta lane tail
  have h26:=actual_tile_addresses_of_dispatch params profile (thread cta lane) (oracle cta tail)
    params.m params.n (inputs cta).k (start cta lane) frame.1 frame.2.1 rk active dispatch 6 (by decide)
  have h46:=actual_copy_pointers_of_tile_addresses params profile (thread cta lane) (oracle cta tail)
    params.m params.n (inputs cta).k params.a params.b (start cta lane) frame.1 frame.2.1
      ra rb active h26 20 (by decide)
  exact actual_shared_init_of_copy_pointers params profile (thread cta lane) (oracle cta tail)
    params.m params.n (inputs cta).k params.a params.b (start cta lane) frame.1 frame.2.1
      active h46 29 (by decide)

#print axioms start_control
#print axioms start_registers
#print axioms actual_coordinates
#print axioms all_tiles_active
#print axioms actual_dispatch
#print axioms actual_initial_loop_entry
end AmpereTiledMatmul.ParameterDependencyForward
