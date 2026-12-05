import Kernels.AmpereTiledMatmul.SharedInitProof
namespace AmpereTiledMatmul
open PTX.Model

/-- Register representation of the six fixed launch parameters. -/
structure ReadParams where
  a : BitVec 64
  b : BitVec 64
  c : BitVec 64
  m : Word
  n : Word
  k : Word

def ReadParams.value (inputs : ReadParams) (slot : ParameterSlot) : Scalar :=
  match slot.val with
  | 0=>.bits 64 inputs.a | 1=>.bits 64 inputs.b | 2=>.bits 64 inputs.c
  | 3=>.bits 32 inputs.m | 4=>.bits 32 inputs.n | _=>.bits 32 inputs.k

def launchReadParams (p : Params) : ReadParams:=⟨p.a,p.b,p.c,p.m,p.n,p.k⟩

theorem launch_parameter_value (p : Params) (slot : ParameterSlot) :
    (parameterArguments p slot).value=(launchReadParams p).value slot := by
  fin_cases slot <;> rfl

theorem direct_actual_parameter_registers (p : Params) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (slot : ParameterSlot) :
    (runState p profile thread O 6).registers (slotDst slot)=
      some ((launchReadParams p).value slot) := by
  rw [actual_parameter_register,launch_parameter_value]

theorem complete_actual_parameter_registers (p : Params) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (steps : Nat)
    (_hexit : (runState p profile thread O steps).status=.exited) :
    ∃ inputs : ReadParams,∀ slot : ParameterSlot,
      (runState p profile thread O 6).registers (slotDst slot)=some (inputs.value slot) :=
  ⟨launchReadParams p,direct_actual_parameter_registers p profile thread O⟩

/-- All actual completed paths either exit on the tile guard, or execute the
entire original parameter/coordinate/tile/global/shared/accumulator prefix.
Parameter values are supplied by the deterministic launch reader. -/
theorem complete_actual_loop_entry_or_inactive_exit (p : Params) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (steps : Nat)
    (hexit : (runState p profile thread O steps).status=.exited) :
    ∃ inputs : ReadParams,
      (∀ slot : ParameterSlot,
        (runState p profile thread O 6).registers (slotDst slot)=some (inputs.value slot)) ∧
      ((tileInactive p thread inputs.m inputs.n=true ∧
        runState p profile thread O 21=exitResult p thread
          (afterTileGuard p thread inputs.m inputs.n (runState p profile thread O 6))) ∨
       (tileInactive p thread inputs.m inputs.n=false ∧
        runState p profile thread O 75=sharedInitPrefix p thread inputs.m inputs.n inputs.k
          inputs.a inputs.b (runState p profile thread O 6) 29)) := by
  obtain ⟨inputs,registers⟩:=complete_actual_parameter_registers p profile thread O steps hexit
  have rm : (runState p profile thread O 6).registers 1=some (.bits 32 inputs.m):=registers 3
  have rn : (runState p profile thread O 6).registers 2=some (.bits 32 inputs.n):=registers 4
  have rk : (runState p profile thread O 6).registers 3=some (.bits 32 inputs.k):=registers 5
  have ra : (runState p profile thread O 6).registers 25=some (.bits 64 inputs.a):=registers 0
  have rb : (runState p profile thread O 6).registers 26=some (.bits 64 inputs.b):=registers 1
  obtain ⟨hpc,hs,_,_,_⟩:=complete_parameter_prefix p profile thread O steps hexit 6 (by decide)
  have h18:=complete_coordinate_prefix p profile thread O steps hexit inputs.m inputs.n rm rn 12 (by decide)
  have h20:=tile_guard_of_coordinates p profile thread O inputs.m inputs.n _ hpc hs h18
  refine ⟨inputs,registers,?_⟩
  cases active : tileInactive p thread inputs.m inputs.n with
  | true=>
    exact Or.inl ⟨rfl,inactive_actual_exit p profile thread O inputs.m inputs.n _ hs active h20⟩
  | false=>
    have h26:=actual_tile_addresses_of_dispatch p profile thread O inputs.m inputs.n inputs.k
      _ hpc hs rk active h20 6 (by decide)
    have h46:=actual_copy_pointers_of_tile_addresses p profile thread O inputs.m inputs.n inputs.k
      inputs.a inputs.b _ hpc hs ra rb active h26 20 (by decide)
    have h75:=actual_shared_init_of_copy_pointers p profile thread O inputs.m inputs.n inputs.k
      inputs.a inputs.b _ hpc hs active h46 29 (by decide)
    exact Or.inr ⟨rfl,h75⟩

#print axioms complete_actual_parameter_registers
#print axioms complete_actual_loop_entry_or_inactive_exit
end AmpereTiledMatmul
