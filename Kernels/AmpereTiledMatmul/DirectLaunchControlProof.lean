import Kernels.AmpereTiledMatmul.ActualPrefixProof
import Kernels.AmpereTiledMatmul.ParameterValueProof
import Common.PTX.MemoryModel.Consistency

namespace AmpereTiledMatmul.Verification
open PTX.Model
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

/-- Existing completed-path consumers may retain their general interface;
direct parameter registers require none of its memory-law hypotheses. -/
theorem consistent_parameter_registers (p : Params) (profile : MachineProfile)
    (initial : InitialMemory) (a : Matrix p.m.toNat p.k.toNat)
    (b : Matrix p.k.toNat p.n.toNat) (_pre : Pre p initial a b)
    (e : ObservedExecution (kernel p profile initial)) (_consistent : Consistent e)
    (_complete : e.execution.Complete) (thread : ThreadCoord (geometry p)) (slot : ParameterSlot) :
    (runState p profile thread (e.execution.oracle thread) 6).registers (slotDst slot)=
      some (expectedParameterValue p slot) :=
  direct_parameter_register_value p profile thread (e.execution.oracle thread) slot

/-- The original launch fixes both the inactive branch and the active prefix.
No Oracle-value or additional consistency constraint supplies this fact. -/
theorem consistent_actual_loop_entry_or_inactive_exit (p : Params) (profile : MachineProfile)
    (initial : InitialMemory) (a : Matrix p.m.toNat p.k.toNat)
    (b : Matrix p.k.toNat p.n.toNat) (_pre : Pre p initial a b)
    (e : ObservedExecution (kernel p profile initial)) (_consistent : Consistent e)
    (complete : e.execution.Complete) (thread : ThreadCoord (geometry p)) :
    (tileInactive p thread p.m p.n=true ∧
      runState p profile thread (e.execution.oracle thread) 21=exitResult p thread
        (afterTileGuard p thread p.m p.n (runState p profile thread (e.execution.oracle thread) 6))) ∨
    (tileInactive p thread p.m p.n=false ∧
      runState p profile thread (e.execution.oracle thread) 75=
        sharedInitPrefix p thread p.m p.n p.k p.a p.b
          (runState p profile thread (e.execution.oracle thread) 6) 29) := by
  let O:=e.execution.oracle thread
  have rm : (runState p profile thread O 6).registers 1=some (.bits 32 p.m):=
    actual_parameter_register p profile thread O 3
  have rn : (runState p profile thread O 6).registers 2=some (.bits 32 p.n):=
    actual_parameter_register p profile thread O 4
  have rk : (runState p profile thread O 6).registers 3=some (.bits 32 p.k):=
    actual_parameter_register p profile thread O 5
  have ra : (runState p profile thread O 6).registers 25=some (.bits 64 p.a):=
    actual_parameter_register p profile thread O 0
  have rb : (runState p profile thread O 6).registers 26=some (.bits 64 p.b):=
    actual_parameter_register p profile thread O 1
  obtain ⟨hpc,hs,_,_,_⟩:=complete_parameter_prefix p profile thread O
    (e.execution.steps thread) (complete thread) 6 (by decide)
  have h18:=complete_coordinate_prefix p profile thread O (e.execution.steps thread)
    (complete thread) p.m p.n rm rn 12 (by decide)
  have h20:=tile_guard_of_coordinates p profile thread O p.m p.n _ hpc hs h18
  cases active : tileInactive p thread p.m p.n with
  | true=>
    exact Or.inl ⟨rfl,inactive_actual_exit p profile thread O p.m p.n _ hs active h20⟩
  | false=>
    have h26:=actual_tile_addresses_of_dispatch p profile thread O p.m p.n p.k
      _ hpc hs rk active h20 6 (by decide)
    have h46:=actual_copy_pointers_of_tile_addresses p profile thread O p.m p.n p.k
      p.a p.b _ hpc hs ra rb active h26 20 (by decide)
    have h75:=actual_shared_init_of_copy_pointers p profile thread O p.m p.n p.k
      p.a p.b _ hpc hs active h46 29 (by decide)
    exact Or.inr ⟨rfl,h75⟩

#print axioms consistent_parameter_registers
#print axioms consistent_actual_loop_entry_or_inactive_exit
end AmpereTiledMatmul.Verification
