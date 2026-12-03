import Kernels.AmpereTiledMatmul.SharedInitProof
namespace AmpereTiledMatmul
open PTX.Model

/-- The six values actually returned by a completed execution's parameter
loads. They are not asserted equal to the launch specification's Params. -/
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

private theorem answer64 (slot : ParameterSlot) (low : slot.val<3)
    (answer : ParameterAnswer slot) : ∃ value : BitVec 64,answer.value=.bits 64 value := by
  have typed:=answer.typed
  cases he : answer.value with
  | predicate value=>simp [he,slotType,low,ScalarType.accepts] at typed
  | real format value=>simp [he,slotType,low,ScalarType.accepts] at typed
  | packedReal format lanes values=>simp [he,slotType,low,ScalarType.accepts] at typed
  | bits width value=>
    have widthEq : width=64:=by simpa [slotType,low,ScalarType.accepts,IntegerWidth.bits,he] using typed
    subst width
    exact ⟨value,rfl⟩

private theorem answer32 (slot : ParameterSlot) (high : ¬slot.val<3)
    (answer : ParameterAnswer slot) : ∃ value : BitVec 32,answer.value=.bits 32 value := by
  have typed:=answer.typed
  cases he : answer.value with
  | predicate value=>simp [he,slotType,high,ScalarType.accepts] at typed
  | real format value=>simp [he,slotType,high,ScalarType.accepts] at typed
  | packedReal format lanes values=>simp [he,slotType,high,ScalarType.accepts] at typed
  | bits width value=>
    have widthEq : width=32:=by simpa [slotType,high,ScalarType.accepts,IntegerWidth.bits,he] using typed
    subst width
    exact ⟨value,rfl⟩

theorem complete_actual_parameter_registers (p : Params) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (steps : Nat)
    (hexit : (runState p profile thread O steps).status=.exited) :
    ∃ inputs : ReadParams,∀ slot : ParameterSlot,
      (runState p profile thread O 6).registers (slotDst slot)=some (inputs.value slot) := by
  obtain ⟨answers,_,hprefix⟩:=complete_parameter_normal_form p profile thread O steps hexit
  obtain ⟨a,ha⟩:=answer64 0 (by decide) (answers 0)
  obtain ⟨b,hb⟩:=answer64 1 (by decide) (answers 1)
  obtain ⟨c,hc⟩:=answer64 2 (by decide) (answers 2)
  obtain ⟨m,hm⟩:=answer32 3 (by decide) (answers 3)
  obtain ⟨n,hn⟩:=answer32 4 (by decide) (answers 4)
  obtain ⟨k,hk⟩:=answer32 5 (by decide) (answers 5)
  refine ⟨⟨a,b,c,m,n,k⟩,?_⟩
  intro slot
  rw [hprefix 6 (by decide)]
  have reg:=parameter_prefix_register p thread answers slot
  fin_cases slot <;> simpa [ReadParams.value,ha,hb,hc,hm,hn,hk] using reg

/-- All actual completed paths either exit on the tile guard, or execute the
entire original parameter/coordinate/tile/global/shared/accumulator prefix.
This is a trace classification, not a proof of the missing parameter binding. -/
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
