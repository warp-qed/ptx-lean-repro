import Kernels.AmpereTiledMatmul.NativeWitnessProgramKeyFrameProof

namespace AmpereTiledMatmul.NativeWitness
open PTX.Model NativeFrame Witness
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

/-- Finite inventory of ACTUAL writes to one physical byte. It includes
shared writes when an additional global view observes their physical bytes. -/
noncomputable def writtenIds (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat) (pre : Pre p initial a b)
    (larger : MemoryEnvironment) (byte : PhysicalByte) : Finset Nat := by
  classical
  exact (Finset.range (coreEvents p profile initial a b pre larger).length).filter
    (fun id=>∃ value,(programGraph p profile initial a b pre larger).toByteGraph.writes id byte value)

theorem written_ids_spec (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat) (pre : Pre p initial a b)
    (larger : MemoryEnvironment) (byte : PhysicalByte) (id : Nat) :
    id∈writtenIds p profile initial a b pre larger byte ↔
      id<(coreEvents p profile initial a b pre larger).length ∧
        ∃ value,(programGraph p profile initial a b pre larger).toByteGraph.writes id byte value := by
  classical
  simp only [writtenIds,Finset.mem_filter,Finset.mem_range]

/-- Select one maximal actual write for this existence construction. Its
key is a proof rank, not an extra PTX order or a new observation semantics. -/
noncomputable def selectedProgramSource (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat) (pre : Pre p initial a b)
    (larger : MemoryEnvironment) (byte : PhysicalByte) : WriteSource := by
  classical
  exact if present : (writtenIds p profile initial a b pre larger byte).Nonempty then
    .event (Classical.choose (Finset.exists_max_image (writtenIds p profile initial a b pre larger byte)
      (coreKey p profile initial a b pre larger) present))
  else .initial

theorem selected_program_source_exists (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat) (pre : Pre p initial a b)
    (larger : MemoryEnvironment) (byte : PhysicalByte) :
    (programGraph p profile initial a b pre larger).toByteGraph.sourceExists byte
      (selectedProgramSource p profile initial a b pre larger byte) := by
  classical
  unfold selectedProgramSource
  split
  · rename_i present
    have chosen:=Classical.choose_spec (Finset.exists_max_image (writtenIds p profile initial a b pre larger byte)
      (coreKey p profile initial a b pre larger) present)
    exact (written_ids_spec p profile initial a b pre larger byte _).mp chosen.1 |>.2
  · exact ⟨initial byte,rfl⟩

/-- The explicit Observer choice is a value of the selected actual source,
including shared backing. Its full rf/co/protocol consistency is separate. -/
noncomputable def finalByte (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat) (pre : Pre p initial a b)
    (larger : MemoryEnvironment) (byte : PhysicalByte) : SymbolicByte :=
  Classical.choose (selected_program_source_exists p profile initial a b pre larger byte)

theorem final_byte_source_value (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat) (pre : Pre p initial a b)
    (larger : MemoryEnvironment) (byte : PhysicalByte) :
    (programGraph p profile initial a b pre larger).toByteGraph.sourceValue byte
      (selectedProgramSource p profile initial a b pre larger byte)
      (finalByte p profile initial a b pre larger byte) :=
  Classical.choose_spec (selected_program_source_exists p profile initial a b pre larger byte)

theorem selected_program_write_max (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat) (pre : Pre p initial a b)
    (larger : MemoryEnvironment) (byte : PhysicalByte) (write : Nat)
    (selected : selectedProgramSource p profile initial a b pre larger byte=.event write) :
    write∈writtenIds p profile initial a b pre larger byte ∧
      ∀ other∈writtenIds p profile initial a b pre larger byte,
        coreKey p profile initial a b pre larger other≤coreKey p profile initial a b pre larger write := by
  classical
  unfold selectedProgramSource at selected
  split at selected
  · rename_i present
    have chosen:=Classical.choose_spec (Finset.exists_max_image (writtenIds p profile initial a b pre larger byte)
      (coreKey p profile initial a b pre larger) present)
    have same:=WriteSource.event.inj selected
    simpa only [same] using chosen
  · cases selected

theorem selected_program_initial_no_write (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat) (pre : Pre p initial a b)
    (larger : MemoryEnvironment) (byte : PhysicalByte)
    (selected : selectedProgramSource p profile initial a b pre larger byte=.initial) :
    ∀ id value,¬(programGraph p profile initial a b pre larger).toByteGraph.writes id byte value := by
  classical
  unfold selectedProgramSource at selected
  split at selected
  · cases selected
  · rename_i absent
    intro id value written
    have bound:=write_event_id_bound (programGraph p profile initial a b pre larger) id byte value written
    exact absent ⟨id,(written_ids_spec p profile initial a b pre larger byte id).mpr ⟨bound,⟨value,written⟩⟩⟩

#print axioms selected_program_source_exists
#print axioms final_byte_source_value
#print axioms selected_program_write_max
#print axioms selected_program_initial_no_write
end AmpereTiledMatmul.NativeWitness
