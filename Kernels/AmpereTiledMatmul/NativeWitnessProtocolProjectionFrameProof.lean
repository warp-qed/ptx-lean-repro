import Kernels.AmpereTiledMatmul.NativeWitnessObserverValueFrameProof
import Common.Proof.Execution.Trace.FilteredPrefixLookupRules

namespace AmpereTiledMatmul.NativeWitness
open PTX.Model NativeFrame Witness
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

section
variable (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat) (pre : Pre p initial a b)
    (larger : MemoryEnvironment) (extension : Source.NativeMemoryExtends (memory p) larger)
    (domain : GlobalObservationDomain larger.layout) (bytes : PhysicalByte → SymbolicByte)

include extension in
/-- Full original and enlarged observations have identical lookups for
projections which erase synthetic Observers. Actual IDs are retained. -/
theorem projected_lookup_eq {α : Type} (project : Event SymbolicByte → Option α)
    (invisible : ∀ launch site value,project (observerEvent launch site value)=none) (id : Nat) :
    ((observed p profile initial a b pre larger domain bytes).events[id]?).bind project=
      ((Witness.observed p profile initial a b pre).events[id]?).bind project := by
  have originalEvents : (Witness.observed p profile initial a b pre).events=
      coreEvents p profile initial a b pre larger++(Witness.observed p profile initial a b pre).observerEvents :=
    congrArg (fun events=>[⟨.boundary p.launch,.boundary .kernelStart⟩]++events++
      [⟨.boundary p.launch,.boundary .kernelEnd⟩]++(Witness.observed p profile initial a b pre).observerEvents)
      (program_events_eq p profile initial a b pre larger extension).symm
  rw [observed_events_eq,originalEvents]
  have current:=projected_lookup_append_of_tail_none (coreEvents p profile initial a b pre larger)
    (observed p profile initial a b pre larger domain bytes).observerEvents project (by
      intro event member
      obtain ⟨site,_,rfl⟩:=List.mem_map.mp member
      exact invisible _ _ _) id
  have original:=projected_lookup_append_of_tail_none (coreEvents p profile initial a b pre larger)
    (Witness.observed p profile initial a b pre).observerEvents project (by
      intro event member
      obtain ⟨site,_,rfl⟩:=List.mem_map.mp member
      exact invisible _ _ _) id
  exact current.trans original.symm

include extension in
theorem program_point_lookup_eq (id : Nat) :
    ((observed p profile initial a b pre larger domain bytes).events[id]?).bind Event.programPoint=
      ((Witness.observed p profile initial a b pre).events[id]?).bind Event.programPoint :=
  projected_lookup_eq p profile initial a b pre larger extension domain bytes Event.programPoint
    (by intro launch site value;rfl) id

include extension in
theorem source_barrier_matching_eq :
    sourceBarrierMatching (observed p profile initial a b pre larger domain bytes)=
      sourceBarrierMatching (Witness.observed p profile initial a b pre) := by
  unfold sourceBarrierMatching
  congr 1
  funext id
  rw [program_point_lookup_eq p profile initial a b pre larger extension domain bytes id]

include extension in
theorem source_mma_matching_eq :
    sourceMmaMatching (observed p profile initial a b pre larger domain bytes)=
      sourceMmaMatching (Witness.observed p profile initial a b pre) := by
  unfold sourceMmaMatching
  congr 1
  funext id
  rw [program_point_lookup_eq p profile initial a b pre larger extension domain bytes id]

include extension in
theorem source_ld_matching_eq :
    sourceLdMatching (observed p profile initial a b pre larger domain bytes)=
      sourceLdMatching (Witness.observed p profile initial a b pre) := by
  unfold sourceLdMatching
  congr 1
  funext id
  rw [program_point_lookup_eq p profile initial a b pre larger extension domain bytes id]

end
#print axioms projected_lookup_eq
#print axioms source_barrier_matching_eq
#print axioms source_mma_matching_eq
#print axioms source_ld_matching_eq
end AmpereTiledMatmul.NativeWitness
