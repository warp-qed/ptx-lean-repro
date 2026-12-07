import Kernels.HopperMatmulParam.WitnessMemoryEndpointProof
namespace HopperMatmulParam.Witness
open PTX.Model
set_option maxHeartbeats 8000000
set_option maxRecDepth 32768

theorem matrix_memory_coherence_structure
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b) :
    ((matrixMemoryWitness p profile initial a b pre).graph
      (matrixObserved p profile initial a b pre)).toByteGraph.CoherenceStructure := by
  refine ⟨?_,?_,matrix_memory_co_endpoints p profile initial a b pre,?_⟩
  · intro byte source edge
    change matrixCO p profile initial a b pre byte source source at edge
    obtain ⟨existsFirst,existsLast,order⟩ := edge
    cases source with
    | initial => exact order
    | event id => exact clock_key_before_irreflexive _ order
  · intro byte source middle target first last
    change matrixCO p profile initial a b pre byte source middle at first
    change matrixCO p profile initial a b pre byte middle target at last
    obtain ⟨sourceExists,middleExists,orderFirst⟩ := first
    obtain ⟨_,targetExists,orderLast⟩ := last
    change matrixCO p profile initial a b pre byte source target
    refine ⟨sourceExists,targetExists,?_⟩
    cases source <;> cases middle <;> cases target
    all_goals first
      | exact False.elim orderFirst
      | exact False.elim orderLast
      | trivial
      | exact clock_key_before_transitive orderFirst orderLast
  · intro byte write value written
    change matrixCO p profile initial a b pre byte .initial (.event write)
    exact ⟨⟨_,rfl⟩,⟨value,written⟩,True.intro⟩

#print axioms matrix_memory_coherence_structure

theorem matrix_memory_initial_no_eligible
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b) (byte : PhysicalByte) (read : Nat)
    (edge : matrixRF p profile initial a b pre byte .initial read) :
    matrixEligibleWriters p profile initial a b pre byte read = [] := by
  have sourceEq := edge.1
  unfold matrixSelectedSource at sourceEq
  cases selected : (matrixEligibleWriters p profile initial a b pre byte read).argmax
      (fun write => matrixOrderedKey (matrixMemoryKey p profile initial a b pre write)) with
  | none => exact List.argmax_eq_none.mp selected
  | some write => simp only [selected] at sourceEq; cases sourceEq

theorem matrix_memory_selected_maximal
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b) (byte : PhysicalByte) (write read other : Nat)
    (edge : matrixRF p profile initial a b pre byte (.event write) read)
    (eligible : other ∈ matrixEligibleWriters p profile initial a b pre byte read) :
    (matrixMemoryKey p profile initial a b pre other).NotAfter (matrixMemoryKey p profile initial a b pre write) := by
  have sourceEq := edge.1
  unfold matrixSelectedSource at sourceEq
  cases selected : (matrixEligibleWriters p profile initial a b pre byte read).argmax
      (fun write => matrixOrderedKey (matrixMemoryKey p profile initial a b pre write)) with
  | none => simp only [selected] at sourceEq; cases sourceEq
  | some actual =>
    have writers : write = actual := WriteSource.event.inj (by simpa only [selected] using sourceEq)
    subst actual
    have maximal := List.not_lt_of_mem_argmax eligible
      (show write ∈ (matrixEligibleWriters p profile initial a b pre byte read).argmax
        (fun id => matrixOrderedKey (matrixMemoryKey p profile initial a b pre id)) from by rw [selected]; rfl)
    apply (clock_key_not_after_iff_not_before _ _).mpr
    intro wrong
    exact maximal ((matrix_ordered_key_lt _ _).mpr wrong)

#print axioms matrix_memory_initial_no_eligible
#print axioms matrix_memory_selected_maximal
end HopperMatmulParam.Witness
