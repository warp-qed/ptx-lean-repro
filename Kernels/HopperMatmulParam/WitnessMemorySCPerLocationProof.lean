import Kernels.HopperMatmulParam.WitnessMemoryStructuralLawsProof
namespace HopperMatmulParam.Witness
open PTX.Model
set_option maxHeartbeats 8000000
set_option maxRecDepth 32768

/-- The original moral-strength condition is retained. With an actual weak
writer it forces one of the two real PO directions; the maximal predecessor
choice excludes the backward FR case. -/
theorem matrix_memory_strong_communication_key
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b) (first last : Nat)
    (strong : ((matrixMemoryWitness p profile initial a b pre).graph
      (matrixObserved p profile initial a b pre)).toByteGraph.strong
        ((matrixMemoryWitness p profile initial a b pre).graph (matrixObserved p profile initial a b pre)).po first last)
    (communication : ((matrixMemoryWitness p profile initial a b pre).graph
      (matrixObserved p profile initial a b pre)).toByteGraph.communication first last) :
    (matrixMemoryKey p profile initial a b pre first).Before (matrixMemoryKey p profile initial a b pre last) := by
  obtain ⟨byte,rf | co | ⟨different,fr⟩⟩ := communication
  · exact matrix_memory_rf_key_before p profile initial a b pre byte first last rf
  · exact co.2.2
  · obtain ⟨source,readsFrom,coherence⟩ := fr
    have actualCo : matrixCO p profile initial a b pre byte source (.event last) := coherence
    obtain ⟨value,written⟩ := actualCo.2.1
    have directions := matrix_memory_strong_with_written_po p profile initial a b pre first last byte value written strong
    rcases directions with before | reverse
    · exact matrix_memory_po_key_before p profile initial a b pre first last before
    · exact False.elim (matrix_memory_no_earlier_source p profile initial a b pre byte last first source
        (matrix_memory_po_key_before p profile initial a b pre last first reverse) actualCo readsFrom)

/-- Full original SC-per-location, for every allowed morally strong slice.
No Fence-SC axiom or global scheduling order is introduced. -/
theorem matrix_memory_sc_per_location
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b) :
    ((matrixMemoryWitness p profile initial a b pre).graph
      (matrixObserved p profile initial a b pre)).toByteGraph.SCPerLocation
        ((matrixMemoryWitness p profile initial a b pre).graph (matrixObserved p profile initial a b pre)).po := by
  intro slice strength id path
  have increasing : (matrixMemoryKey p profile initial a b pre id).Before (matrixMemoryKey p profile initial a b pre id) := by
    apply Rel.tc_of_transitive (r := fun x y =>
      (matrixMemoryKey p profile initial a b pre x).Before (matrixMemoryKey p profile initial a b pre y))
      (fun {_ _ _} first last => clock_key_before_transitive first last)
    apply Rel.tc_mono ?_ path
    rintro first last ⟨inFirst,edge,inLast⟩
    rcases edge with po | ⟨strong,communication⟩
    · exact matrix_memory_po_key_before p profile initial a b pre first last po
    · exact matrix_memory_strong_communication_key p profile initial a b pre first last strong communication
  exact clock_key_before_irreflexive _ increasing

#print axioms matrix_memory_strong_communication_key
#print axioms matrix_memory_sc_per_location
end HopperMatmulParam.Witness
