import Kernels.HopperMatmulParam.WitnessMemoryValueBoundaryProof
namespace HopperMatmulParam.Witness
open PTX.Model
set_option maxHeartbeats 8000000
set_option maxRecDepth 32768
section
variable (p : Params) (profile : MachineProfile) (initial : InitialMemory)
  (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
local notation "g" => ConsistencyWitness.graph (matrixMemoryWitness p profile initial a b pre) (matrixObserved p profile initial a b pre)
local notation "cause" => ConsistencyWitness.cause (matrixMemoryWitness p profile initial a b pre) (matrixObserved p profile initial a b pre)

/-- Immutable physical bytes have initial RF, using actual absence of
writers; no condition is added to the kernel's original Pre. -/
theorem matrix_memory_initial_source_of_no_writers (byte : PhysicalByte) (read : Nat)
    (source : WriteSource)
    (absent : ∀ write value,¬ (g).toByteGraph.writes write byte value)
    (readsFrom : matrixRF p profile initial a b pre byte source read) :
    source = .initial := by
  cases source with
  | initial => rfl
  | event write =>
    obtain ⟨value,written⟩ := (matrix_memory_rf_endpoints p profile initial a b pre byte (.event write) read readsFrom).2
    exact False.elim (absent write value written)

/-- Causal interval reasoning identifies the current actual writer using
only already-proved facts; it neither assumes nor proves ValueAgreement. -/
theorem matrix_memory_source_of_current_interval (byte : PhysicalByte) (read current : Nat)
    (value : SymbolicByte) (source : WriteSource)
    (written : (g).toByteGraph.writes current byte value)
    (visible : cause byte current read)
    (interval : ∀ other otherValue,(g).toByteGraph.writes other byte otherValue →
      other = current ∨ cause byte other current ∨ cause byte read other)
    (readsFrom : matrixRF p profile initial a b pre byte source read) :
    source = .event current := by
  have before := matrix_memory_cause_clock_key p profile initial a b pre byte current read visible
  have eligible := matrix_memory_writer_eligible p profile initial a b pre byte current read ⟨value,written⟩ before
  cases source with
  | initial =>
    have empty := matrix_memory_initial_no_eligible p profile initial a b pre byte read readsFrom
    rw [empty] at eligible
    cases eligible
  | event other =>
    obtain ⟨otherValue,otherWritten⟩ := (matrix_memory_rf_endpoints p profile initial a b pre byte (.event other) read readsFrom).2
    rcases interval other otherValue otherWritten with same | earlier | later
    · rw [same]
    · have otherBefore := matrix_memory_cause_clock_key p profile initial a b pre byte other current earlier
      have maximal := matrix_memory_selected_maximal p profile initial a b pre byte other read current readsFrom eligible
      exact False.elim (clock_key_before_not_reverse otherBefore maximal)
    · have readBefore := matrix_memory_cause_clock_key p profile initial a b pre byte read other later
      have sourceBefore := matrix_memory_rf_key_before p profile initial a b pre byte other read readsFrom
      exact False.elim (clock_key_before_irreflexive _ (clock_key_before_transitive readBefore sourceBefore))
end
#print axioms matrix_memory_initial_source_of_no_writers
#print axioms matrix_memory_source_of_current_interval
end HopperMatmulParam.Witness
