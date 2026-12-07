import Kernels.HopperMatmulParam.WitnessMemoryCoherenceStructureProof
import Kernels.HopperMatmulParam.GraphMemoryRegimeProof
namespace HopperMatmulParam.Witness
open PTX.Model
set_option maxHeartbeats 8000000
set_option maxRecDepth 32768

theorem matrix_memory_key_eq
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b) (id : Nat) :
    matrixGraphClockKey p profile initial a b pre (matrixMemoryWitness p profile initial a b pre) id =
      matrixMemoryKey p profile initial a b pre id := rfl

theorem matrix_memory_po_key_before
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b) (first last : Nat)
    (before : ((matrixMemoryWitness p profile initial a b pre).graph
      (matrixObserved p profile initial a b pre)).po first last) :
    (matrixMemoryKey p profile initial a b pre first).Before (matrixMemoryKey p profile initial a b pre last) := by
  simpa only [matrix_memory_key_eq] using
    matrix_po_clock_key p profile initial a b pre (matrixMemoryWitness p profile initial a b pre) first last before

theorem matrix_memory_write_id_bound
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b) (byte : PhysicalByte) (id : Nat)
    (sourcePresent : (matrixMemoryGraph p profile initial a b pre).toByteGraph.sourceExists byte (.event id)) :
    id < (matrixObserved p profile initial a b pre).events.length := by
  obtain ⟨value,operation,found,access,written,physical⟩ := sourcePresent
  change (matrixMemoryGraph p profile initial a b pre).memory? id = some operation at found
  cases here : (matrixMemoryGraph p profile initial a b pre).event? id with
  | none => simp [ExecutionGraph.memory?,here] at found
  | some event => exact (List.getElem?_eq_some_iff.mp here).1

theorem matrix_memory_writer_eligible
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b) (byte : PhysicalByte) (write read : Nat)
    (sourcePresent : (matrixMemoryGraph p profile initial a b pre).toByteGraph.sourceExists byte (.event write))
    (before : (matrixMemoryKey p profile initial a b pre write).Before (matrixMemoryKey p profile initial a b pre read)) :
    write ∈ matrixEligibleWriters p profile initial a b pre byte read := by
  classical
  apply List.mem_filter.mpr
  exact ⟨List.mem_range.mpr (matrix_memory_write_id_bound p profile initial a b pre byte write sourcePresent),
    decide_eq_true ⟨sourcePresent,before⟩⟩

/-- Maximal real predecessor choice cannot select a coherence-earlier source
when the actual later write's key still precedes the read. -/
theorem matrix_memory_no_earlier_source
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b) (byte : PhysicalByte) (write read : Nat) (source : WriteSource)
    (before : (matrixMemoryKey p profile initial a b pre write).Before (matrixMemoryKey p profile initial a b pre read))
    (coherence : matrixCO p profile initial a b pre byte source (.event write)) :
    ¬ matrixRF p profile initial a b pre byte source read := by
  intro readsFrom
  have eligible := matrix_memory_writer_eligible p profile initial a b pre byte write read coherence.2.1 before
  cases source with
  | initial =>
    have empty := matrix_memory_initial_no_eligible p profile initial a b pre byte read readsFrom
    rw [empty] at eligible
    cases eligible
  | event previous =>
    have maximal := matrix_memory_selected_maximal p profile initial a b pre byte previous read write readsFrom eligible
    exact clock_key_before_not_reverse coherence.2.2 maximal

theorem matrix_memory_single_copy
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b) :
    ((matrixMemoryWitness p profile initial a b pre).graph (matrixObserved p profile initial a b pre)).toByteGraph.SingleCopyAtomicity
      ((matrixMemoryWitness p profile initial a b pre).graph (matrixObserved p profile initial a b pre)).po := by
  intro read write byte other source strong writesByte writesOther readsFrom earlier oldSource
  change matrixRF p profile initial a b pre byte (.event write) read at readsFrom
  change matrixCO p profile initial a b pre other source (.event write) at earlier
  change matrixRF p profile initial a b pre other source read at oldSource
  exact matrix_memory_no_earlier_source p profile initial a b pre other write read source
    (matrix_memory_rf_key_before p profile initial a b pre byte write read readsFrom) earlier oldSource

#print axioms matrix_memory_single_copy

theorem matrix_memory_write_operation_weak
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b) (id : Nat) (operation : MemoryOperation SymbolicByte) (access : MemoryAccess SymbolicByte)
    (found : ((matrixMemoryWitness p profile initial a b pre).graph
      (matrixObserved p profile initial a b pre)).memory? id = some operation)
    (written : operation.write = some access) : operation.attributes.semantics = .weak := by
  let e := matrixObserved p profile initial a b pre
  let w := matrixMemoryWitness p profile initial a b pre
  rcases graph_memory_cases p profile initial e w id operation found with
    ⟨thread,event,member,here,memoryHere⟩ | ⟨site,member,equal,here⟩
  · exact graph_source_write_is_weak p profile initial a b pre e
      (matrix_observed_complete p profile initial a b pre) w id event operation access here memoryHere written
  · rw [equal] at written
    cases written

theorem matrix_memory_strong_with_written_po
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b) (first last : Nat) (byte : PhysicalByte) (value : SymbolicByte)
    (written : ((matrixMemoryWitness p profile initial a b pre).graph
      (matrixObserved p profile initial a b pre)).toByteGraph.writes last byte value)
    (strong : ((matrixMemoryWitness p profile initial a b pre).graph
      (matrixObserved p profile initial a b pre)).toByteGraph.strong
        ((matrixMemoryWitness p profile initial a b pre).graph (matrixObserved p profile initial a b pre)).po first last) :
    ((matrixMemoryWitness p profile initial a b pre).graph (matrixObserved p profile initial a b pre)).po first last ∨
      ((matrixMemoryWitness p profile initial a b pre).graph (matrixObserved p profile initial a b pre)).po last first := by
  obtain ⟨actual,actualHere,access,selected,physical⟩ := written
  obtain ⟨firstOperation,lastOperation,firstHere,lastHere,relation⟩ := strong
  have same := Option.some.inj (actualHere.symm.trans lastHere)
  rw [same] at selected
  have weak := matrix_memory_write_operation_weak p profile initial a b pre last lastOperation access lastHere selected
  rcases relation.1 with before | after | ⟨firstScope,lastScope,scopeFirst,scopeLast,rest⟩
  · exact Or.inl before
  · exact Or.inr after
  · simp [MemoryAttributes.effectiveScope,weak] at scopeLast

theorem matrix_memory_coherence_comparable
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b) :
    ((matrixMemoryWitness p profile initial a b pre).graph (matrixObserved p profile initial a b pre)).toByteGraph.CoherenceComparability
      ((matrixMemoryWitness p profile initial a b pre).graph (matrixObserved p profile initial a b pre)).po := by
  intro byte first last firstValue lastValue different firstWrite lastWrite strong
  have order := matrix_memory_strong_with_written_po p profile initial a b pre first last byte lastValue lastWrite strong
  rcases order with before | after
  · exact Or.inl ⟨⟨firstValue,firstWrite⟩,⟨lastValue,lastWrite⟩,
      matrix_memory_po_key_before p profile initial a b pre first last before⟩
  · exact Or.inr ⟨⟨lastValue,lastWrite⟩,⟨firstValue,firstWrite⟩,
      matrix_memory_po_key_before p profile initial a b pre last first after⟩

#print axioms matrix_memory_coherence_comparable

theorem matrix_memory_no_rmw
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b) (id : Nat) :
    ¬ ((matrixMemoryWitness p profile initial a b pre).graph (matrixObserved p profile initial a b pre)).toByteGraph.rmw id := by
  rintro ⟨operation,found,kind,readAccess,writeAccess,readSelected,writeSelected,overlap⟩
  have weak := matrix_memory_write_operation_weak p profile initial a b pre id operation writeAccess found writeSelected
  have formed : operation.wellFormed := by
    rcases graph_operation_regime p profile initial a b pre (matrixObserved p profile initial a b pre)
      (matrix_observed_complete p profile initial a b pre)
      (matrixMemoryWitness p profile initial a b pre) id operation found with regular | observed
    · exact regular.1
    · obtain ⟨site,member,rfl,here⟩ := observed
      simp [MemoryOperation.wellFormed,MemoryAttributes.wellFormed]
  rcases kind with atomic | reduction
  · simp [MemoryOperation.wellFormed,atomic,weak] at formed
  · simp [MemoryOperation.wellFormed,reduction,weak] at formed

theorem matrix_memory_rmw_atomicity
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b) :
    ((matrixMemoryWitness p profile initial a b pre).graph (matrixObserved p profile initial a b pre)).toByteGraph.RMWAtomicity
      ((matrixMemoryWitness p profile initial a b pre).graph (matrixObserved p profile initial a b pre)).po := by
  intro atom write byte other source rmw
  exact False.elim (matrix_memory_no_rmw p profile initial a b pre atom rmw)

#print axioms matrix_memory_rmw_atomicity
end HopperMatmulParam.Witness
