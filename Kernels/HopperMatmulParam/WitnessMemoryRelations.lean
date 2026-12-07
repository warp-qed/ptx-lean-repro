import Kernels.HopperMatmulParam.WitnessCopyInventoryProof
import Mathlib.Order.Prod.Lex.Basic
import Mathlib.Data.List.MinMax
namespace HopperMatmulParam.Witness
open PTX.Model
set_option maxHeartbeats 8000000
set_option maxRecDepth 32768

abbrev MatrixOrderedKey := Lex (Nat × Lex (Int × Lex (Nat × Nat)))

def matrixOrderedKey (key : MatrixClockKey) : MatrixOrderedKey :=
  toLex (key.1,toLex (key.2.1,toLex (key.2.2.1,key.2.2.2)))

theorem matrix_ordered_key_lt (first last : MatrixClockKey) :
    matrixOrderedKey first < matrixOrderedKey last ↔ first.Before last := by
  classical
  simp only [matrixOrderedKey,Prod.Lex.toLex_lt_toLex,MatrixClockKey.Before]

theorem clock_key_not_after_iff_not_before (first last : MatrixClockKey) :
    first.NotAfter last ↔ ¬ last.Before first := by
  classical
  simp only [MatrixClockKey.NotAfter,MatrixClockKey.Before]
  omega

def matrixMemorySeed : ConsistencyWitness :=
  matrixRelationSeed (fun _ _ _ => False) (fun _ _ _ => False)

noncomputable def matrixMemoryGraph
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b) : ExecutionGraph SymbolicByte :=
  matrixMemorySeed.graph (matrixObserved p profile initial a b pre)

noncomputable def matrixMemoryKey
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b) (id : Nat) : MatrixClockKey :=
  matrixGraphClockKey p profile initial a b pre matrixMemorySeed id

/-- Actual byte writers whose proved source key precedes the actual read.
Enumeration is used only to make a finite choice, never to define PO/BC. -/
noncomputable def matrixEligibleWriters
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b) (byte : PhysicalByte) (read : Nat) : List Nat := by
  classical
  exact (List.range (matrixObserved p profile initial a b pre).events.length).filter (fun write =>
    decide ((matrixMemoryGraph p profile initial a b pre).toByteGraph.sourceExists byte (.event write) ∧
      (matrixMemoryKey p profile initial a b pre write).Before (matrixMemoryKey p profile initial a b pre read)))

noncomputable def matrixSelectedSource
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b) (byte : PhysicalByte) (read : Nat) : WriteSource :=
  match (matrixEligibleWriters p profile initial a b pre byte read).argmax
      (fun write => matrixOrderedKey (matrixMemoryKey p profile initial a b pre write)) with
  | none => .initial
  | some write => .event write

/-- A concrete RF relation, not an assumed correct Oracle or Post callback.
Value agreement with the selected source remains a separate obligation. -/
noncomputable def matrixRF
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b) (byte : PhysicalByte) (source : WriteSource) (read : Nat) : Prop :=
  source = matrixSelectedSource p profile initial a b pre byte read ∧
    (matrixMemoryGraph p profile initial a b pre).toByteGraph.readsByte read byte

/-- Partial byte coherence from actual sources and their proof keys.
Equal-key events are NOT ordered by their list position. -/
noncomputable def matrixCO
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b) (byte : PhysicalByte) (source target : WriteSource) : Prop :=
  (matrixMemoryGraph p profile initial a b pre).toByteGraph.sourceExists byte source ∧
  (matrixMemoryGraph p profile initial a b pre).toByteGraph.sourceExists byte target ∧
  match source,target with
  | .initial,.event _ => True
  | .event first,.event last =>
      (matrixMemoryKey p profile initial a b pre first).Before (matrixMemoryKey p profile initial a b pre last)
  | _,_ => False

noncomputable def matrixMemoryWitness
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b) : ConsistencyWitness :=
  matrixJointWitness p profile initial a b pre (matrixRF p profile initial a b pre) (matrixCO p profile initial a b pre)

theorem matrix_eligible_writer_facts
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b) (byte : PhysicalByte) (read write : Nat)
    (member : write ∈ matrixEligibleWriters p profile initial a b pre byte read) :
    (matrixMemoryGraph p profile initial a b pre).toByteGraph.sourceExists byte (.event write) ∧
      (matrixMemoryKey p profile initial a b pre write).Before (matrixMemoryKey p profile initial a b pre read) := by
  classical
  exact of_decide_eq_true (List.mem_filter.mp member).2

theorem matrix_selected_source_exists
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b) (byte : PhysicalByte) (read : Nat) :
    (matrixMemoryGraph p profile initial a b pre).toByteGraph.sourceExists byte
      (matrixSelectedSource p profile initial a b pre byte read) := by
  classical
  unfold matrixSelectedSource
  cases selected : (matrixEligibleWriters p profile initial a b pre byte read).argmax
      (fun write => matrixOrderedKey (matrixMemoryKey p profile initial a b pre write)) with
  | none => exact ⟨_,rfl⟩
  | some write =>
    exact (matrix_eligible_writer_facts p profile initial a b pre byte read write
      (List.argmax_mem (f := fun id => matrixOrderedKey (matrixMemoryKey p profile initial a b pre id))
        (l := matrixEligibleWriters p profile initial a b pre byte read) (m := write)
        (by rw [selected]; rfl))).1

theorem matrix_memory_rf_key_before
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b) (byte : PhysicalByte) (write read : Nat)
    (edge : matrixRF p profile initial a b pre byte (.event write) read) :
    (matrixMemoryKey p profile initial a b pre write).Before (matrixMemoryKey p profile initial a b pre read) := by
  classical
  obtain ⟨sourceEq,reads⟩ := edge
  unfold matrixSelectedSource at sourceEq
  cases selected : (matrixEligibleWriters p profile initial a b pre byte read).argmax
      (fun write => matrixOrderedKey (matrixMemoryKey p profile initial a b pre write)) with
  | none => simp [selected] at sourceEq
  | some actual =>
    have writers : write = actual := WriteSource.event.inj (by simpa only [selected] using sourceEq)
    subst actual
    exact (matrix_eligible_writer_facts p profile initial a b pre byte read write
      (List.argmax_mem (f := fun id => matrixOrderedKey (matrixMemoryKey p profile initial a b pre id))
        (l := matrixEligibleWriters p profile initial a b pre byte read) (m := write)
        (by rw [selected]; rfl))).2

#print axioms matrix_ordered_key_lt
#print axioms matrix_selected_source_exists
#print axioms matrix_memory_rf_key_before
end HopperMatmulParam.Witness
