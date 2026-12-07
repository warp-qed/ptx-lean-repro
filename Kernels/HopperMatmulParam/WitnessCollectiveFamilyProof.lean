import Kernels.HopperMatmulParam.WitnessCollectiveIndexProof
namespace HopperMatmulParam.Witness
open PTX.Model
set_option maxHeartbeats 6000000
set_option maxRecDepth 32768

theorem matrix_collective_clock_spaced
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (thread : ThreadCoord (geometry p)) (first last : Fin p.slices.toNat) (before : first < last) :
    matrixCollectiveClock p profile initial a b pre thread first+1 <
      matrixCollectiveClock p profile initial a b pre thread last := by
  have size := (matrix_collective_log_spec p profile initial a b pre thread).2.1
  have firstBound : first.val < (matrixCollectiveLog p profile initial a b pre thread).length := by rw [size]; exact first.isLt
  have lastBound : last.val < (matrixCollectiveLog p profile initial a b pre thread).length := by rw [size]; exact last.isLt
  exact (matrix_collective_log_spec p profile initial a b pre thread).2.2.2.1.rel_getElem_of_lt firstBound lastBound before

theorem matrix_collective_clock_strictMono
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (thread : ThreadCoord (geometry p)) :
    StrictMono (matrixCollectiveClock p profile initial a b pre thread) := by
  intro first last before
  have spaced := matrix_collective_clock_spaced p profile initial a b pre thread first last before
  omega

theorem matrix_collective_clock_lower
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (thread : ThreadCoord (geometry p)) (tile : Fin p.slices.toNat) :
    prefillSteps p thread+23 ≤ matrixCollectiveClock p profile initial a b pre thread tile := by
  exact (matrix_collective_log_spec p profile initial a b pre thread).2.2.2.2 _
    (List.getElem_mem _)

inductive MatrixCollectiveEvent
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b) : Event SymbolicByte → Prop where
  | entry (thread : ThreadCoord (geometry p)) :
      MatrixCollectiveEvent p profile initial a b pre (matrixEntryCollectiveEvent p thread)
  | loop (thread : ThreadCoord (geometry p)) (tile : Fin p.slices.toNat) (slot : Fin 2) :
      MatrixCollectiveEvent p profile initial a b pre
        (matrixCollectiveEvent p thread (matrixCollectiveClock p profile initial a b pre thread tile) slot)

theorem matrix_collective_event_family
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (thread : ThreadCoord (geometry p)) (event : Event SymbolicByte)
    (member : event ∈ wgmmaControlEvents
      ((matrixObserved p profile initial a b pre).execution.finalState thread).events) :
    MatrixCollectiveEvent p profile initial a b pre event := by
  rw [(matrix_collective_log_spec p profile initial a b pre thread).2.2.1] at member
  rcases List.mem_append.mp member with head | tail
  · have equal := List.mem_singleton.mp head
    subst event
    exact .entry thread
  · obtain ⟨iteration,iterationHere,eventHere⟩ := List.mem_flatMap.mp tail
    obtain ⟨index,here⟩ := List.mem_iff_getElem?.mp iterationHere
    obtain ⟨bound,value⟩ := List.getElem?_eq_some_iff.mp here
    have size := (matrix_collective_log_spec p profile initial a b pre thread).2.1
    let tile : Fin p.slices.toNat := ⟨index,by rw [←size]; exact bound⟩
    have clock : iteration.2 = matrixCollectiveClock p profile initial a b pre thread tile :=
      congrArg Prod.snd value.symm
    rw [clock] at eventHere
    simp only [List.mem_cons,List.not_mem_nil,or_false] at eventHere
    rcases eventHere with rfl | rfl
    · exact .loop thread tile 0
    · exact .loop thread tile 1

theorem matrix_graph_collective_family
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (w : ConsistencyWitness) (id : Nat) (point : ProgramPoint) (record : WgmmaControlRecord)
    (found : (w.graph (matrixObserved p profile initial a b pre)).wgmmaControl? id = some (point,record)) :
    MatrixCollectiveEvent p profile initial a b pre ⟨.program point,.wgmmaControl record⟩ := by
  let e := matrixObserved p profile initial a b pre
  have here : (w.graph e).event? id = some ⟨.program point,.wgmmaControl record⟩ := by
    change (w.graph e).wgmmaControl? id = _ at found
    unfold ExecutionGraph.wgmmaControl? at found
    cases eventHere : (w.graph e).event? id with
    | none => simp [eventHere] at found
    | some event =>
      cases event with
      | mk origin kind => cases origin <;> cases kind <;> simp_all
  have observed := List.mem_iff_getElem?.mpr ⟨id,here⟩
  have raw := observed_program_event_in_execution e _ point observed rfl
  obtain ⟨thread,member⟩ := (e.execution.event_mem _).mp raw
  exact matrix_collective_event_family p profile initial a b pre thread _
    (List.mem_filterMap.mpr ⟨_,member,rfl⟩)

#print axioms matrix_collective_clock_strictMono
#print axioms matrix_graph_collective_family
end HopperMatmulParam.Witness
