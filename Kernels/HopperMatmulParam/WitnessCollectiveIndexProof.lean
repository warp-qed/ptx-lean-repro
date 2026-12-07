import Kernels.HopperMatmulParam.WitnessCollectiveInventoryProof
import Kernels.HopperMatmulParam.WitnessObjectGraphFamilyProof
namespace HopperMatmulParam.Witness
open PTX.Model
set_option maxHeartbeats 6000000
set_option maxRecDepth 32768

noncomputable def matrixCollectiveLog
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (thread : ThreadCoord (geometry p)) : List SourceIteration :=
  Classical.choose (matrix_collective_inventory p profile initial a b pre thread)

theorem matrix_collective_log_spec
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (thread : ThreadCoord (geometry p)) :
    let log := matrixCollectiveLog p profile initial a b pre thread
    SourceIterationTrace p.slices 0 log ∧ log.length = p.slices.toNat ∧
      wgmmaControlEvents ((matrixObserved p profile initial a b pre).execution.finalState thread).events =
        [matrixEntryCollectiveEvent p thread] ++
          log.flatMap (fun iteration => [matrixCollectiveEvent p thread iteration.2 0,
            matrixCollectiveEvent p thread iteration.2 1]) ∧
      log.Pairwise (fun first last => first.2+1 < last.2) ∧
      (∀ iteration ∈ log, prefillSteps p thread+23 ≤ iteration.2) :=
  Classical.choose_spec (matrix_collective_inventory p profile initial a b pre thread)

noncomputable def matrixCollectiveClock
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (thread : ThreadCoord (geometry p)) (tile : Fin p.slices.toNat) : Nat :=
  ((matrixCollectiveLog p profile initial a b pre thread)[tile.val]'(by
    rw [(matrix_collective_log_spec p profile initial a b pre thread).2.1]
    exact tile.isLt)).2

theorem collective_event_mem_observed
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (e : ObservedExecution (kernel p profile initial)) (thread : ThreadCoord (geometry p))
    (event : Event SymbolicByte)
    (member : event ∈ wgmmaControlEvents (e.execution.finalState thread).events) :
    event ∈ e.events := by
  obtain ⟨actual,inThread,projection⟩ := List.mem_filterMap.mp member
  have equal : actual = event := by
    cases actual with
    | mk origin kind => cases kind <;> simp_all [Event.wgmmaControlOnly?]
  have actualMember : event ∈ (e.execution.finalState thread).events := by simpa only [equal] using inThread
  have raw := (e.execution.event_mem event).mpr ⟨thread,actualMember⟩
  simp only [ObservedExecution.events,List.mem_append,List.mem_singleton]
  exact Or.inl (Or.inl (Or.inr raw))

theorem matrix_entry_collective_event_mem
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (thread : ThreadCoord (geometry p)) :
    matrixEntryCollectiveEvent p thread ∈ (matrixObserved p profile initial a b pre).events := by
  apply collective_event_mem_observed p profile initial (matrixObserved p profile initial a b pre) thread
  rw [(matrix_collective_log_spec p profile initial a b pre thread).2.2.1]
  exact List.mem_cons_self

theorem matrix_loop_collective_event_mem
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (thread : ThreadCoord (geometry p)) (tile : Fin p.slices.toNat) (slot : Fin 2) :
    matrixCollectiveEvent p thread (matrixCollectiveClock p profile initial a b pre thread tile) slot ∈
      (matrixObserved p profile initial a b pre).events := by
  apply collective_event_mem_observed p profile initial (matrixObserved p profile initial a b pre) thread
  rw [(matrix_collective_log_spec p profile initial a b pre thread).2.2.1]
  apply List.mem_append_right
  apply List.mem_flatMap.mpr
  let iteration := (matrixCollectiveLog p profile initial a b pre thread)[tile.val]'(by
    rw [(matrix_collective_log_spec p profile initial a b pre thread).2.1]
    exact tile.isLt)
  refine ⟨iteration,List.getElem_mem _,?_⟩
  change matrixCollectiveEvent p thread iteration.2 slot ∈
    [matrixCollectiveEvent p thread iteration.2 0,matrixCollectiveEvent p thread iteration.2 1]
  fin_cases slot <;> simp

noncomputable def matrixEntryCollectiveId
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (thread : ThreadCoord (geometry p)) : Nat :=
  matrixEventId p profile initial a b pre (matrixEntryCollectiveEvent p thread)

noncomputable def matrixLoopCollectiveId
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (thread : ThreadCoord (geometry p)) (tile : Fin p.slices.toNat) (slot : Fin 2) : Nat :=
  matrixEventId p profile initial a b pre
    (matrixCollectiveEvent p thread (matrixCollectiveClock p profile initial a b pre thread tile) slot)

theorem matrix_loop_collective_record
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (w : ConsistencyWitness) (thread : ThreadCoord (geometry p)) (tile : Fin p.slices.toNat) (slot : Fin 2) :
    (w.graph (matrixObserved p profile initial a b pre)).wgmmaControl?
      (matrixLoopCollectiveId p profile initial a b pre thread tile slot) =
      some (⟨(geometry p).threadId thread,matrixCollectiveClock p profile initial a b pre thread tile+slot.val,0,0⟩,
        ⟨40+slot.val,if slot.val = 0 then .commit else .wait 0⟩) := by
  have here := matrix_event_id_here p profile initial a b pre _
    (matrix_loop_collective_event_mem p profile initial a b pre thread tile slot) w
  simp only [ExecutionGraph.wgmmaControl?,matrixLoopCollectiveId,here]
  rfl

theorem matrix_entry_collective_record
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (w : ConsistencyWitness) (thread : ThreadCoord (geometry p)) :
    (w.graph (matrixObserved p profile initial a b pre)).wgmmaControl?
      (matrixEntryCollectiveId p profile initial a b pre thread) =
      some (⟨(geometry p).threadId thread,prefillSteps p thread+6,0,0⟩,⟨23,.fence⟩) := by
  have here := matrix_event_id_here p profile initial a b pre _
    (matrix_entry_collective_event_mem p profile initial a b pre thread) w
  simp only [ExecutionGraph.wgmmaControl?,matrixEntryCollectiveId,here]
  rfl

#print axioms matrix_loop_collective_record
#print axioms matrix_entry_collective_record
end HopperMatmulParam.Witness
