import Kernels.HopperMatmulParam.WitnessNumericalInventoryProof
namespace HopperMatmulParam.Witness
open PTX.Model
set_option maxHeartbeats 8000000
set_option maxRecDepth 32768

noncomputable def matrixNumericalLog
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (w : ConsistencyWitness) (thread : ThreadCoord (geometry p)) : List MatrixNumericalIteration :=
  Classical.choose (matrix_numerical_inventory p profile initial a b pre w thread)

theorem matrix_numerical_log_spec
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (w : ConsistencyWitness) (thread : ThreadCoord (geometry p)) :
    let log := matrixNumericalLog p profile initial a b pre w thread
    SourceIterationTrace p.slices 0 (log.map (fun item => (item.counter,item.clock))) ∧
      log.length = p.slices.toNat ∧
      sourceWgmmaPoints ((matrixObserved p profile initial a b pre).execution.finalState thread).events =
        log.map (fun item => sourceComputePoint p thread (item.counter,item.clock)) ∧
      log.Pairwise (fun first last => first.clock < last.clock) ∧
      (∀ item ∈ log,
        (w.graph (matrixObserved p profile initial a b pre)).wgmmaIssue? item.id =
          some (sourceComputePoint p thread (item.counter,item.clock),⟨multiplySpec.n,item.record⟩) ∧
        MatrixNumericalFacts p initial a b thread item) :=
  Classical.choose_spec (matrix_numerical_inventory p profile initial a b pre w thread)

noncomputable def matrixNumericalItem
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (w : ConsistencyWitness) (thread : ThreadCoord (geometry p)) (tile : Fin p.slices.toNat) :
    MatrixNumericalIteration :=
  (matrixNumericalLog p profile initial a b pre w thread)[tile.val]'(by
    rw [(matrix_numerical_log_spec p profile initial a b pre w thread).2.1]
    exact tile.isLt)

theorem matrix_numerical_item_counter
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (w : ConsistencyWitness) (thread : ThreadCoord (geometry p)) (tile : Fin p.slices.toNat) :
    (matrixNumericalItem p profile initial a b pre w thread tile).counter.toNat = tile.val := by
  have spec := matrix_numerical_log_spec p profile initial a b pre w thread
  have bound : tile.val < (matrixNumericalLog p profile initial a b pre w thread).length := by rw [spec.2.1]; exact tile.isLt
  have mapped : tile.val < ((matrixNumericalLog p profile initial a b pre w thread).map
      (fun item => (item.counter,item.clock))).length := by simpa only [List.length_map] using bound
  have counter := spec.1.from_zero_counter_at tile.val mapped
  simpa only [List.getElem_map,matrixNumericalItem] using counter

theorem matrix_numerical_item_actual
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (w : ConsistencyWitness) (thread : ThreadCoord (geometry p)) (tile : Fin p.slices.toNat) :
    let item := matrixNumericalItem p profile initial a b pre w thread tile
    (w.graph (matrixObserved p profile initial a b pre)).wgmmaIssue? item.id =
      some (sourceComputePoint p thread (item.counter,item.clock),⟨multiplySpec.n,item.record⟩) ∧
      MatrixNumericalFacts p initial a b thread item :=
  (matrix_numerical_log_spec p profile initial a b pre w thread).2.2.2.2 _ (List.getElem_mem _)

noncomputable def matrixNumericalSequence
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (w : ConsistencyWitness) (thread : ThreadCoord (geometry p)) :
    ExecutionGraph.WgmmaSourceSequence (w.graph (matrixObserved p profile initial a b pre))
      ((geometry p).threadId thread) p.slices.toNat where
  id tile := (matrixNumericalItem p profile initial a b pre w thread tile).id
  point tile := let item := matrixNumericalItem p profile initial a b pre w thread tile
    sourceComputePoint p thread (item.counter,item.clock)
  record tile := ⟨multiplySpec.n,(matrixNumericalItem p profile initial a b pre w thread tile).record⟩
  found tile := (matrix_numerical_item_actual p profile initial a b pre w thread tile).1
  owner _ := rfl
  ordered := by
    intro first last before
    have spec := matrix_numerical_log_spec p profile initial a b pre w thread
    have fb : first.val < (matrixNumericalLog p profile initial a b pre w thread).length := by rw [spec.2.1]; exact first.isLt
    have lb : last.val < (matrixNumericalLog p profile initial a b pre w thread).length := by rw [spec.2.1]; exact last.isLt
    exact spec.2.2.2.1.rel_getElem_of_lt fb lb before
  covers := by
    intro id point n record found owner
    have member := graph_wgmma_point_in_given_source_thread p profile initial a b pre
      (matrixObserved p profile initial a b pre) w (matrix_observed_complete p profile initial a b pre)
      thread id point n record found owner
    rw [(matrix_numerical_log_spec p profile initial a b pre w thread).2.2.1] at member
    obtain ⟨item,itemHere,pointEq⟩ := List.mem_map.mp member
    obtain ⟨index,atIndex⟩ := List.mem_iff_getElem?.mp itemHere
    obtain ⟨bound,value⟩ := List.getElem?_eq_some_iff.mp atIndex
    have size := (matrix_numerical_log_spec p profile initial a b pre w thread).2.1
    let tile : Fin p.slices.toNat := ⟨index,by rw [←size]; exact bound⟩
    have itemEq : matrixNumericalItem p profile initial a b pre w thread tile = item := value
    have actual := (matrix_numerical_item_actual p profile initial a b pre w thread tile).1
    rw [itemEq,pointEq] at actual
    have lp := (w.graph (matrixObserved p profile initial a b pre)).program_point_of_event _ _ point
      ((w.graph (matrixObserved p profile initial a b pre)).event_of_wgmma_issue _ point multiplySpec.n item.record actual) rfl
    have rp := (w.graph (matrixObserved p profile initial a b pre)).program_point_of_event id _ point
      ((w.graph (matrixObserved p profile initial a b pre)).event_of_wgmma_issue id point n record found) rfl
    refine ⟨tile,?_⟩
    change (matrixNumericalItem p profile initial a b pre w thread tile).id = id
    rw [itemEq]
    exact graph_source_unique_program_points p profile initial a b pre
      (matrixObserved p profile initial a b pre) (matrix_observed_complete p profile initial a b pre) w
      item.id id point lp rp

#print axioms matrixNumericalSequence
end HopperMatmulParam.Witness
