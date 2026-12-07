import Kernels.HopperMatmulParam.WitnessCtaClockInventoryProof
import Kernels.HopperMatmulParam.WitnessCtaProof
import Mathlib.Data.List.Sort
namespace HopperMatmulParam.Witness
open PTX.Model
set_option maxHeartbeats 8000000
set_option maxRecDepth 32768

/-- All existing CTA source inventories enumerate exactly the newly aligned
actual clock stream. Existing CTA matching is retained unchanged. -/
theorem matrix_cta_inventory_clock_list
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (w : ConsistencyWitness) (thread : ThreadCoord (geometry p)) :
    List.ofFn (fun i => ((matrixCtaInventory p profile initial a b pre w).point thread i).instruction) =
      matrixCtaClocks p profile initial a b pre thread := by
  let e := matrixObserved p profile initial a b pre
  let source := matrixCtaInventory p profile initial a b pre w
  have sourceOrdered : (List.ofFn (fun i => (source.point thread i).instruction)).Pairwise (· < ·) := by
    apply List.pairwise_iff_getElem.mpr
    intro first last firstBound lastBound before
    have firstIndex : first < 1+p.slices.toNat := by simpa only [List.length_ofFn] using firstBound
    have lastIndex : last < 1+p.slices.toNat := by simpa only [List.length_ofFn] using lastBound
    simpa only [List.getElem_ofFn] using
      source.ordered thread (show (⟨first,firstIndex⟩ : Fin (1+p.slices.toNat)) < ⟨last,lastIndex⟩ from before)
  apply sourceOrdered.eq_of_mem_iff (matrix_cta_clocks_ordered p profile initial a b pre thread)
  intro clock
  constructor
  · intro member
    obtain ⟨i,equal⟩ := List.mem_ofFn.mp member
    subst clock
    obtain ⟨id,found⟩ := source.arrival thread i
    obtain ⟨actual,owner,here⟩ := graph_cta_arrival_in_source_thread p profile initial a b pre e w
      (matrix_observed_complete p profile initial a b pre) id (source.point thread i) _ found
    have actualEq : actual = thread := (geometry p).threadId_injective (owner.symm.trans (source.owner thread i))
    subst actual
    rw [matrix_cta_points_projection p profile initial a b pre thread false] at here
    obtain ⟨actualClock,inClocks,pointEq⟩ := List.mem_map.mp here
    have clocks : actualClock = (source.point thread i).instruction := by
      simpa only [sourceCtaPoint] using congrArg (fun item => item.1.instruction) pointEq
    simpa only [clocks] using inClocks
  · intro member
    have pointHere : sourceCtaPoint p thread clock ∈ sourceCtaPoints false (e.execution.finalState thread).events := by
      rw [matrix_cta_points_projection p profile initial a b pre thread false]
      exact List.mem_map.mpr ⟨clock,member,rfl⟩
    obtain ⟨id,found⟩ := source_cta_point_has_graph_arrival p profile initial e w thread
      (sourceCtaPoint p thread clock).1 (sourceCtaPoint p thread clock).2 pointHere
    obtain ⟨actual,i,pointEq,useEq⟩ := source.arrivals id _ _ found
    have ownerEq := congrArg ProgramPoint.thread pointEq
    rw [source.owner] at ownerEq
    have actualEq : actual = thread := (geometry p).threadId_injective ownerEq.symm
    subst actual
    apply List.mem_ofFn.mpr
    refine ⟨i,?_⟩
    exact (congrArg ProgramPoint.instruction pointEq).symm

theorem matrix_cta_inventory_clock_at
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (w : ConsistencyWitness) (thread : ThreadCoord (geometry p)) (i : Fin (1+p.slices.toNat)) :
    ((matrixCtaInventory p profile initial a b pre w).point thread i).instruction =
      (matrixCtaClocks p profile initial a b pre thread)[i.val]'(by
        rw [matrix_cta_clocks_length]; exact i.isLt) := by
  have actual : (List.ofFn (fun j =>
      ((matrixCtaInventory p profile initial a b pre w).point thread j).instruction))[i.val]? =
      some (((matrixCtaInventory p profile initial a b pre w).point thread i).instruction) := by
    simp only [List.getElem?_ofFn,dif_pos i.isLt]
  rw [matrix_cta_inventory_clock_list] at actual
  have bound : i.val < (matrixCtaClocks p profile initial a b pre thread).length := by
    rw [matrix_cta_clocks_length]; exact i.isLt
  exact Option.some.inj (actual.symm.trans (List.getElem?_eq_getElem bound))

#print axioms matrix_cta_inventory_clock_list
#print axioms matrix_cta_inventory_clock_at
end HopperMatmulParam.Witness
