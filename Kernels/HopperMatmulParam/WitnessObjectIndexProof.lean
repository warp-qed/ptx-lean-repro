import Kernels.HopperMatmulParam.WitnessOrderedMatrixObjectLogProof
namespace HopperMatmulParam.Witness
open PTX.Model
set_option maxHeartbeats 6000000
set_option maxRecDepth 32768

noncomputable def matrixObjectLog
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (thread : ThreadCoord (geometry p)) : List ObjectIteration :=
  Classical.choose (matrix_ordered_full_object_inventory p profile initial a b pre thread)

theorem matrix_object_log_spec
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (thread : ThreadCoord (geometry p)) :
    let log:=matrixObjectLog p profile initial a b pre thread
    SourceIterationTrace p.slices 0 (log.map (fun item=>(item.counter,item.clock))) ∧
      log.length=p.slices.toNat ∧
      (∀ item∈log,ObjectIterationSource p initial profile thread
        (matrixOracle p initial a b thread) p.slices (producerFlag p thread) item) ∧
      objectEvents ((matrixObserved p profile initial a b pre).execution.finalState thread).events=
        matrixEntryObjectEvents p thread++log.flatMap (fun item=>item.events p thread) :=
  by
    have facts := Classical.choose_spec (matrix_ordered_full_object_inventory p profile initial a b pre thread)
    exact ⟨facts.1,facts.2.1,facts.2.2.1,facts.2.2.2.1⟩

theorem matrix_object_log_spaced
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (thread : ThreadCoord (geometry p)) :
    (matrixObjectLog p profile initial a b pre thread).Pairwise
      (fun first last => first.clock + 3 < last.clock) :=
  (Classical.choose_spec (matrix_ordered_full_object_inventory p profile initial a b pre thread)).2.2.2.2.1

theorem matrix_object_log_lower
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (thread : ThreadCoord (geometry p)) :
    ∀ item ∈ matrixObjectLog p profile initial a b pre thread,
      prefillSteps p thread + 7 ≤ item.clock :=
  (Classical.choose_spec (matrix_ordered_full_object_inventory p profile initial a b pre thread)).2.2.2.2.2.1

theorem matrix_object_log_strong_spaced
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (thread : ThreadCoord (geometry p)) :
    (matrixObjectLog p profile initial a b pre thread).Pairwise
      (fun first last => first.clock + 19 < last.clock) :=
  (Classical.choose_spec (matrix_ordered_full_object_inventory p profile initial a b pre thread)).2.2.2.2.2.2

noncomputable def matrixObjectIteration
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (thread : ThreadCoord (geometry p)) (tile : Fin p.slices.toNat) : ObjectIteration :=
  (matrixObjectLog p profile initial a b pre thread)[tile.val]'(by
    rw [(matrix_object_log_spec p profile initial a b pre thread).2.1]
    exact tile.isLt)

theorem matrix_object_iteration_counter
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (thread : ThreadCoord (geometry p)) (tile : Fin p.slices.toNat) :
    (matrixObjectIteration p profile initial a b pre thread tile).counter.toNat=tile.val := by
  have spec:=matrix_object_log_spec p profile initial a b pre thread
  have bound : tile.val<(matrixObjectLog p profile initial a b pre thread).length:=by
    rw [spec.2.1];exact tile.isLt
  have mapped : tile.val<((matrixObjectLog p profile initial a b pre thread).map
      (fun item=>(item.counter,item.clock))).length:=by simpa only [List.length_map] using bound
  have counter:=spec.1.from_zero_counter_at tile.val mapped
  simpa only [List.getElem_map,matrixObjectIteration] using counter

theorem matrix_object_iteration_source
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (thread : ThreadCoord (geometry p)) (tile : Fin p.slices.toNat) :
    ObjectIterationSource p initial profile thread (matrixOracle p initial a b thread)
      p.slices (producerFlag p thread) (matrixObjectIteration p profile initial a b pre thread tile) := by
  apply (matrix_object_log_spec p profile initial a b pre thread).2.2.1
  exact List.getElem_mem _

theorem object_event_subset (events : List (Event SymbolicByte)) :
    objectEvents events⊆events := by
  intro event member
  obtain ⟨actual,here,projected⟩:=List.mem_filterMap.mp member
  have same : actual=event := by
    cases actual with
    | mk origin kind=>cases kind <;> simp_all [objectEvent?]
  simpa only [same] using here

theorem source_object_event_in_graph
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (e : ObservedExecution (kernel p profile initial)) (w : ConsistencyWitness)
    (thread : ThreadCoord (geometry p)) (event : Event SymbolicByte)
    (member : event∈objectEvents (e.execution.finalState thread).events) :
    ∃ id,(w.graph e).event? id=some event := by
  have threadMember:=object_event_subset _ member
  have raw : event∈e.execution.events:=(e.execution.event_mem event).mpr ⟨thread,threadMember⟩
  have observed : event∈e.events := by
    simp only [ObservedExecution.events,List.mem_append,List.mem_singleton]
    exact Or.inl (Or.inl (Or.inr raw))
  exact List.mem_iff_getElem?.mp observed

noncomputable def matrixWaitEvent
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (thread : ThreadCoord (geometry p)) (tile : Fin p.slices.toNat) : Event SymbolicByte :=
  let item:=matrixObjectIteration p profile initial a b pre thread tile
  ⟨.program ⟨(geometry p).threadId thread,item.clock,0,0⟩,
    .mbarrier ⟨objectAddress p thread (stageIndex item.counter),.acquire,.cta,
      .wait ⟨.primary,.parity (phaseWord item.counter),true,none⟩⟩⟩

/-- Every one of the launched threads has a real successful wait for each
actual tile. This is endpoint existence, not an assumed successful protocol. -/
theorem matrix_wait_event_present
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (w : ConsistencyWitness) (thread : ThreadCoord (geometry p)) (tile : Fin p.slices.toNat) :
    ∃ id,(w.graph (matrixObserved p profile initial a b pre)).event? id=
      some (matrixWaitEvent p profile initial a b pre thread tile) := by
  apply source_object_event_in_graph p profile initial (matrixObserved p profile initial a b pre) w thread
  rw [(matrix_object_log_spec p profile initial a b pre thread).2.2.2]
  apply List.mem_append_right
  apply List.mem_flatMap.mpr
  refine ⟨matrixObjectIteration p profile initial a b pre thread tile,List.getElem_mem _,?_⟩
  exact List.mem_cons_self

#print axioms matrix_object_iteration_counter
#print axioms matrix_wait_event_present
end HopperMatmulParam.Witness
