import Kernels.HopperMatmulParam.SourceGenerationBindingProof
namespace HopperMatmulParam
open PTX.Model
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768

theorem generation_arrival_record_operation (p : Params) (thread : ThreadCoord (geometry p))
    (tripCount : BitVec 32) (log : List SourceIteration) (entry : Nat×(ProgramPoint×MBarrierRecord))
    (member : entry∈generationArrivalLog p thread tripCount log) :
    entry.2.2.operation=.update (.arrive 1 false 2304 false) none := by
  simp only [generationArrivalLog,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with (rfl | rfl) | refill
  · rfl
  · rfl
  · obtain ⟨iteration,inside,projected⟩:=List.mem_filterMap.mp refill
    split at projected
    · rw [←Option.some.inj projected]
      rfl
    · cases projected

/-- For every arrive actually emitted by the bounded loaded-T source trace,
its real primary phase is floor(tile/2). This theorem retains the same actual
graph, opaque-object history and all original consistency constraints.

Loaded T is not assumed equal to the launch parameter. This local bound is
not inserted in Pre or Consistent. Matrix visibility, tensor-map/input values,
consumer wait-to-tile matching and a per-Pre joint witness remain required. -/
theorem graph_producer_arrival_generation_phases
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (matrixA : Matrix 64 (inner p)) (matrixB : Matrix (inner p) 8) (pre : Pre p initial matrixA matrixB)
    (e : ObservedExecution (kernel p profile initial)) (w : ConsistencyWitness)
    (constraints : CandidateConstraints e w) (complete : e.execution.Complete)
    (admission : checkFoundationProgram program=.ok ())
    (snapshot : RawExecutionSnapshot p initial profile (coord p 0)
      (e.execution.oracle (coord p 0)) (e.execution.steps (coord p 0)))
    (positive : 2 ≤ snapshot.entry.tripCount.toNat)
    (range : snapshot.entry.tripCount.toNat ≤ 2^27) :
    ∃ log : List SourceIteration,
      SourceIterationTrace snapshot.entry.tripCount 0 log ∧
      (generationArrivalLog p (coord p 0) snapshot.entry.tripCount log).map Prod.fst=
        List.range' 0 snapshot.entry.tripCount.toNat ∧
      ∀ tile point record,
        (tile,(point,record))∈generationArrivalLog p (coord p 0) snapshot.entry.tripCount log →
        ∀ id object index,
          ExecutionGraph.mbarrierPosition w.mbarriers object index id →
          (w.graph e).event? id=some ⟨.program point,.mbarrier record⟩ →
          object=stageObject (generationStage tile) ∧
          ∃ state : MBarrierCounts,
            (w.mbarriers.state object index).active=some state ∧ state.primary=tile/2 := by
  obtain ⟨log,trace,generations,ranks⟩:=graph_producer_source_generation_ranks
    p profile initial matrixA matrixB pre e w complete snapshot positive range
  refine ⟨log,trace,generations,?_⟩
  intro tile point record member id object index position found
  have expectedLayout : (w.graph e).layout record.address=some (stageObject (generationStage tile)) :=
    (generation_arrival_layout_stage p profile initial e w (coord p 0) snapshot.entry.tripCount log
      (tile,(point,record)) member (generationStage tile)).mpr rfl
  have operation:=generation_arrival_record_operation p (coord p 0) snapshot.entry.tripCount log
    (tile,(point,record)) member
  have barrierHere : (w.graph e).mbarrier? id=some record := by
    simp [ExecutionGraph.mbarrier?,found]
  obtain ⟨actualRecord,recordHere,layout,qualifiers⟩:=constraints.mbarriers.entries object index id position
  have sameRecord:=Option.some.inj (recordHere.symm.trans barrierHere)
  rw [sameRecord] at layout
  have objects:=Option.some.inj (layout.symm.trans expectedLayout)
  refine ⟨objects,?_⟩
  apply graph_source_rank_determines_arrival_phase p profile initial matrixA matrixB pre e w constraints complete admission
    object index id (tile/2) point record position found operation
  rw [objects]
  exact ranks tile (point,record) member

#print axioms generation_arrival_record_operation
#print axioms graph_producer_arrival_generation_phases
end HopperMatmulParam
