import Kernels.HopperMatmulParam.SourceGenerationStageRankProof
import Kernels.HopperMatmulParam.SourceArrivalHistoryRankProof

namespace HopperMatmulParam
open PTX.Model
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768

def generationStage (tile : Nat) : Fin 2 := ⟨tile%2,Nat.mod_lt _ (by decide)⟩
def stageObject (stage : Fin 2) : PhysicalByte := ⟨6,barrierOffset stage⟩

theorem barrier_object_layout (p : Params) (initial : InitialMemory) (thread : ThreadCoord (geometry p)) (stage : Fin 2) :
    (memory p initial).layout (objectAddress p thread stage)=some (stageObject stage) := by
  have range:=barrier_offset_range stage
  simp [memory,objectAddress,thread_cta,barrier_pointer_nat,stageObject,
    show barrierOffset stage < 4624 by omega]

theorem stage_object_injective : Function.Injective stageObject := by
  intro first second equal
  apply Fin.ext
  have offsets:=congrArg PhysicalByte.offset equal
  change 4608+8*first.val=4608+8*second.val at offsets
  omega

/-- Every annotation retains the actual object's address. Refill t emits
tile t+2 and reuses the stage selected by t; parity preservation is proved. -/
theorem generation_arrival_record_stage (p : Params) (thread : ThreadCoord (geometry p))
    (tripCount : BitVec 32) (log : List SourceIteration) (entry : Nat×(ProgramPoint×MBarrierRecord))
    (member : entry∈generationArrivalLog p thread tripCount log) :
    entry.2.2.address=objectAddress p thread (generationStage entry.1) := by
  simp only [generationArrivalLog,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with (rfl | rfl) | refill
  · rfl
  · rfl
  · obtain ⟨iteration,inside,projected⟩:=List.mem_filterMap.mp refill
    split at projected
    · have equal:=Option.some.inj projected
      rw [←equal]
      change objectAddress p thread (stageIndex iteration.1)=
        objectAddress p thread (generationStage (iteration.1.toNat+2))
      congr 1
      apply Fin.ext
      simp [stageIndex,generationStage,Nat.add_mod]
    · cases projected

theorem generation_arrival_layout_stage (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (e : ObservedExecution (kernel p profile initial)) (w : ConsistencyWitness)
    (thread : ThreadCoord (geometry p)) (tripCount : BitVec 32) (log : List SourceIteration)
    (entry : Nat×(ProgramPoint×MBarrierRecord)) (member : entry∈generationArrivalLog p thread tripCount log)
    (stage : Fin 2) :
    (w.graph e).layout entry.2.2.address=some (stageObject stage) ↔ entry.1%2=stage.val := by
  rw [generation_arrival_record_stage p thread tripCount log entry member]
  change (memory p initial).layout (objectAddress p thread (generationStage entry.1))=some (stageObject stage) ↔ _
  rw [barrier_object_layout,Option.some.injEq]
  constructor
  · intro equal
    exact congrArg Fin.val (stage_object_injective equal)
  · intro equal
    apply congrArg stageObject
    exact Fin.ext equal

theorem generation_stage_filter_erasure
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (e : ObservedExecution (kernel p profile initial)) (w : ConsistencyWitness)
    (thread : ThreadCoord (geometry p)) (tripCount : BitVec 32) (log : List SourceIteration)
    (events : List (Event SymbolicByte))
    (erasure : (generationArrivalLog p thread tripCount log).map Prod.snd=sourceArrivals events)
    (stage : Fin 2) :
    sourceObjectArrivals (w.graph e) (stageObject stage) events=
      ((generationArrivalLog p thread tripCount log).filter
        (fun entry=>decide (entry.1%2=stage.val))).map Prod.snd := by
  unfold sourceObjectArrivals
  rw [←erasure,List.filter_map]
  congr 1
  apply List.filter_congr
  intro entry member
  have agrees:=generation_arrival_layout_stage p profile initial e w thread tripCount log entry member stage
  simp only [Function.comp_apply,agrees]

/-- The actual producer's full arrival sequence, filtered by physical
barrier object, places tile g at source ordinal g/2. The loaded T bounds are
kept explicit; binding T to Pre and proving data visibility remain separate. -/
theorem graph_producer_source_generation_ranks
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (matrixA : Matrix 64 (inner p)) (matrixB : Matrix (inner p) 8) (pre : Pre p initial matrixA matrixB)
    (e : ObservedExecution (kernel p profile initial)) (w : ConsistencyWitness)
    (complete : e.execution.Complete)
    (snapshot : RawExecutionSnapshot p initial profile (coord p 0)
      (e.execution.oracle (coord p 0)) (e.execution.steps (coord p 0)))
    (positive : 2 ≤ snapshot.entry.tripCount.toNat)
    (range : snapshot.entry.tripCount.toNat ≤ 2^27) :
    ∃ log : List SourceIteration,
      SourceIterationTrace snapshot.entry.tripCount 0 log ∧
      (generationArrivalLog p (coord p 0) snapshot.entry.tripCount log).map Prod.fst=
        List.range' 0 snapshot.entry.tripCount.toNat ∧
      ∀ tile arrival,(tile,arrival)∈generationArrivalLog p (coord p 0) snapshot.entry.tripCount log →
        (sourceObjectArrivals (w.graph e) (stageObject (generationStage tile))
          (e.execution.finalState (coord p 0)).events)[tile/2]?=some arrival := by
  have producer : producerFlag p (coord p 0)=true := by
    apply (producer_iff_thread_zero p (coord p 0)).mpr
    rfl
  obtain ⟨log,trace,generations,erasure⟩:=
    snapshot.source_generation_log matrixA matrixB pre (complete (coord p 0)) producer positive range
  refine ⟨log,trace,generations,?_⟩
  intro tile arrival member
  have initialized : tile < snapshot.entry.tripCount.toNat := by
    have inRange : tile∈List.range' 0 snapshot.entry.tripCount.toNat := by
      rw [←generations]
      exact List.mem_map.mpr ⟨(tile,arrival),member,rfl⟩
    simpa using (List.mem_range'_1.mp inRange).2
  have actualEvents : (e.execution.finalState (coord p 0)).events=snapshot.output.final.events :=
    congrArg MachineState.events snapshot.completedRun
  rw [actualEvents,generation_stage_filter_erasure p profile initial e w (coord p 0)
    snapshot.entry.tripCount log _ erasure (generationStage tile)]
  exact annotated_generation_stage_rank _ snapshot.entry.tripCount.toNat tile arrival
    (generationStage tile) generations member initialized rfl

#print axioms barrier_object_layout
#print axioms stage_object_injective
#print axioms generation_arrival_record_stage
#print axioms generation_arrival_layout_stage
#print axioms generation_stage_filter_erasure
#print axioms graph_producer_source_generation_ranks
end HopperMatmulParam
