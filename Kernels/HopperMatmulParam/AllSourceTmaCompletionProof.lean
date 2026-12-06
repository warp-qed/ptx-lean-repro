import Kernels.HopperMatmulParam.SourceTmaCompletionProof
import Kernels.HopperMatmulParam.AllSourceMatrixDataProof
namespace HopperMatmulParam
open PTX.Model
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768

/-- The actual matrix writes and their own implicit complete-tx endpoints
belong to the SAME two transfer calls, not separately selected snapshots.
Phase observation and consumer read freshness are still separate obligations. -/
def SourceRefillMatrixCompletion
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8)
    (e : ObservedExecution (kernel p profile initial)) (w : ConsistencyWitness)
    (thread : ThreadCoord (geometry p)) (tripCount : BitVec 32) (producer : Bool)
    (iteration : SourceIteration) : Prop :=
  ∃ (index : Nat) (entry : MachineState)
    (snapshot : IterationSnapshot p initial profile thread (e.execution.oracle thread) index iteration.1 tripCount producer entry),
    snapshot.ctaClock=iteration.2 ∧
    ∀ active : (refillFlag iteration.1 tripCount && producer)=true,
      ∃ (bound : iteration.1.toNat+2<p.slices.toNat) (first second : MachineState),
        first=expectResult p thread (stageIndex iteration.1)
          (refillDispatch iteration.1 tripCount producer snapshot.computed.final) ∧
        TmaTransfer p initial thread (e.execution.oracle thread) (refillTmaSpec 0) first second ∧
        TmaTransfer p initial thread (e.execution.oracle thread) (refillTmaSpec 1) second snapshot.refilled ∧
        ATileWrites p initial thread first.instruction (BitVec.ofNat 64 (tileOffset (stageIndex iteration.1) 0))
          (iteration.1.toNat+2) bound a second.events ∧
        BTileWrites p initial thread second.instruction (BitVec.ofNat 64 (tileOffset (stageIndex iteration.1) 1))
          (iteration.1.toNat+2) bound b snapshot.refilled.events ∧
        SourceCopyCompletion e w thread first.instruction (stageIndex iteration.1) 0 ∧
        SourceCopyCompletion e w thread second.instruction (stageIndex iteration.1) 1

theorem SourceRefillMatrixCompletion.matrix_data
    {p : Params} {profile : MachineProfile} {initial : InitialMemory}
    {a : Matrix 64 (inner p)} {b : Matrix (inner p) 8}
    {e : ObservedExecution (kernel p profile initial)} {w : ConsistencyWitness}
    {thread : ThreadCoord (geometry p)} {tripCount : BitVec 32} {producer : Bool}
    {iteration : SourceIteration}
    (h : SourceRefillMatrixCompletion p profile initial a b e w thread tripCount producer iteration) :
    SourceRefillMatrixData p profile initial a b e thread tripCount producer iteration := by
  obtain ⟨index,entry,snapshot,clock,each⟩:=h
  refine ⟨index,entry,snapshot,clock,?_⟩
  intro active
  obtain ⟨bound,first,second,firstEq,da,db,aValues,bValues,ca,cb⟩:=each active
  exact ⟨bound,first,second,firstEq,da,db,aValues,bValues⟩

theorem SourceMapControlIteration.refill_matrix_completion_of_candidate
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (e : ObservedExecution (kernel p profile initial))
    (admission : KernelAdmitted (kernel p profile initial)) (complete : e.execution.Complete)
    (w : ConsistencyWitness)
    (constraints : CandidateConstraints e w)
    (thread : ThreadCoord (geometry p)) (tripCount : BitVec 32) (producer : Bool)
    (iteration : SourceIteration)
    (actual : SourceMapControlIteration p initial profile thread (e.execution.oracle thread) tripCount producer iteration)
    (tripOriginal : tripCount=p.slices) (before : iteration.1.toNat<tripCount.toNat) :
    SourceRefillMatrixCompletion p profile initial a b e w thread tripCount producer iteration := by
  obtain ⟨index,entry,snapshot,pc,running,clock,maps⟩:=actual
  refine ⟨index,entry,snapshot,clock,?_⟩
  intro active
  have bound:=original_refill_slice_bound p initial a b pre iteration.1 tripCount producer tripOriginal before active
  obtain ⟨first,second,firstEq,da,db,aValues,bValues⟩:=
    snapshot.refill_matrix_writes_of_candidate p profile initial a b pre e admission complete w constraints thread
      index iteration.1 tripCount producer entry maps tripOriginal before active
  obtain ⟨sameFirst,sameSecond,sameFirstEq,sameA,sameB,ca,cb⟩:=
    snapshot.refill_source_completions_of_candidate p profile initial a b pre e admission complete w constraints thread
      index iteration.1 tripCount producer entry maps active
  have firstSame : sameFirst=first:=sameFirstEq.trans firstEq.symm
  rw [firstSame] at sameA ca
  have secondSame : sameSecond=second:=
    Except.ok.inj (sameA.evaluation.symm.trans da.evaluation)
  rw [secondSame] at cb
  exact ⟨bound,first,second,firstEq,da,db,aValues,bValues,ca,cb⟩

/-- Preserve all three original source projections and the SAME joint log.
All enabled refills carry original-matrix write payloads and their own actual
completion endpoints. The global noMixed guard is derived separately; identifying the completion
phase with the consumer's selected phase is the remaining protocol dependency. -/
theorem graph_all_source_refill_matrix_completion_of_candidate
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (e : ObservedExecution (kernel p profile initial))
    (admission : KernelAdmitted (kernel p profile initial)) (complete : e.execution.Complete)
    (w : ConsistencyWitness)
    (constraints : CandidateConstraints e w)
    (thread : ThreadCoord (geometry p))
    (snapshot : RawExecutionSnapshot p initial profile thread (e.execution.oracle thread) (e.execution.steps thread)) :
    ∃ log : List SourceIteration,
      SourceIterationTrace snapshot.entry.tripCount 0 log ∧
      (∀ iteration∈log,SourceMapControlIteration p initial profile thread (e.execution.oracle thread)
        snapshot.entry.tripCount (producerFlag p thread) iteration) ∧
      (∀ iteration∈log,SourceRefillMatrixCompletion p profile initial a b e w thread
        snapshot.entry.tripCount (producerFlag p thread) iteration) ∧
      (∀ returning,sourceCtaPoints returning snapshot.output.final.events=
        [sourceCtaPoint p thread (firstBarrierSteps p thread+1)]++
          log.map (fun iteration=>sourceCtaPoint p thread iteration.2)) ∧
      sourceWgmmaPoints snapshot.output.final.events=
        log.map (fun iteration=>sourceComputePoint p thread (iteration.1,iteration.2-3)) ∧
      sourceArrivals snapshot.output.final.events=
        (if producerFlag p thread then [sourceArrivalAt p thread 0 13,sourceArrivalAt p thread 1 16] else [])++
          log.flatMap (fun iteration=>refillArrivalLog p thread snapshot.entry.tripCount
            (producerFlag p thread) (iteration.1,iteration.2+6)) := by
  obtain ⟨log,trace,actual,cta,wgmma,arrivals⟩:=
    graph_original_pre_map_control_log p profile initial a b pre e admission complete w thread snapshot
  have recovered:=snapshot.entry.fixed_inputs p initial profile a b pre thread (e.execution.oracle thread)
  have before : (0:BitVec 32).toNat<snapshot.entry.tripCount.toNat:=by
    rw [recovered.2.2.2]
    have positive:=pre.atLeastTwoSlices
    change 0<p.slices.toNat
    omega
  refine ⟨log,trace,actual,?_,cta,wgmma,arrivals⟩
  intro iteration member
  exact (actual iteration member).refill_matrix_completion_of_candidate p profile initial a b pre
    e admission complete w constraints thread snapshot.entry.tripCount (producerFlag p thread) iteration
    recovered.2.2.2 (trace.member_counter_bound before iteration member)

#print axioms SourceRefillMatrixCompletion.matrix_data
#print axioms SourceMapControlIteration.refill_matrix_completion_of_candidate
#print axioms graph_all_source_refill_matrix_completion_of_candidate
end HopperMatmulParam
