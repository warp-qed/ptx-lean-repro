import Kernels.HopperMatmul.RefillMatrixDataProof
import Kernels.HopperMatmul.OriginalPreMapControlProof
namespace HopperMatmul
open PTX.Model
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768

theorem SourceIterationTrace.member_counter_bound
    {tripCount counter : BitVec 32} {log : List SourceIteration}
    (trace : SourceIterationTrace tripCount counter log) :
    counter.toNat<tripCount.toNat →
      ∀ iteration∈log,iteration.1.toNat<tripCount.toNat := by
  induction trace with
  | finish counter instruction exit=>
    intro before iteration member
    have equal:=List.mem_singleton.mp member
    subst iteration
    exact before
  | advance counter instruction again rest ih=>
    intro before iteration member
    rcases List.mem_cons.mp member with equal | later
    · subst iteration
      exact before
    · exact ih ((loop_flag_nat counter tripCount).mp again) iteration later

/-- A postcondition about an actual source iteration's enabled refill,
retaining the real interpreter snapshot, transfer calls and write events. -/
def SourceRefillMatrixData
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8)
    (e : ObservedExecution (kernel p profile initial))
    (thread : ThreadCoord (geometry p)) (tripCount : BitVec 32) (producer : Bool)
    (iteration : SourceIteration) : Prop :=
  ∃ (index : Nat) (entry : MachineState)
    (snapshot : IterationSnapshot p profile thread (e.execution.oracle thread) index iteration.1 tripCount producer entry),
    snapshot.ctaClock=iteration.2 ∧
    ∀ active : (refillFlag iteration.1 tripCount && producer)=true,
      ∃ (bound : iteration.1.toNat+2<p.slices.toNat) (first second : MachineState),
        first=expectResult p thread (stageIndex iteration.1)
          (refillDispatch iteration.1 tripCount producer snapshot.computed.final) ∧
        TmaTransfer p thread (e.execution.oracle thread) (refillTmaSpec 0) first second ∧
        TmaTransfer p thread (e.execution.oracle thread) (refillTmaSpec 1) second snapshot.refilled ∧
        ATileWrites p thread first.instruction (BitVec.ofNat 64 (tileOffset (stageIndex iteration.1) 0))
          (iteration.1.toNat+2) bound a second.events ∧
        BTileWrites p thread second.instruction (BitVec.ofNat 64 (tileOffset (stageIndex iteration.1) 1))
          (iteration.1.toNat+2) bound b snapshot.refilled.events

theorem SourceMapControlIteration.refill_matrix_data_of_enabled_laws
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (e : ObservedExecution (kernel p profile initial))
    (admission : KernelAdmitted (kernel p profile initial)) (complete : e.execution.Complete)
    (w : ConsistencyWitness)
    (laws : (w.graph e).toByteGraph.EnabledMemoryLaws (w.graph e).po (w.cause e))
    (thread : ThreadCoord (geometry p)) (tripCount : BitVec 32) (producer : Bool)
    (iteration : SourceIteration)
    (actual : SourceMapControlIteration p profile thread (e.execution.oracle thread) tripCount producer iteration)
    (tripOriginal : tripCount=p.slices) (before : iteration.1.toNat<tripCount.toNat) :
    SourceRefillMatrixData p profile initial a b e thread tripCount producer iteration := by
  obtain ⟨index,entry,snapshot,pc,running,clock,maps⟩:=actual
  refine ⟨index,entry,snapshot,clock,?_⟩
  intro active
  have bound:=original_refill_slice_bound p initial a b pre iteration.1 tripCount producer tripOriginal before active
  obtain ⟨first,second,firstEq,da,db,aValues,bValues⟩:=
    snapshot.refill_matrix_writes_of_enabled_laws p profile initial a b pre e admission complete w laws thread
      index iteration.1 tripCount producer entry maps tripOriginal before active
  exact ⟨bound,first,second,firstEq,da,db,aValues,bValues⟩

/-- Same complete source, same joint CTA/WGMMA/refill log, original Pre.
Every actual enabled refill has the correct matrix values and stage
addresses. The original global guard obligation is still explicit. -/
theorem graph_all_source_refill_matrix_data_of_enabled_laws
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (e : ObservedExecution (kernel p profile initial))
    (admission : KernelAdmitted (kernel p profile initial)) (complete : e.execution.Complete)
    (w : ConsistencyWitness)
    (laws : (w.graph e).toByteGraph.EnabledMemoryLaws (w.graph e).po (w.cause e))
    (thread : ThreadCoord (geometry p))
    (snapshot : RawExecutionSnapshot p profile thread (e.execution.oracle thread) (e.execution.steps thread)) :
    ∃ log : List SourceIteration,
      SourceIterationTrace snapshot.entry.tripCount 0 log ∧
      (∀ iteration∈log,SourceMapControlIteration p profile thread (e.execution.oracle thread)
        snapshot.entry.tripCount (producerFlag p thread) iteration) ∧
      (∀ iteration∈log,SourceRefillMatrixData p profile initial a b e thread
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
    graph_original_pre_map_control_log_of_enabled_laws p profile initial a b pre e admission complete w laws thread snapshot
  have recovered:=entry_parameters_of_enabled_witness p profile initial a b pre e admission complete w laws thread snapshot.entry
  have before : (0:BitVec 32).toNat<snapshot.entry.tripCount.toNat:=by
    rw [recovered.2.2.2]
    have positive:=pre.atLeastTwoSlices
    change 0<p.slices.toNat
    omega
  refine ⟨log,trace,actual,?_,cta,wgmma,arrivals⟩
  intro iteration member
  exact (actual iteration member).refill_matrix_data_of_enabled_laws p profile initial a b pre
    e admission complete w laws thread snapshot.entry.tripCount (producerFlag p thread) iteration
    recovered.2.2.2 (trace.member_counter_bound before iteration member)

#print axioms SourceIterationTrace.member_counter_bound
#print axioms SourceMapControlIteration.refill_matrix_data_of_enabled_laws
#print axioms graph_all_source_refill_matrix_data_of_enabled_laws
end HopperMatmul
