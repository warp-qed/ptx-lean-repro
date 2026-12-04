import Kernels.HopperMatmul.OriginalPreMapControlProof
namespace HopperMatmul
open PTX.Model
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768

/-- For an arbitrary item of the SAME actual joint source log, every
enabled refill reads the original A/B maps. Inactive iterations emit no
refill. The proof retains real transfer snapshots and their queried maps. -/
theorem SourceMapControlIteration.original_refill_maps_of_enabled_laws
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (e : ObservedExecution (kernel p profile initial))
    (admission : KernelAdmitted (kernel p profile initial)) (complete : e.execution.Complete)
    (w : ConsistencyWitness)
    (laws : (w.graph e).toByteGraph.EnabledMemoryLaws (w.graph e).po (w.cause e))
    (thread : ThreadCoord (geometry p)) (tripCount : BitVec 32) (producer : Bool)
    (iteration : SourceIteration)
    (actual : SourceMapControlIteration p profile thread (e.execution.oracle thread) tripCount producer iteration) :
    ∃ (index : Nat) (entry : MachineState)
      (snapshot : IterationSnapshot p profile thread (e.execution.oracle thread) index iteration.1 tripCount producer entry),
      snapshot.ctaClock=iteration.2 ∧
      ((refillFlag iteration.1 tripCount && producer)=true →
        ∃ first second,
          first=expectResult p thread (stageIndex iteration.1)
            (refillDispatch iteration.1 tripCount producer snapshot.computed.final) ∧
          TmaTransfer p thread (e.execution.oracle thread) (refillTmaSpec 0) first second ∧
          TmaTransfer p thread (e.execution.oracle thread) (refillTmaSpec 1) second snapshot.refilled ∧
          MachineState.readTensorMap2D (e.execution.oracle thread) first.query=.ok (aMap p) ∧
          MachineState.readTensorMap2D (e.execution.oracle thread) second.query=.ok (bMap p)) := by
  obtain ⟨index,entry,snapshot,pc,running,clock,maps⟩:=actual
  refine ⟨index,entry,snapshot,clock,?_⟩
  intro active
  rcases snapshot.refillData with ⟨enabled,first,second,firstEq,da,db⟩ | ⟨disabled,unchanged⟩
  · have known:=snapshot.refill_source_maps_of_enabled_laws p profile initial a b pre e admission complete w laws
      thread index iteration.1 tripCount producer entry maps first second firstEq da db
    exact ⟨first,second,firstEq,da,db,known⟩
  · rw [disabled] at active
    cases active

#print axioms SourceMapControlIteration.original_refill_maps_of_enabled_laws
end HopperMatmul
