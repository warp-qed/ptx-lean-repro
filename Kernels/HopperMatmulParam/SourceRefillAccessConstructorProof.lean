import Kernels.HopperMatmulParam.AllSourceMatrixDataProof
import Kernels.HopperMatmulParam.RefillAccessConstructorProof
namespace HopperMatmulParam
open PTX.Model
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768
def SourceRefillAccesses
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8)
    (e : ObservedExecution (kernel p profile initial))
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
        ATileAccesses p initial thread first.instruction (BitVec.ofNat 64 (tileOffset (stageIndex iteration.1) 0))
          (iteration.1.toNat+2) bound a second.events ∧
        BTileAccesses p initial thread second.instruction (BitVec.ofNat 64 (tileOffset (stageIndex iteration.1) 1))
          (iteration.1.toNat+2) bound b snapshot.refilled.events

theorem SourceMapControlIteration.refill_source_access_constructors
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (e : ObservedExecution (kernel p profile initial))
    (admission : KernelAdmitted (kernel p profile initial)) (complete : e.execution.Complete)
    (thread : ThreadCoord (geometry p)) (tripCount : BitVec 32) (producer : Bool)
    (iteration : SourceIteration)
    (actual : SourceMapControlIteration p initial profile thread (e.execution.oracle thread) tripCount producer iteration)
    (tripOriginal : tripCount=p.slices) (before : iteration.1.toNat<tripCount.toNat) :
    SourceRefillAccesses p profile initial a b e thread tripCount producer iteration := by
  obtain ⟨index,entry,snapshot,pc,running,clock,maps⟩:=actual
  refine ⟨index,entry,snapshot,clock,?_⟩
  intro active
  have bound:=original_refill_slice_bound p initial a b pre iteration.1 tripCount producer tripOriginal before active
  obtain ⟨first,second,firstEq,da,db,aValues,bValues⟩:=
    snapshot.refill_access_constructors p profile initial a b pre e admission complete thread
      index iteration.1 tripCount producer entry maps tripOriginal before active
  exact ⟨bound,first,second,firstEq,da,db,aValues,bValues⟩


#print axioms SourceMapControlIteration.refill_source_access_constructors
end HopperMatmulParam
