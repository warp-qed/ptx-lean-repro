import Kernels.HopperMatmulParam.WitnessMemorySharedValueProof
import Kernels.HopperMatmulParam.OutputMatrixValueProof
import Kernels.HopperMatmulParam.OutputCoverageProof
namespace HopperMatmulParam.Witness
open PTX.Model
set_option maxHeartbeats 8000000
set_option maxRecDepth 32768

theorem output_snapshot_accumulator_frame
    {p : Params} {initial : InitialMemory} {thread : ThreadCoord (geometry p)}
    {tid : BitVec 32} {pointer : BitVec 64} {values : Fin 4 → ℝ} {entry : MachineState}
    (snapshot : OutputSnapshot p initial thread tid pointer values entry) (element : Fin 4) :
    snapshot.final.registers (30+element.val)=entry.registers (30+element.val) := by
  exact (congrFun snapshot.trace.frame.2.2.2.2 (30+element.val)).trans
    (output_preserves_accumulators tid pointer entry element)

theorem matrix_execution_final_accumulator
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (thread : ThreadCoord (geometry p)) (element : Fin 4) :
    ((matrixExecution p profile initial a b pre).finalState thread).registers (30+element.val)=
      some (.real .f32 (product p a b
        (wgmma64C 0 (wgmmaThreadLane ((geometry p).threadId thread)) element).row
        (wgmma64C 0 (wgmmaThreadLane ((geometry p).threadId thread)) element).column)) := by
  let chosen := matrixThreadLoop p profile initial a b pre thread
  let O := matrixOracle p initial a b thread
  obtain ⟨output,exitedRun,exited,query⟩ := original_output_exists p profile initial a b pre thread O
    chosen.final (prefillSteps p thread+6+chosen.count)
    ((matrixAnswers p initial a b thread).result (p.slices.toNat-1))
    chosen.loopRun chosen.outputPC chosen.outputRunning chosen.threadIndex chosen.outputPointer chosen.outputValues
  have finalEq : (matrixExecution p profile initial a b pre).finalState thread=output.final := by
    change runState p profile initial thread O ((matrixExecution p profile initial a b pre).steps thread)=_
    exact (congrArg (fun steps : Nat=>runState p profile initial thread O steps) chosen.stepsEq).trans exitedRun
  rw [finalEq,output_snapshot_accumulator_frame]
  have actual := chosen.outputValues element
  change chosen.final.registers (30+element.val)=some
    (.real .f32 (threadMatrixPrefix p a b thread (p.slices.toNat-1+1) element)) at actual
  have count : p.slices.toNat-1+1=p.slices.toNat := by have bound:=pre.atLeastTwoSlices;omega
  rw [count] at actual
  exact actual.trans (congrArg (fun value=>some (Scalar.real .f32 value))
    (matrix_prefix_eq_product p a b _ _))

theorem matrix_raw_output_value
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (thread : ThreadCoord (geometry p))
    (snapshot : RawExecutionSnapshot p initial profile thread
      ((matrixObserved p profile initial a b pre).execution.oracle thread)
      ((matrixObserved p profile initial a b pre).execution.steps thread)) (element : Fin 4) :
    snapshot.values element=product p a b
      (wgmma64C 0 (wgmmaThreadLane ((geometry p).threadId thread)) element).row
      (wgmma64C 0 (wgmmaThreadLane ((geometry p).threadId thread)) element).column := by
  have actual := matrix_execution_final_accumulator p profile initial a b pre thread element
  change (runState p profile initial thread ((matrixObserved p profile initial a b pre).execution.oracle thread)
    ((matrixObserved p profile initial a b pre).execution.steps thread)).registers (30+element.val)=_ at actual
  rw [snapshot.completedRun,output_snapshot_accumulator_frame,snapshot.loopValues element] at actual
  exact (Scalar.real.inj (Option.some.inj actual)).2

theorem matrix_output_read_observer
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (w : ConsistencyWitness) (read : Nat) (byte : PhysicalByte) (value : SymbolicByte)
    (reading : (w.graph (matrixObserved p profile initial a b pre)).toByteGraph.reads read byte value)
    (allocation : byte.allocation=2) :
    ∃ site∈(matrixObserved p profile initial a b pre).domain.sites,
      byte=site.physical ∧ value=(matrixObserved p profile initial a b pre).observed site.physical ∧
      (w.graph (matrixObserved p profile initial a b pre)).event? read=some
        (observerEvent (geometry p).launch site ((matrixObserved p profile initial a b pre).observed site.physical)) := by
  let e := matrixObserved p profile initial a b pre
  obtain ⟨operation,found,access,selected,physical⟩ := reading
  rcases graph_operation_regime p profile initial a b pre e
    (matrix_observed_complete p profile initial a b pre) w read operation found with regular | observed
  · rcases regular.2 with prefixAccess | ⟨noReads,rest⟩
    · rcases prefixAccess access (Or.inl selected) with ⟨⟨owner,space⟩,rest⟩ | input
      · have shared := shared_write_allocation p initial access owner space byte value physical
        omega
      · exact False.elim ((input byte value physical).1 allocation)
    · rw [noReads] at selected
      cases selected
  · obtain ⟨site,member,rfl,here⟩ := observed
    have accessEq : (⟨singletonFootprint site.address,fun _=>e.observed site.physical⟩ :
        MemoryAccess SymbolicByte)=access := Option.some.inj selected
    subst access
    have same := observer_access_physical_unique (memory p initial).layout site
      (e.observed site.physical) byte value (e.domain.resolved site member) physical
    exact ⟨site,member,same.1,same.2,here⟩

#print axioms matrix_execution_final_accumulator
#print axioms matrix_raw_output_value
#print axioms matrix_output_read_observer
end HopperMatmulParam.Witness
