import Kernels.HopperMatmulParam.WitnessExecutionProof
import Kernels.HopperMatmulParam.WitnessSelectedThreadProof
import Kernels.HopperMatmulParam.MatrixPrefixProductProof
namespace HopperMatmulParam.Witness
open PTX.Model
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768

/-- Concrete ordinary data for the joint witness: input fragments come from
the actual original matrices, refills transport actual initial global bytes,
and each result is the accumulated matrix prefix. These are choices for one
candidate, never restrictions on arbitrary executions or extra Pre fields. -/
noncomputable def matrixAnswers (p : Params) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8)
    (thread : ThreadCoord (geometry p)) : LoopAnswers := by
  classical
  exact {
    a:=fun slice piece=>if bound : slice < p.slices.toNat then
      a (wgmma64A (wgmmaThreadLane ((geometry p).threadId thread)) piece).row
        (tileReductionIndex p slice bound
          (wgmma64A (wgmmaThreadLane ((geometry p).threadId thread)) piece).column) else 0
    b:=fun slice piece=>if bound : slice < p.slices.toNat then
      b (tileReductionIndex p slice bound
          (wgmma64B multiplySpec.n (wgmmaThreadLane ((geometry p).threadId thread)) piece).row)
        (wgmma64B multiplySpec.n (wgmmaThreadLane ((geometry p).threadId thread)) piece).column else 0
    result:=fun slice=>threadMatrixPrefix p a b thread (slice+1)
    payload:=fun slice role element=>⟨2,by decide,fun byte=>
      initial ⟨role.val,2*((element.val/16)*inner p+16*(slice+2)+element.val%16)+byte.val⟩⟩ }

noncomputable def matrixOracle (p : Params) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8)
    (thread : ThreadCoord (geometry p)) : Oracle :=
  sourceOracle p initial thread (matrixAnswers p initial a b thread) (fun _=>.scalar (.bits 32 0))

theorem matrix_thread_exits
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (thread : ThreadCoord (geometry p)) :
    ∃ steps,(runState p profile initial thread (matrixOracle p initial a b thread) steps).status=.exited ∧
      Nonempty (SelectedThreadLoop p profile initial thread (matrixAnswers p initial a b thread)
        (fun _=>.scalar (.bits 32 0)) steps) := by
  exact selected_thread_execution_exists p profile initial a b pre thread
    (matrixAnswers p initial a b thread) (by intro slice role element;rfl) _

noncomputable def matrixExecution
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b) :
    ExecutionCandidate (kernel p profile initial) :=
  ⟨matrixOracle p initial a b,
    fun thread=>Classical.choose (matrix_thread_exits p profile initial a b pre thread)⟩

theorem matrix_execution_complete
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b) :
    (matrixExecution p profile initial a b pre).Complete := by
  intro thread
  exact (Classical.choose_spec (matrix_thread_exits p profile initial a b pre thread)).1

theorem matrix_execution_faultFree
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b) :
    (matrixExecution p profile initial a b pre).FaultFree :=
  ExecutionCandidate.complete_faultFree _ (matrix_execution_complete p profile initial a b pre)

noncomputable def matrixThreadLoop
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (thread : ThreadCoord (geometry p)) :
    SelectedThreadLoop p profile initial thread (matrixAnswers p initial a b thread)
      (fun _=>.scalar (.bits 32 0)) ((matrixExecution p profile initial a b pre).steps thread) :=
  Classical.choice (Classical.choose_spec (matrix_thread_exits p profile initial a b pre thread)).2

#print axioms matrix_execution_complete
#print axioms matrix_execution_faultFree
end HopperMatmulParam.Witness
