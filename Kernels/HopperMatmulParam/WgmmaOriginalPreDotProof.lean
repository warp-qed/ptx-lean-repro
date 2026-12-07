import Kernels.HopperMatmulParam.WgmmaInputsUntaintedProof
import Kernels.HopperMatmulParam.WgmmaDotUpdateProof
namespace HopperMatmulParam
open PTX.Model
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768

/-- The full original computed WGMMA numerical guard is derived from the
original Pre and SAME candidate: noMixed, register safety and all input
untaintedness are proved, not supplied by the kernel caller. -/
theorem graph_wgmma_group_synchronized_of_original_pre
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (e : ObservedExecution (kernel p profile initial)) (w : ConsistencyWitness)
    (constraints : CandidateConstraints e w)
    (admitted : KernelAdmitted (kernel p profile initial)) (complete : e.execution.Complete)
    (operation : Nat) (point : ProgramPoint) (n : WgmmaN) (record : WgmmaIssueRecord n)
    (group : WgmmaGroup n)
    (matched : (w.graph e).validWgmmaGroup w.wgmma operation point record group) :
    (w.graph e).wgmmaGroupSynchronized e.execution (w.cause e) group := by
  apply (group_synchronized_iff_memory_obligations p profile initial a b pre e w
    constraints admitted complete operation point n record group matched).mpr
  exact graph_wgmma_group_inputs_untainted p profile initial a b pre e w constraints admitted complete
    operation point n record group matched

/-- A real source issue updates its actual group-operand dot product under
the original Pre. Identifying operands with original input-matrix elements
and proving the final all-slice matrix Post remain separate obligations. -/
theorem compute_dot_update_of_original_pre
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (matrixA : Matrix 64 (inner p)) (matrixB : Matrix (inner p) 8) (pre : Pre p initial matrixA matrixB)
    (e : ObservedExecution (kernel p profile initial)) (w : ConsistencyWitness)
    (constraints : CandidateConstraints e w) (admitted : KernelAdmitted (kernel p profile initial))
    (complete : e.execution.Complete) (thread : ThreadCoord (geometry p))
    (counter : BitVec 32) (entry : MachineState)
    (snapshot : ComputeSnapshot p initial thread (e.execution.oracle thread) counter entry)
    (operation : Nat) (group : WgmmaGroup multiplySpec.n)
    (found : (w.graph e).wgmmaIssue? operation=some
      (⟨(geometry p).threadId thread,(descriptorPrefix counter snapshot.waited 5).instruction,0,0⟩,
        ⟨multiplySpec.n,snapshot.data.record (descriptorPrefix counter snapshot.waited 5)⟩))
    (matched : (w.graph e).validWgmmaGroup w.wgmma operation
      ⟨(geometry p).threadId thread,(descriptorPrefix counter snapshot.waited 5).instruction,0,0⟩
      (snapshot.data.record (descriptorPrefix counter snapshot.waited 5)) group)
    (values : Fin 4 → ℝ)
    (registers : ∀ element,entry.registers (30+element.val)=some (.real .f32 (values element))) :
    ∀ element : Fin 4,snapshot.issued.registers (30+element.val)=some (.real .f32
      (realFinSum 16 (fun k=>
        wgmma64AValue group.record
          (wgmma64C multiplySpec.n (wgmmaThreadLane ((geometry p).threadId thread)) element).row k *
        wgmma64BValue group.record k
          (wgmma64C multiplySpec.n (wgmmaThreadLane ((geometry p).threadId thread)) element).column)
        +values element)) := by
  exact compute_dot_update_of_memory_obligations p profile initial matrixA matrixB pre e w
    constraints admitted complete thread counter entry snapshot operation group found matched
      (graph_wgmma_group_inputs_untainted p profile initial matrixA matrixB pre e w constraints admitted
        complete operation
          ⟨(geometry p).threadId thread,(descriptorPrefix counter snapshot.waited 5).instruction,0,0⟩
            multiplySpec.n (snapshot.data.record (descriptorPrefix counter snapshot.waited 5)) group matched)
      values registers

#print axioms graph_wgmma_group_synchronized_of_original_pre
#print axioms compute_dot_update_of_original_pre
end HopperMatmulParam
