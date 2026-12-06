import Kernels.HopperMatmulParam.NoMixedProof
import Kernels.HopperMatmulParam.WgmmaGraphRegisterSafetyProof
namespace HopperMatmulParam
open PTX.Model
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768

/-- Actual matched groups satisfy register safety and the source-derived
whole-candidate noMixed guard. Shared-input untaintedness is the remaining
protocol obligation; it is not added to Pre or Consistent. -/
theorem group_synchronized_iff_memory_obligations
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (matrixA : Matrix 64 (inner p)) (matrixB : Matrix (inner p) 8) (pre : Pre p initial matrixA matrixB)
    (e : ObservedExecution (kernel p profile initial)) (w : ConsistencyWitness)
    (constraints : CandidateConstraints e w) (admitted : KernelAdmitted (kernel p profile initial))
    (complete : e.execution.Complete) (operation : Nat) (point : ProgramPoint)
    (n : WgmmaN) (record : WgmmaIssueRecord n) (group : WgmmaGroup n)
    (matched : (w.graph e).validWgmmaGroup w.wgmma operation point record group) :
    (w.graph e).wgmmaGroupSynchronized e.execution (w.cause e) group ↔
      (w.graph e).wgmmaGroupInputsUntainted (w.cause e) group := by
  constructor
  · intro safe
    exact safe.2.2
  · intro untainted
    exact ⟨complete_pre_no_mixed p profile initial matrixA matrixB pre e complete w,graph_wgmma_group_register_safe p profile initial matrixA matrixB pre e w constraints admitted complete
      operation point n record group matched,untainted⟩

/-- Actual recorded WGMMA values are bound to the generic matrix rule once
the remaining byte-memory obligations are proved for that same witness. -/
theorem compute_group_with_memory_obligations
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (matrixA : Matrix 64 (inner p)) (matrixB : Matrix (inner p) 8) (pre : Pre p initial matrixA matrixB)
    (e : ObservedExecution (kernel p profile initial)) (w : ConsistencyWitness)
    (constraints : CandidateConstraints e w) (admitted : KernelAdmitted (kernel p profile initial))
    (complete : e.execution.Complete) (thread : ThreadCoord (geometry p)) (index : Nat)
    (counter : BitVec 32) (entry : MachineState)
    (snapshot : ComputeSnapshot p initial thread (e.execution.oracle thread) counter entry)
    (run : ComputeRun profile thread (e.execution.oracle thread) index snapshot)
    (pc : entry.pc=24) (running : entry.status=.running) :
    ∃ (operation : Nat) (group : WgmmaGroup multiplySpec.n),
      (w.graph e).wgmmaIssue? operation=some
        (⟨(geometry p).threadId thread,(descriptorPrefix counter snapshot.waited 5).instruction,0,0⟩,
          ⟨multiplySpec.n,snapshot.data.record (descriptorPrefix counter snapshot.waited 5)⟩) ∧
      (w.graph e).validWgmmaGroup w.wgmma operation
        ⟨(geometry p).threadId thread,(descriptorPrefix counter snapshot.waited 5).instruction,0,0⟩
        (snapshot.data.record (descriptorPrefix counter snapshot.waited 5)) group ∧
      (w.graph e).wgmmaGroupRegisterSafe e.execution group ∧
      ((w.graph e).wgmmaGroupInputsUntainted (w.cause e) group →
          ∀ element : Fin 4,snapshot.issued.registers (30+element.val)=some
            (.real .f32 (wgmma64Expected group.record (wgmmaThreadLane ((geometry p).threadId thread)) element))) := by
  obtain ⟨operation,group,found,matched,launched,result⟩:=compute_group_with_witness p profile initial e w
    constraints admitted complete thread index counter entry snapshot run pc running
  refine ⟨operation,group,found,matched,graph_wgmma_group_register_safe p profile initial matrixA matrixB pre e w constraints
    admitted complete operation _ multiplySpec.n _ group matched,?_⟩
  intro memoryObligations
  exact result ((group_synchronized_iff_memory_obligations p profile initial matrixA matrixB pre e w constraints admitted complete
    operation _ multiplySpec.n _ group matched).mpr memoryObligations)

#print axioms group_synchronized_iff_memory_obligations
#print axioms compute_group_with_memory_obligations
end HopperMatmulParam
