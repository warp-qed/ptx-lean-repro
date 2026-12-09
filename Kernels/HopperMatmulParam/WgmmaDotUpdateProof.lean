import Kernels.HopperMatmulParam.WgmmaGraphOperandLayoutProof
import Common.Proof.Execution.Collectives.WgmmaGroupRecordRules
namespace HopperMatmulParam
open PTX.Model
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768

/-- One real source issue adds the actual group operand dot product to its
incoming registers. The unchanged byte-memory obligations remain explicit;
this is not yet the original input-matrix Post theorem. -/
theorem compute_dot_update_of_memory_obligations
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
    (untainted : (w.graph e).wgmmaGroupInputsUntainted (w.cause e) group)
    (values : Fin 4 → ℝ)
    (registers : ∀ element,entry.registers (30+element.val)=some (.real .f32 (values element))) :
    ∀ element : Fin 4,snapshot.issued.registers (30+element.val)=some (.real .f32
      (realFinSum 16 (fun k=>
        wgmma64AValue group.record
          (wgmma64C multiplySpec.n (wgmmaThreadLane ((geometry p).threadId thread)) element).row k *
        wgmma64BValue group.record k
          (wgmma64C multiplySpec.n (wgmmaThreadLane ((geometry p).threadId thread)) element).column)
        +values element)) := by
  let point : ProgramPoint:=
    ⟨(geometry p).threadId thread,(descriptorPrefix counter snapshot.waited 5).instruction,0,0⟩
  let record:=snapshot.data.record (descriptorPrefix counter snapshot.waited 5)
  let lane:=wgmmaThreadLane ((geometry p).threadId thread)
  have recordEq : group.record lane=record :=
    (w.graph e).wgmma_group_issuing_record e.execution w.wgmma w.wgmmaControls (w.cause e)
      constraints.wgmma operation point multiplySpec.n record group found matched
  have accumulating : (group.record lane).accumulate=true := by
    rw [recordEq];exact snapshot.record_layout.2.2.2.2
  have negateA : (group.record lane).negateA=false := by rw [recordEq];rfl
  have negateB : (group.record lane).negateB=false := by rw [recordEq];rfl
  have accumulators : (group.record lane).accumulator=values := by
    rw [recordEq];exact snapshot.record_accumulator values registers
  have safe : (w.graph e).wgmmaGroupSynchronized e.execution (w.cause e) group :=
    (group_synchronized_iff_memory_obligations p profile initial matrixA matrixB pre e w constraints admitted complete
      operation point multiplySpec.n record group matched).mpr untainted
  intro element
  have result:=constraints.wgmma.result operation point multiplySpec.n record group found matched safe element
  have expected : wgmma64Expected group.record lane element=
      realFinSum 16 (fun k=>
        wgmma64AValue group.record (wgmma64C multiplySpec.n lane element).row k *
        wgmma64BValue group.record k (wgmma64C multiplySpec.n lane element).column)+values element := by
    simp only [wgmma64Expected,accumulating,negateA,negateB,wgmmaSign,Bool.false_eq_true,
      reduceIte,accumulators]
  rw [snapshot.valid.nextState]
  have output:=snapshot.data.result_register (descriptorPrefix counter snapshot.waited 5)
    (geometry p) thread snapshot.valid.distinct element
  rw [multiply_destination element] at output
  refine output.trans ?_
  apply congrArg (fun value=>some (Scalar.real .f32 value))
  exact result.trans expected

#print axioms compute_dot_update_of_memory_obligations
end HopperMatmulParam
