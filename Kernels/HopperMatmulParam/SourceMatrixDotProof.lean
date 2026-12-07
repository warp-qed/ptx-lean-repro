import Kernels.HopperMatmulParam.SourceWgmmaGroupMatrixProof
import Kernels.HopperMatmulParam.WgmmaOriginalPreDotProof
namespace HopperMatmulParam
open PTX.Model
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768

/-- One actual source issue adds the dot product of the original A/B slice,
with every memory-value and collective-alignment obligation discharged. -/
theorem compute_original_matrix_dot_update
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (e : ObservedExecution (kernel p profile initial)) (w : ConsistencyWitness)
    (constraints : CandidateConstraints e w)
    (admitted : KernelAdmitted (kernel p profile initial)) (complete : e.execution.Complete)
    (producerSnapshot : RawExecutionSnapshot p initial profile (coord p 0)
      (e.execution.oracle (coord p 0)) (e.execution.steps (coord p 0)))
    (copies : SourceCopyInventory p profile initial e w)
    (thread : ThreadCoord (geometry p)) (source : SourceThreadInventory p profile initial e thread)
    (counter : BitVec 32) (clock : Nat) (member : (counter,clock)∈source.log)
    (bound : counter.toNat < p.slices.toNat) (entry : MachineState)
    (snapshot : ComputeSnapshot p initial thread (e.execution.oracle thread) counter entry)
    (issueClock : (descriptorPrefix counter snapshot.waited 5).instruction=clock-3)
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
        a (wgmma64C multiplySpec.n (wgmmaThreadLane ((geometry p).threadId thread)) element).row
          (tileReductionIndex p counter.toNat bound k) *
        b (tileReductionIndex p counter.toNat bound k)
          (wgmma64C multiplySpec.n (wgmmaThreadLane ((geometry p).threadId thread)) element).column)
        +values element)) := by
  have canonicalFound:=found
  have canonicalMatched:=matched
  rw [issueClock] at canonicalFound canonicalMatched
  have inputs:=source_wgmma_group_matrix_values p profile initial a b pre e w constraints admitted
    complete producerSnapshot copies thread source counter clock member bound operation
      (snapshot.data.record (descriptorPrefix counter snapshot.waited 5)) canonicalFound group canonicalMatched
  intro element
  have result:=compute_dot_update_of_original_pre p profile initial a b pre e w constraints admitted
    complete thread counter entry snapshot operation group found matched values registers element
  simpa only [inputs.1,inputs.2] using result

#print axioms compute_original_matrix_dot_update
end HopperMatmulParam
