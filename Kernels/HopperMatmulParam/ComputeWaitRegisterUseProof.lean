import Kernels.HopperMatmulParam.ComputeRequiredWaitProof
import Kernels.HopperMatmulParam.WgmmaGraphSignatureProof
namespace HopperMatmulParam
open PTX.Model
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768

/-- Completion-side register safety is derived from the actual commit/wait
and source signature, on the original single observed graph. -/
theorem compute_wait_before_register_use (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (matrixA : Matrix 64 (inner p)) (matrixB : Matrix (inner p) 8) (pre : Pre p initial matrixA matrixB)
    (e : ObservedExecution (kernel p profile initial)) (w : ConsistencyWitness)
    (constraints : CandidateConstraints e w) (admitted : KernelAdmitted (kernel p profile initial))
    (complete : e.execution.Complete) (thread : ThreadCoord (geometry p)) (start : Nat)
    (counter : BitVec 32) (entry : MachineState)
    (snapshot : ComputeSnapshot p initial thread (e.execution.oracle thread) counter entry)
    (run : ComputeRun profile thread (e.execution.oracle thread) start snapshot)
    (pc : entry.pc=24) (running : entry.status=.running) (operation : Nat)
    (operationHere : (w.graph e).wgmmaIssue? operation=some
      (⟨(geometry p).threadId thread,(descriptorPrefix counter snapshot.waited 5).instruction,0,0⟩,
        ⟨multiplySpec.n,snapshot.data.record (descriptorPrefix counter snapshot.waited 5)⟩))
    (register : Register)
    (protectedRegister : register∈(snapshot.data.record (descriptorPrefix counter snapshot.waited 5)).protectedRegisters) :
    (w.graph e).wgmmaWaitBeforeRegisterUse e.execution operation
      ⟨(geometry p).threadId thread,(descriptorPrefix counter snapshot.waited 5).instruction,0,0⟩
      (snapshot.data.record (descriptorPrefix counter snapshot.waited 5)) register := by
  obtain ⟨element,registerEq⟩:=graph_wgmma_register_index p profile initial matrixA matrixB pre e complete w operation
    ⟨(geometry p).threadId thread,(descriptorPrefix counter snapshot.waited 5).instruction,0,0⟩
    multiplySpec.n (snapshot.data.record (descriptorPrefix counter snapshot.waited 5))
    operationHere register protectedRegister
  obtain ⟨issue,commit,wait,async,commitHere,waitHere,required⟩:=
    compute_required_group_wait p profile initial e w constraints admitted complete thread start counter
      entry snapshot run pc running operation operationHere
  have evaluation:=MachineState.evalWgmma_of_data (descriptorPrefix counter snapshot.waited 5)
    snapshot.issued (geometry p) thread (memory p initial) (e.execution.oracle thread) multiplySpec snapshot.data snapshot.valid
  have clock:=MachineState.evalWgmma_instruction (descriptorPrefix counter snapshot.waited 5)
    snapshot.issued (geometry p) thread (memory p initial) (e.execution.oracle thread) multiplySpec evaluation
  refine ⟨issue,wait,⟨(geometry p).threadId thread,snapshot.issued.instruction+1,1,1⟩,
    ⟨.wgmma,0,.full⟩,async,required,waitHere,rfl,rfl,?_,?_⟩
  · rw [clock,registerEq]
    exact compute_no_early_accumulator_touch p profile initial e.execution admitted thread start counter
      entry snapshot run pc running element
  · intro other point shape later laterHere sameThread lower upper laterRegister
    exact graph_default_accumulator_order p profile initial matrixA matrixB pre e complete w operation other
      ⟨(geometry p).threadId thread,(descriptorPrefix counter snapshot.waited 5).instruction,0,0⟩
      point multiplySpec.n shape (snapshot.data.record (descriptorPrefix counter snapshot.waited 5)) later
      operationHere laterHere register protectedRegister laterRegister

#print axioms compute_wait_before_register_use
end HopperMatmulParam
