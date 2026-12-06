import Kernels.HopperMatmulParam.ComputeFenceNoTouchProof
namespace HopperMatmulParam
open PTX.Model
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768

theorem compute_register_fenced (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (matrixA : Matrix 64 (inner p)) (matrixB : Matrix (inner p) 8) (pre : Pre p initial matrixA matrixB)
    (e : ObservedExecution (kernel p profile initial)) (w : ConsistencyWitness)
    (admitted : KernelAdmitted (kernel p profile initial)) (complete : e.execution.Complete)
    (thread : ThreadCoord (geometry p)) (entry : EntrySnapshot p initial profile thread (e.execution.oracle thread))
    (start : Nat) (counter : BitVec 32) (loopEntry : MachineState)
    (snapshot : ComputeSnapshot p initial thread (e.execution.oracle thread) counter loopEntry)
    (run : ComputeRun profile thread (e.execution.oracle thread) start snapshot)
    (pc : loopEntry.pc=24) (running : loopEntry.status=.running)
    (afterEntry : prefillSteps p thread+6≤ start) (operation : Nat)
    (operationHere : (w.graph e).wgmmaIssue? operation=some
      (⟨(geometry p).threadId thread,(descriptorPrefix counter snapshot.waited 5).instruction,0,0⟩,
        ⟨multiplySpec.n,snapshot.data.record (descriptorPrefix counter snapshot.waited 5)⟩))
    (register : Register)
    (protectedRegister : register∈(snapshot.data.record (descriptorPrefix counter snapshot.waited 5)).protectedRegisters) :
    (w.graph e).registerFencedForWgmma e.execution
      ⟨(geometry p).threadId thread,(descriptorPrefix counter snapshot.waited 5).instruction,0,0⟩
      (snapshot.data.record (descriptorPrefix counter snapshot.waited 5)) register := by
  obtain ⟨element,registerEq⟩:=graph_wgmma_register_index p profile initial matrixA matrixB pre e complete w operation
    ⟨(geometry p).threadId thread,(descriptorPrefix counter snapshot.waited 5).instruction,0,0⟩
    multiplySpec.n (snapshot.data.record (descriptorPrefix counter snapshot.waited 5))
    operationHere register protectedRegister
  obtain ⟨fence,fenceHere⟩:=entry_fence_observed p profile initial e w admitted complete thread entry
  have fenceClock:=entry_fence_instruction p profile initial e.execution admitted thread entry
  obtain ⟨inputPC,inputStatus⟩:=snapshot.input_control pc
  have inputClock:=MachineState.run_instruction_of_running program (geometry p) thread profile (memory p initial)
    (e.execution.oracle thread) admitted.instructions (start+8+snapshot.polls+5) (by
      change (runState p profile initial thread (e.execution.oracle thread) (start+8+snapshot.polls+5)).status=.running
      rw [run.inputRun];exact inputStatus.trans running)
  change (runState p profile initial thread (e.execution.oracle thread) (start+8+snapshot.polls+5)).instruction=_ at inputClock
  rw [run.inputRun] at inputClock
  refine ⟨fence,initializationFencePoint p thread entry.prefill,
    ⟨(loopInitPrefix entry.prefill 5).pc,.fence⟩,fenceHere,rfl,rfl,?_,?_,?_⟩
  · change (initializationFencePoint p thread entry.prefill).instruction<
      (descriptorPrefix counter snapshot.waited 5).instruction
    omega
  · rw [registerEq]
    exact compute_no_post_fence_accumulator_touch p profile initial e.execution admitted thread entry
      start counter loopEntry snapshot run pc running afterEntry element
  · intro other point shape prior priorHere sameThread lower upper priorRegister
    exact graph_default_accumulator_order p profile initial matrixA matrixB pre e complete w other operation
      point ⟨(geometry p).threadId thread,(descriptorPrefix counter snapshot.waited 5).instruction,0,0⟩
      shape multiplySpec.n prior (snapshot.data.record (descriptorPrefix counter snapshot.waited 5))
      priorHere operationHere register priorRegister protectedRegister

/-- Both sides of the original computed register-safety predicate, using
the actual entry fence and the actual following commit/wait0. -/
theorem compute_register_safe (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (matrixA : Matrix 64 (inner p)) (matrixB : Matrix (inner p) 8) (pre : Pre p initial matrixA matrixB)
    (e : ObservedExecution (kernel p profile initial)) (w : ConsistencyWitness)
    (constraints : CandidateConstraints e w) (admitted : KernelAdmitted (kernel p profile initial))
    (complete : e.execution.Complete) (thread : ThreadCoord (geometry p))
    (entry : EntrySnapshot p initial profile thread (e.execution.oracle thread))
    (start : Nat) (counter : BitVec 32) (loopEntry : MachineState)
    (snapshot : ComputeSnapshot p initial thread (e.execution.oracle thread) counter loopEntry)
    (run : ComputeRun profile thread (e.execution.oracle thread) start snapshot)
    (pc : loopEntry.pc=24) (running : loopEntry.status=.running)
    (afterEntry : prefillSteps p thread+6≤ start) (operation : Nat)
    (operationHere : (w.graph e).wgmmaIssue? operation=some
      (⟨(geometry p).threadId thread,(descriptorPrefix counter snapshot.waited 5).instruction,0,0⟩,
        ⟨multiplySpec.n,snapshot.data.record (descriptorPrefix counter snapshot.waited 5)⟩)) :
    (w.graph e).wgmmaRegisterSafe e.execution operation
      ⟨(geometry p).threadId thread,(descriptorPrefix counter snapshot.waited 5).instruction,0,0⟩
      (snapshot.data.record (descriptorPrefix counter snapshot.waited 5)) := by
  intro register protectedRegister
  exact ⟨compute_register_fenced p profile initial matrixA matrixB pre e w admitted complete thread entry start counter
      loopEntry snapshot run pc running afterEntry operation operationHere register protectedRegister,
    compute_wait_before_register_use p profile initial matrixA matrixB pre e w constraints admitted complete thread start
      counter loopEntry snapshot run pc running operation operationHere register protectedRegister⟩

#print axioms compute_register_fenced
#print axioms compute_register_safe
end HopperMatmulParam
