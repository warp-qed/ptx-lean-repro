import Kernels.AmpereTiledMatmul.SharedReadClassificationProof

namespace AmpereTiledMatmul.Verification
open PTX.Model
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

/-- Classify every newly emitted shared read in an arbitrary actual active
K history. This covers the complete interval, including all control events. -/
theorem actual_history_shared_read_classification (p : Params) (profile : MachineProfile)
    (initial : InitialMemory) (e : ObservedExecution (kernel p profile initial))
    (admitted : KernelAdmitted (kernel p profile initial)) (complete : e.execution.Complete)
    (w : ConsistencyWitness) (constraints : CandidateConstraints e w)
    (thread : ThreadCoord (geometry p)) (index : Nat) (inputs : ReadParams)
    (a b : BitVec 64) (counter : Word) (accumulator : Fin 4 → ℝ) (s : MachineState)
    (hstart : runState p profile thread (e.execution.oracle thread) index=s)
    (hpc : s.pc=75) (hs : s.status=.running)
    (regs : LoopRegisters p thread inputs a b counter accumulator s) :
    ∀ count,(∀ earlier,earlier<count → loopInactive (counterAt counter earlier) inputs.k=false) →
    ∀ event operation access,
      event∈(runState p profile thread (e.execution.oracle thread) (index+15*count)).events →
      event.memory?=some operation → operation.read=some access →
      access.footprint.space=.shared ((geometry p).threadId thread).cta →
      event∈s.events ∨ ∃ slice,slice<count ∧
        (SharedReadAt p thread (index+15*slice+8) event access ∨
         SharedReadAt p thread (index+15*slice+9) event access) := by
  intro count
  induction count with
  | zero=>
    intro _ event operation access member _ _ _
    rw [Nat.mul_zero,Nat.add_zero,hstart] at member
    exact Or.inl member
  | succ count ih=>
    intro active event operation access member memory reading shared
    have earlierActive : ∀ earlier,earlier<count →
        loopInactive (counterAt counter earlier) inputs.k=false:=by
      intro earlier bound;exact active earlier (by omega)
    obtain ⟨previous,previousAccumulator,runPrevious,pcPrevious,statusPrevious,regsPrevious,_⟩:=
      actual_active_history p profile initial e admitted complete w constraints thread index
        inputs a b counter accumulator s hstart hpc hs regs count earlierActive
    have time : index+15*(count+1)=index+15*count+15:=by omega
    rw [time] at member
    have classified:=actual_iteration_shared_read_classification p profile initial e complete thread
      (index+15*count) inputs (pointerAt a count) (pointerAt b count) (counterAt counter count)
      previousAccumulator previous runPrevious pcPrevious statusPrevious regsPrevious
      (active count (by omega)) event operation access member memory reading shared
    rcases classified with old | readA | readB
    · have prior : event∈(runState p profile thread (e.execution.oracle thread) (index+15*count)).events:=by
        rw [runPrevious];exact old
      rcases ih earlierActive event operation access prior memory reading shared with old | ⟨slice,bound,read⟩
      · exact Or.inl old
      · exact Or.inr ⟨slice,by omega,read⟩
    · have stillRunning : (runState p profile thread (e.execution.oracle thread) (index+15*count)).status=.running:=by
        rw [runPrevious];exact statusPrevious
      have clock:=MachineState.run_instruction_of_running program (geometry p) thread profile (AmpereTiledMatmul.memory p)
        (e.execution.oracle thread) admitted.instructions (index+15*count) stillRunning
      change (runState p profile thread (e.execution.oracle thread) (index+15*count)).instruction=index+15*count+1 at clock
      rw [runPrevious] at clock
      exact Or.inr ⟨count,by omega,Or.inl (by simpa only [clock,Nat.add_assoc] using readA)⟩
    · have stillRunning : (runState p profile thread (e.execution.oracle thread) (index+15*count)).status=.running:=by
        rw [runPrevious];exact statusPrevious
      have clock:=MachineState.run_instruction_of_running program (geometry p) thread profile (AmpereTiledMatmul.memory p)
        (e.execution.oracle thread) admitted.instructions (index+15*count) stillRunning
      change (runState p profile thread (e.execution.oracle thread) (index+15*count)).instruction=index+15*count+1 at clock
      rw [runPrevious] at clock
      exact Or.inr ⟨count,by omega,Or.inr (by simpa only [clock,Nat.add_assoc] using readB)⟩

#print axioms actual_history_shared_read_classification
end AmpereTiledMatmul.Verification
