import Kernels.AmpereTiledMatmul.NativeGlobalWriteLoopFrameProof
import Kernels.AmpereTiledMatmul.SharedReadClassificationProof
import Kernels.AmpereTiledMatmul.SourceProof

namespace AmpereTiledMatmul.NativeFrame
open PTX.Model Verification
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

section
variable (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat) (pre : Pre p initial a b)
    (larger : MemoryEnvironment) (extension : Source.NativeMemoryExtends (memory p) larger)
    (e : ObservedExecution (extendedKernel p profile initial larger)) (complete : e.execution.Complete)
    (w : ConsistencyWitness) (constraints : CandidateConstraints e w)
include pre extension complete constraints

/-- Actual shared reads of one enlarged iteration use the original successful
source evaluation with exactly the same Oracle and full next states. No
original Consistent witness is assumed. -/
theorem iteration_shared_read_classification
    (thread : ThreadCoord (geometry p)) (index : Nat) (inputs : ReadParams)
    (sourceA sourceB : BitVec 64) (counter : Word) (accumulator : Fin 4 → ℝ) (s : MachineState)
    (hstart : runNative p profile thread larger (e.execution.oracle thread) index=s)
    (hpc : s.pc=75) (hs : s.status=.running)
    (regs : LoopRegisters p thread inputs sourceA sourceB counter accumulator s)
    (active : loopInactive counter inputs.k=false)
    (event : Event SymbolicByte) (operation : MemoryOperation SymbolicByte) (access : MemoryAccess SymbolicByte)
    (member : event∈(runNative p profile thread larger (e.execution.oracle thread) (index+15)).events)
    (memory : event.memory?=some operation) (reading : operation.read=some access)
    (shared : access.footprint.space=.shared ((geometry p).threadId thread).cta) :
    event∈s.events ∨ SharedReadAt p thread (s.instruction+7) event access ∨
      SharedReadAt p thread (s.instruction+8) event access := by
  let original:=originalObserved p profile initial a b pre larger e
  have oldComplete:=originalObserved_complete p profile initial a b pre larger extension e complete w constraints
  have oldStart:=(completed_consistent_run_eq p profile initial a b pre larger extension e complete w constraints
    thread index).trans hstart
  have oldMember : event∈(runState p profile thread (e.execution.oracle thread) (index+15)).events:=by
    rw [completed_consistent_run_eq p profile initial a b pre larger extension e complete w constraints
      thread (index+15)]
    exact member
  exact Verification.actual_iteration_shared_read_classification p profile initial original oldComplete thread index
    inputs sourceA sourceB counter accumulator s oldStart hpc hs regs active event operation access oldMember memory reading shared

/-- Real slice identity for every newly emitted shared read in an arbitrary
finite active history. Accumulator values remain the actual unknown MMA
answers; no numeric correctness or memory-law applicability is assumed. -/
theorem history_shared_read_classification
    (thread : ThreadCoord (geometry p)) (index : Nat) (inputs : ReadParams)
    (sourceA sourceB : BitVec 64) (counter : Word) (accumulator : Fin 4 → ℝ) (s : MachineState)
    (hstart : runNative p profile thread larger (e.execution.oracle thread) index=s)
    (hpc : s.pc=75) (hs : s.status=.running)
    (regs : LoopRegisters p thread inputs sourceA sourceB counter accumulator s) :
    ∀ count,(∀ earlier,earlier<count → loopInactive (counterAt counter earlier) inputs.k=false) →
    ∀ event operation access,
      event∈(runNative p profile thread larger (e.execution.oracle thread) (index+15*count)).events →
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
      actual_active_history p larger extension profile thread (e.execution.oracle thread) (e.execution.steps thread) index (complete thread)
        inputs sourceA sourceB counter accumulator s hstart hpc hs regs count earlierActive
    have time : index+15*(count+1)=index+15*count+15:=by omega
    rw [time] at member
    have classified:=iteration_shared_read_classification p profile initial a b pre larger extension e complete w constraints thread
      (index+15*count) inputs (pointerAt sourceA count) (pointerAt sourceB count) (counterAt counter count)
      previousAccumulator previous runPrevious pcPrevious statusPrevious regsPrevious
      (active count (by omega)) event operation access member memory reading shared
    rcases classified with old | readA | readB
    · have prior : event∈(runNative p profile thread larger (e.execution.oracle thread) (index+15*count)).events:=by
        rw [runPrevious];exact old
      rcases ih earlierActive event operation access prior memory reading shared with old | ⟨slice,bound,read⟩
      · exact Or.inl old
      · exact Or.inr ⟨slice,by omega,read⟩
    · have stillRunning : (runNative p profile thread larger (e.execution.oracle thread) (index+15*count)).status=.running:=by
        rw [runPrevious];exact statusPrevious
      have oldRunning : (runState p profile thread (e.execution.oracle thread) (index+15*count)).status=.running:=by
        rw [completed_consistent_run_eq p profile initial a b pre larger extension e complete w constraints thread (index+15*count)]
        exact stillRunning
      have clock:=MachineState.run_instruction_of_running program (geometry p) thread profile (AmpereTiledMatmul.memory p)
        (e.execution.oracle thread) program_admitted (index+15*count) oldRunning
      change (runState p profile thread (e.execution.oracle thread) (index+15*count)).instruction=index+15*count+1 at clock
      rw [completed_consistent_run_eq p profile initial a b pre larger extension e complete w constraints thread (index+15*count)] at clock
      rw [runPrevious] at clock
      exact Or.inr ⟨count,by omega,Or.inl (by simpa only [clock,Nat.add_assoc] using readA)⟩
    · have stillRunning : (runNative p profile thread larger (e.execution.oracle thread) (index+15*count)).status=.running:=by
        rw [runPrevious];exact statusPrevious
      have oldRunning : (runState p profile thread (e.execution.oracle thread) (index+15*count)).status=.running:=by
        rw [completed_consistent_run_eq p profile initial a b pre larger extension e complete w constraints thread (index+15*count)]
        exact stillRunning
      have clock:=MachineState.run_instruction_of_running program (geometry p) thread profile (AmpereTiledMatmul.memory p)
        (e.execution.oracle thread) program_admitted (index+15*count) oldRunning
      change (runState p profile thread (e.execution.oracle thread) (index+15*count)).instruction=index+15*count+1 at clock
      rw [completed_consistent_run_eq p profile initial a b pre larger extension e complete w constraints thread (index+15*count)] at clock
      rw [runPrevious] at clock
      exact Or.inr ⟨count,by omega,Or.inr (by simpa only [clock,Nat.add_assoc] using readB)⟩

end
#print axioms iteration_shared_read_classification
#print axioms history_shared_read_classification
end AmpereTiledMatmul.NativeFrame
