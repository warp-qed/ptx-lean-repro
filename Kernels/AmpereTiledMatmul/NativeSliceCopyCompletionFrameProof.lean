import Kernels.AmpereTiledMatmul.NativeCopyCompletionFrameProof
import Kernels.AmpereTiledMatmul.CopyIdentityCompletionProof

namespace AmpereTiledMatmul.NativeFrame
open PTX.Model Verification
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

section
variable (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat) (pre : Pre p initial a b)
    (larger : MemoryEnvironment) (extension : Source.NativeMemoryExtends (memory p) larger)
    (e : ObservedExecution (extendedKernel p profile initial larger)) (complete : e.execution.Complete)
    (w : ConsistencyWitness)
include pre extension complete

/-- Actual copy completion in an arbitrary real K slice. No original
Consistent proof, numerical invariant or selected Oracle is needed. -/
theorem actual_slice_copy_completion (thread : ThreadCoord (geometry p))
    (active : tileInactive p thread p.m p.n=false) (slice : Nat) (before : slice<p.k.toNat/16) :
    ∃ (writeA writeB : MemoryAccess SymbolicByte) (effectA effectB wait : Nat),
      (w.graph e).event? effectA=some
        ⟨.asynchronous ((geometry p).threadId thread) (75+15*slice+3) 0 1,
          .memory ⟨.gpuThread ((geometry p).threadId thread),.store,⟨.weak,none,.generic⟩,none,some writeA⟩⟩ ∧
      (w.graph e).event? effectB=some
        ⟨.asynchronous ((geometry p).threadId thread) (75+15*slice+4) 0 1,
          .memory ⟨.gpuThread ((geometry p).threadId thread),.store,⟨.weak,none,.generic⟩,none,some writeB⟩⟩ ∧
      (w.graph e).copyGroupCompletionOrder effectA wait ∧
      (w.graph e).copyGroupCompletionOrder effectB wait ∧
      (w.graph e).asyncWait? wait=some
        (⟨(geometry p).threadId thread,75+15*slice+6,0,0⟩,⟨.copy,0,.full⟩) := by
  obtain ⟨start,runStart,pcStart,statusStart,regsStart,_⟩:=
    actual_active_entry p larger extension profile thread (e.execution.oracle thread) active
  obtain ⟨state,last,runHere,pc,status,regs,_⟩:=actual_active_history p larger extension profile thread
    (e.execution.oracle thread) (e.execution.steps thread) 75 (complete thread) (launchReadParams p)
    _ _ 0 (fun _=>0) start runStart pcStart statusStart regsStart slice
    (by intro earlier bound;exact loop_active_before_tiles p.k earlier (by omega))
  have running : (runNative p profile thread larger (e.execution.oracle thread) (75+15*slice)).status=.running:=by
    rw [runHere];exact status
  have clock:=MachineState.run_instruction_of_running program (geometry p) thread profile larger
    (e.execution.oracle thread) program_admitted (75+15*slice) running
  change (runNative p profile thread larger (e.execution.oracle thread) (75+15*slice)).instruction=75+15*slice+1 at clock
  rw [runHere] at clock
  obtain ⟨writeA,writeB,effectA,effectB,wait,actualA,actualB,completedA,completedB,waited⟩:=
    actual_iteration_copy_completion p profile initial larger extension e
      (extended_kernel_admitted p profile initial a b pre larger extension) complete w thread (75+15*slice)
      (launchReadParams p) _ _ (counterAt 0 slice) last state runHere pc status regs
      (loop_active_before_tiles p.k slice before)
  refine ⟨writeA,writeB,effectA,effectB,wait,?_,?_,completedA,completedB,?_⟩
  · simpa only [clock,Nat.add_assoc] using actualA
  · simpa only [clock,Nat.add_assoc] using actualB
  · simpa only [clock,Nat.add_assoc] using waited

/-- The unchanged uniqueness constraint identifies an arbitrary actual
classified copy with the real effect completed in its own slice. -/
theorem classified_copy_completed (constraints : CandidateConstraints e w)
    (thread : ThreadCoord (geometry p)) (active : tileInactive p thread p.m p.n=false)
    (slice : Nat) (before : slice<p.k.toNat/16) (isB : Bool)
    (id : Nat) (event : Event SymbolicByte) (access : MemoryAccess SymbolicByte)
    (actual : (w.graph e).event? id=some event)
    (classified : SharedCopyWriteAt p thread isB (75+15*slice+(if isB then 4 else 3)) event access) :
    ∃ wait,(w.graph e).copyGroupCompletionOrder id wait ∧
      (w.graph e).asyncWait? wait=some
        (⟨(geometry p).threadId thread,75+15*slice+6,0,0⟩,⟨.copy,0,.full⟩) := by
  obtain ⟨writeA,writeB,effectA,effectB,wait,actualA,actualB,completedA,completedB,waited⟩:=
    actual_slice_copy_completion p profile initial a b pre larger extension e complete w thread active slice before
  cases isB with
  | false=>
    have same : id=effectA:=(w.graph e).async_origin_identity_is_unique constraints.asyncSlots
      id effectA event _ ((geometry p).threadId thread) (75+15*slice+3) 0 1 actual actualA classified.1 rfl
    exact ⟨wait,by simpa only [same] using completedA,waited⟩
  | true=>
    have same : id=effectB:=(w.graph e).async_origin_identity_is_unique constraints.asyncSlots
      id effectB event _ ((geometry p).threadId thread) (75+15*slice+4) 0 1 actual actualB classified.1 rfl
    exact ⟨wait,by simpa only [same] using completedB,waited⟩

end
#print axioms actual_slice_copy_completion
#print axioms classified_copy_completed
end AmpereTiledMatmul.NativeFrame
