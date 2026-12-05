import Kernels.AmpereTiledMatmul.CopyCompletionProof

namespace AmpereTiledMatmul.Verification
open PTX.Model
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

theorem consistent_actual_slice_copy_completion (p : Params) (profile : MachineProfile)
    (initial : InitialMemory) (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat)
    (pre : Pre p initial a b) (e : ObservedExecution (kernel p profile initial))
    (consistent : Consistent e) (complete : e.execution.Complete)
    (w : ConsistencyWitness) (constraints : CandidateConstraints e w)
    (thread : ThreadCoord (geometry p)) (active : tileInactive p thread p.m p.n=false)
    (slice : Nat) (before : slice<p.k.toNat/16) :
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
  obtain ⟨s,runStart,pcStart,statusStart,regsStart⟩:=
    consistent_active_loop_entry p profile initial a b pre e consistent complete thread active
  obtain ⟨previous,accumulator,runPrevious,pcPrevious,statusPrevious,regsPrevious,_⟩:=
    actual_active_history p profile initial e consistent.1 complete w constraints thread 75
      (launchReadParams p) _ _ 0 (fun _=>0) s runStart pcStart statusStart regsStart slice
      (by intro earlier bound;exact loop_active_before_tiles p.k earlier (by omega))
  have copies:=actual_iteration_copy_completion p profile initial e consistent.1 complete w thread
    (75+15*slice) (launchReadParams p) _ _ (counterAt 0 slice) accumulator previous
    runPrevious pcPrevious statusPrevious regsPrevious (loop_active_before_tiles p.k slice before)
  have stillRunning : (runState p profile thread (e.execution.oracle thread) (75+15*slice)).status=.running:=by
    rw [runPrevious]
    exact statusPrevious
  have clock:=MachineState.run_instruction_of_running program (geometry p) thread profile (memory p)
    (e.execution.oracle thread) consistent.1.instructions (75+15*slice) stillRunning
  change (runState p profile thread (e.execution.oracle thread) (75+15*slice)).instruction=75+15*slice+1 at clock
  rw [runPrevious] at clock
  simpa only [clock,Nat.add_assoc] using copies

/-- Completion of an actual ordinary-copy data effect enters the unified
base through its existing copy component, without adding a new model rule. -/
theorem copy_completion_in_unified_base (g : ExecutionGraph SymbolicByte)
    (barriers : BarrierMatching) (mbarriers : MBarrierMatching)
    (effect wait : Nat) (completed : g.copyGroupCompletionOrder effect wait) :
    g.wgmmaAwareBaseCausality barriers mbarriers effect wait :=
  g.copy_aware_base_subset_wgmma_base barriers mbarriers
    (g.copy_base_subset_copy_aware_base barriers mbarriers
      (g.copy_order_into_copy_base barriers (Or.inr (Or.inr completed))))

theorem barrier_synchronization_in_unified_base (g : ExecutionGraph SymbolicByte)
    (barriers : BarrierMatching) (mbarriers : MBarrierMatching)
    (arrive ret : Nat) (synchronized : g.barrierSW barriers arrive ret) :
    g.wgmmaAwareBaseCausality barriers mbarriers arrive ret :=
  g.copy_aware_base_subset_wgmma_base barriers mbarriers
    (g.copy_base_subset_copy_aware_base barriers mbarriers
      (g.sw_into_copy_base barriers (Or.inr (Or.inl synchronized))))

#print axioms consistent_actual_slice_copy_completion
#print axioms copy_completion_in_unified_base
#print axioms barrier_synchronization_in_unified_base
end AmpereTiledMatmul.Verification
