import Kernels.HopperMatmulParam.NoMixedProof
import Kernels.HopperMatmulParam.TmaInitialDataProof
import Kernels.HopperMatmulParam.PrefillDescriptorPointerProof
namespace HopperMatmulParam
open PTX.Model
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768

theorem EntrySnapshot.prefill_events_in_thread
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (e : ObservedExecution (kernel p profile initial))
    (admission : KernelAdmitted (kernel p profile initial)) (complete : e.execution.Complete)
    (thread : ThreadCoord (geometry p))
    (snapshot : EntrySnapshot p initial profile thread (e.execution.oracle thread)) :
    snapshot.prefill.events⊆e.execution.threadEvents thread := by
  have readyBefore:=MachineState.running_index_before_exit program (geometry p) thread profile (memory p initial)
    (e.execution.oracle thread) (e.execution.steps thread) (prefillSteps p thread+6) (complete thread)
    (by
      change (runState p profile initial thread (e.execution.oracle thread) (prefillSteps p thread+6)).status=.running
      rw [snapshot.readyRun]
      exact snapshot.readyRunning)
  intro event member
  have earlierEvent : event∈(runState p profile initial thread (e.execution.oracle thread) (prefillSteps p thread)).events:=by
    rw [snapshot.prefillRun]
    exact member
  exact MachineState.run_event_mem_of_le program (geometry p) thread profile (memory p initial)
    (e.execution.oracle thread) admission.instructions (prefillSteps p thread) (e.execution.steps thread)
    (by omega) event earlierEvent

/-- All four original prefill calls of the actual completed producer emit
the original matrices' f16 bytes at the actual two-stage swizzled addresses.
This proves transfer values, not consumer visibility or a completion phase. -/
theorem EntrySnapshot.prefill_matrix_writes_of_candidate
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (e : ObservedExecution (kernel p profile initial))
    (admission : KernelAdmitted (kernel p profile initial)) (complete : e.execution.Complete)
    (w : ConsistencyWitness)
    (constraints : CandidateConstraints e w)
    (thread : ThreadCoord (geometry p))
    (snapshot : EntrySnapshot p initial profile thread (e.execution.oracle thread))
    (producer : producerFlag p thread=true) :
    ∃ a0 b0 a1,
      TmaTransfer p initial thread (e.execution.oracle thread) (initialTmaSpec 0 0)
        (expectResult p thread 0 (prefillEntry p thread (runState p profile initial thread (e.execution.oracle thread) 4))) a0 ∧
      TmaTransfer p initial thread (e.execution.oracle thread) (initialTmaSpec 0 1) a0 b0 ∧
      TmaTransfer p initial thread (e.execution.oracle thread) (initialTmaSpec 1 0) (expectResult p thread 1 b0) a1 ∧
      TmaTransfer p initial thread (e.execution.oracle thread) (initialTmaSpec 1 1) a1 snapshot.prefill ∧
      ATileWrites p initial thread
        (expectResult p thread 0 (prefillEntry p thread (runState p profile initial thread (e.execution.oracle thread) 4))).instruction
        (BitVec.ofNat 64 (tileOffset 0 0)) 0 (pre_initial_stage_bound p initial a b pre 0) a a0.events ∧
      BTileWrites p initial thread a0.instruction (BitVec.ofNat 64 (tileOffset 0 1))
        0 (pre_initial_stage_bound p initial a b pre 0) b b0.events ∧
      ATileWrites p initial thread (expectResult p thread 1 b0).instruction (BitVec.ofNat 64 (tileOffset 1 0))
        1 (pre_initial_stage_bound p initial a b pre 1) a a1.events ∧
      BTileWrites p initial thread a1.instruction (BitVec.ofNat 64 (tileOffset 1 1))
        1 (pre_initial_stage_bound p initial a b pre 1) b snapshot.prefill.events := by
  have laws:=candidate_memory_laws_of_pre p profile initial a b pre e complete w constraints
  rcases snapshot.prefillData with ⟨flag,a0,b0,a1,da0,db0,da1,db1⟩ | ⟨flag,unchanged⟩
  · have maps:=snapshot.prefill_descriptor_pointers p profile initial a b pre
      thread (e.execution.oracle thread) a0 b0 a1 da0 db0 da1 db1
    have prefInThread:=snapshot.prefill_events_in_thread p profile initial e admission complete thread
    have expectSubset : b0.events⊆(expectResult p thread 1 b0).events:=List.subset_append_left _ _
    have b0InThread : b0.events⊆e.execution.threadEvents thread:=
      fun _ member=>prefInThread (db1.events_subset (da1.events_subset (expectSubset member)))
    have a0InThread : a0.events⊆e.execution.threadEvents thread:=
      fun _ member=>b0InThread (db0.events_subset member)
    have a1InThread : a1.events⊆e.execution.threadEvents thread:=
      fun _ member=>prefInThread (db1.events_subset member)
    have a0Values:=da0.initial_a_tile_writes_of_enabled_laws p profile initial a b pre e admission complete w laws
      thread _ _ 0 maps.1 a0InThread
    have b0Values:=db0.initial_b_tile_writes_of_enabled_laws p profile initial a b pre e admission complete w laws
      thread _ _ 0 maps.2.1 b0InThread
    have a1Values:=da1.initial_a_tile_writes_of_enabled_laws p profile initial a b pre e admission complete w laws
      thread _ _ 1 maps.2.2.1 a1InThread
    have b1Values:=db1.initial_b_tile_writes_of_enabled_laws p profile initial a b pre e admission complete w laws
      thread _ _ 1 maps.2.2.2 prefInThread
    exact ⟨a0,b0,a1,da0,db0,da1,db1,a0Values,b0Values,a1Values,b1Values⟩
  · rw [producer] at flag
    cases flag

#print axioms EntrySnapshot.prefill_events_in_thread
#print axioms EntrySnapshot.prefill_matrix_writes_of_candidate
end HopperMatmulParam
