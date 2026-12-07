import Kernels.HopperMatmulParam.SourceTmaCompletionProof
import Kernels.HopperMatmulParam.SourceBulkIssueGraphProof
namespace HopperMatmulParam
open PTX.Model
set_option maxHeartbeats 8000000
set_option maxRecDepth 32768

theorem EntrySnapshot.source_prefill_copy_completions
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (e : ObservedExecution (kernel p profile initial))
    (admission : KernelAdmitted (kernel p profile initial)) (complete : e.execution.Complete)
    (w : ConsistencyWitness)
    (thread : ThreadCoord (geometry p))
    (snapshot : EntrySnapshot p initial profile thread (e.execution.oracle thread))
    (producer : producerFlag p thread=true) :
    ∃ a0 b0 a1,
      TmaTransfer p initial thread (e.execution.oracle thread) (initialTmaSpec 0 0)
        (expectResult p thread 0 (prefillEntry p thread (runState p profile initial thread (e.execution.oracle thread) 4))) a0 ∧
      TmaTransfer p initial thread (e.execution.oracle thread) (initialTmaSpec 0 1) a0 b0 ∧
      TmaTransfer p initial thread (e.execution.oracle thread) (initialTmaSpec 1 0) (expectResult p thread 1 b0) a1 ∧
      TmaTransfer p initial thread (e.execution.oracle thread) (initialTmaSpec 1 1) a1 snapshot.prefill ∧
      SourceCopyCompletion e w thread
        (expectResult p thread 0 (prefillEntry p thread (runState p profile initial thread (e.execution.oracle thread) 4))).instruction 0 0 ∧
      SourceCopyCompletion e w thread a0.instruction 0 1 ∧
      SourceCopyCompletion e w thread (expectResult p thread 1 b0).instruction 1 0 ∧
      SourceCopyCompletion e w thread a1.instruction 1 1 := by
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
    exact ⟨a0,b0,a1,da0,db0,da1,db1,
      da0.initial_source_completion a b pre e w thread _ _ 0 0 maps.1 a0InThread,
      db0.initial_source_completion a b pre e w thread _ _ 0 1 maps.2.1 b0InThread,
      da1.initial_source_completion a b pre e w thread _ _ 1 0 maps.2.2.1 a1InThread,
      db1.initial_source_completion a b pre e w thread _ _ 1 1 maps.2.2.2 prefInThread⟩
  · rw [producer] at flag
    cases flag

theorem IterationSnapshot.source_refill_copy_completions
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (e : ObservedExecution (kernel p profile initial))
    (admission : KernelAdmitted (kernel p profile initial)) (complete : e.execution.Complete)
    (w : ConsistencyWitness)
    (thread : ThreadCoord (geometry p)) (index : Nat) (counter tripCount : BitVec 32)
    (producer : Bool) (entry : MachineState)
    (snapshot : IterationSnapshot p initial profile thread (e.execution.oracle thread) index counter tripCount producer entry)
    (registers : DescriptorRegisters p entry)
    (active : (refillFlag counter tripCount && producer)=true) :
    ∃ first second,
      first=expectResult p thread (stageIndex counter)
        (refillDispatch counter tripCount producer snapshot.computed.final) ∧
      TmaTransfer p initial thread (e.execution.oracle thread) (refillTmaSpec 0) first second ∧
      TmaTransfer p initial thread (e.execution.oracle thread) (refillTmaSpec 1) second snapshot.refilled ∧
      SourceCopyCompletion e w thread first.instruction (stageIndex counter) 0 ∧
      SourceCopyCompletion e w thread second.instruction (stageIndex counter) 1 := by
  rcases snapshot.refillData with ⟨enabled,first,second,firstEq,da,db⟩ | ⟨disabled,unchanged⟩
  · have maps:=snapshot.refill_descriptor_pointers p initial profile thread (e.execution.oracle thread)
      index counter tripCount producer entry registers first second firstEq da
    have firstRegister : first.registers 13=some (.bits 32 (barrierWord counter)):=by
      rw [firstEq]
      exact (refill_dispatch_register_frame counter tripCount producer snapshot.computed.final 13
        (by decide) (by decide) (by decide)).trans snapshot.computed.tma_barrier_register
    have secondRegister : second.registers 13=some (.bits 32 (barrierWord counter)):=
      (congrFun da.registers 13).trans firstRegister
    have refilledInThread:=snapshot.refill_events_in_thread p profile initial e admission complete thread
      index counter tripCount producer entry
    have secondInThread : second.events⊆e.execution.threadEvents thread:=
      fun _ member=>refilledInThread (db.events_subset member)
    exact ⟨first,second,firstEq,da,db,
      da.refill_source_completion a b pre e w thread first second counter 0 maps.1 firstRegister secondInThread,
      db.refill_source_completion a b pre e w thread second snapshot.refilled counter 1 maps.2 secondRegister refilledInThread⟩
  · rw [disabled] at active
    cases active


#print axioms EntrySnapshot.source_prefill_copy_completions
#print axioms IterationSnapshot.source_refill_copy_completions
end HopperMatmulParam
