import Kernels.HopperMatmulParam.WitnessMatrixEntryReadsProof
namespace HopperMatmulParam.Witness
open PTX.Model
set_option maxHeartbeats 8000000
set_option maxRecDepth 32768

def StateNonSharedReads (p : Params) (initial : InitialMemory) (state : MachineState) : Prop :=
  ∀ event operation access,event∈state.events → event.memory?=some operation →
    operation.read=some access → ∀ byte value,
      access.atPhysical (memory p initial).layout byte value → byte.allocation≠6

theorem scalar_parameter_result_nonshared_reads
    (p : Params) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (thread : ThreadCoord (geometry p)) (state : MachineState) (slot : ScalarParameter)
    (property : StateNonSharedReads p initial state) :
    StateNonSharedReads p initial (scalarParameterResult p thread state slot) := by
  intro event operation access member memoryHere selected byte value physical
  change event∈state.events++[_] at member
  rcases List.mem_append.mp member with old | fresh
  · exact property event operation access old memoryHere selected byte value physical
  · have same := List.mem_singleton.mp fresh
    subst event
    cases memoryHere
    have accessEq : scalarParameterAccess p slot=access := Option.some.inj selected
    subst access
    have allocation := (scalar_parameter_access_initial_facts p initial a b pre slot byte value physical).1
    omega

theorem fixed_entry_nonshared_reads
    (p : Params) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (thread : ThreadCoord (geometry p)) :
    StateNonSharedReads p initial (fixedEntry p thread) := by
  have descriptor : StateNonSharedReads p initial (descriptorEntry p thread) := by
    intro event operation access member memoryHere selected byte value physical
    simp [descriptorEntry,descriptorParameterResult,MachineState.initial,MachineState.advance,MachineState.write] at member
    subst event
    cases memoryHere
  exact scalar_parameter_result_nonshared_reads p initial a b pre thread _ .slices
    (scalar_parameter_result_nonshared_reads p initial a b pre thread _ .output descriptor)

theorem expect_nonshared_reads
    (p : Params) (initial : InitialMemory) (thread : ThreadCoord (geometry p)) (stage : Fin 2)
    (state : MachineState) (property : StateNonSharedReads p initial state) :
    StateNonSharedReads p initial (expectResult p thread stage state) := by
  intro event operation access member memoryHere selected byte value physical
  change event∈state.events++[_] at member
  rcases List.mem_append.mp member with old | fresh
  · exact property event operation access old memoryHere selected byte value physical
  · have same := List.mem_singleton.mp fresh
    subst event
    cases memoryHere

theorem prefill_entry_nonshared_reads
    (p : Params) (initial : InitialMemory) (thread : ThreadCoord (geometry p))
    (state : MachineState) (property : StateNonSharedReads p initial state) :
    StateNonSharedReads p initial (prefillEntry p thread state) := by
  intro event operation access member memoryHere selected byte value physical
  cases flag : producerFlag p thread
  · simp [prefillEntry,afterFirstBarrier,firstBarrierState,publishedInit,
      initialized,initResult,afterProducerGuard,afterProducerCompare,afterThreadIndex,flag,
      MachineState.emitKinds,MachineState.write,MachineState.advance] at member
    rcases member with old | rfl | rfl
    · exact property event operation access old memoryHere selected byte value physical
    · cases memoryHere
    · cases memoryHere
  · simp [prefillEntry,afterFirstBarrier,firstBarrierState,publishedInit,
      initialized,initResult,afterProducerGuard,afterProducerCompare,afterThreadIndex,flag,
      MachineState.emitKinds,MachineState.write,MachineState.advance] at member
    rcases member with old | rfl | rfl | rfl | rfl | rfl
    · exact property event operation access old memoryHere selected byte value physical
    all_goals cases memoryHere

theorem transfer_nonshared_reads
    (p : Params) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (thread : ThreadCoord (geometry p)) (state next : MachineState) (spec : Tma2DInstruction)
    (slice : Fin p.slices.toNat) (stage role : Fin 2)
    (facts : TransferAccessFacts p initial thread state next spec slice stage role
      (fun element=>matrixCopyPayload p initial slice.val role element.val))
    (knownMap : state.memoryPointer (geometry p) thread spec.tensorMap=
      .ok (p.parameterWindow.base+BitVec.ofNat 64 (128*role.val)))
    (property : StateNonSharedReads p initial state) :
    StateNonSharedReads p initial next := by
  intro event operation access member memoryHere selected byte value physical
  rcases TransferAccessFacts.read_old_or_initial p initial a b pre thread state next spec slice stage role
    facts knownMap event member operation access memoryHere selected byte value physical with old | fresh
  · exact property event operation access old memoryHere selected byte value physical
  · rcases fresh.1 with allocation | allocation | allocation <;> omega

#print axioms fixed_entry_nonshared_reads
#print axioms prefill_entry_nonshared_reads
#print axioms transfer_nonshared_reads


theorem entry_prefill_nonshared_reads
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (thread : ThreadCoord (geometry p)) (tail : Oracle)
    (snapshot : EntrySnapshot p initial profile thread
      (prefillOracle (initialPrefillPayload p initial) tail)) :
    StateNonSharedReads p initial snapshot.prefill := by
  let O := prefillOracle (initialPrefillPayload p initial) tail
  let entry := prefillEntry p thread (runState p profile initial thread O 4)
  have fixed := actual_fixed_entry p profile initial a b pre thread O
  change runState p profile initial thread O 4=fixedEntry p thread at fixed
  have entryReads : StateNonSharedReads p initial entry := by
    apply prefill_entry_nonshared_reads
    rw [fixed]
    exact fixed_entry_nonshared_reads p initial a b pre thread
  by_cases producer : producerFlag p thread=true
  · obtain ⟨a0,b0,a1,da0,db0,da1,db1,fa0,fb0,fa1,fb1,query⟩ :=
      entry_prefill_transfer_access_facts p profile initial a b pre thread tail snapshot producer
    have maps := snapshot.prefill_descriptor_pointers p profile initial a b pre
      thread O a0 b0 a1 da0 db0 da1 db1
    have a0Reads := transfer_nonshared_reads p initial a b pre thread
      (expectResult p thread 0 entry) a0 (initialTmaSpec 0 0) _ 0 0 fa0 maps.1
      (expect_nonshared_reads p initial thread 0 entry entryReads)
    have b0Reads := transfer_nonshared_reads p initial a b pre thread
      a0 b0 (initialTmaSpec 0 1) _ 0 1 fb0 maps.2.1 a0Reads
    have a1Reads := transfer_nonshared_reads p initial a b pre thread
      (expectResult p thread 1 b0) a1 (initialTmaSpec 1 0) _ 1 0 fa1 maps.2.2.1
      (expect_nonshared_reads p initial thread 1 b0 b0Reads)
    exact transfer_nonshared_reads p initial a b pre thread
      a1 snapshot.prefill (initialTmaSpec 1 1) _ 1 1 fb1 maps.2.2.2 a1Reads
  · rcases snapshot.prefillData with ⟨flag,a0,b0,a1,da0,db0,da1,db1⟩ | ⟨flag,unchanged⟩
    · exact False.elim (producer flag)
    · rw [unchanged]
      exact entryReads


theorem entry_prefill_nonshared_reads_of_prefix
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (thread : ThreadCoord (geometry p)) (O tail : Oracle)
    (snapshot : EntrySnapshot p initial profile thread O)
    (equal : O=prefillOracle (initialPrefillPayload p initial) tail) :
    StateNonSharedReads p initial snapshot.prefill := by
  subst O
  exact entry_prefill_nonshared_reads p profile initial a b pre thread tail snapshot

theorem matrix_entry_prefill_nonshared_reads
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (thread : ThreadCoord (geometry p))
    (snapshot : EntrySnapshot p initial profile thread (matrixOracle p initial a b thread)) :
    StateNonSharedReads p initial snapshot.prefill := by
  by_cases producer : producerFlag p thread=true
  · let tail := loopOracle p (producerFlag p thread) (matrixAnswers p initial a b thread)
      (fun _=>.scalar (.bits 32 0)) p.slices.toNat 0
    have equal : matrixOracle p initial a b thread=prefillOracle (initialPrefillPayload p initial) tail := by
      simp only [matrixOracle,sourceOracle,prefillThreadOracle,tail,producer,↓reduceIte]
    exact entry_prefill_nonshared_reads_of_prefix p profile initial a b pre thread _ tail snapshot equal
  · have fixed := actual_fixed_entry p profile initial a b pre thread (matrixOracle p initial a b thread)
    change runState p profile initial thread (matrixOracle p initial a b thread) 4=fixedEntry p thread at fixed
    have before : StateNonSharedReads p initial
        (prefillEntry p thread (runState p profile initial thread (matrixOracle p initial a b thread) 4)) := by
      apply prefill_entry_nonshared_reads
      rw [fixed]
      exact fixed_entry_nonshared_reads p initial a b pre thread
    rcases snapshot.prefillData with ⟨enabled,a0,b0,a1,da0,db0,da1,db1⟩ | ⟨disabled,unchanged⟩
    · exact False.elim (producer enabled)
    · rw [unchanged]
      exact before

theorem loop_ready_nonshared_reads
    (p : Params) (initial : InitialMemory) (thread : ThreadCoord (geometry p))
    (state : MachineState) (property : StateNonSharedReads p initial state) :
    StateNonSharedReads p initial (loopReady p thread state) := by
  intro event operation access member memoryHere selected byte value physical
  change event∈(loopInitPrefix state 5).events++[_] at member
  rw [(loop_init_frame state 5 (by decide)).2.2.2.2] at member
  rcases List.mem_append.mp member with old | fresh
  · exact property event operation access old memoryHere selected byte value physical
  · have same := List.mem_singleton.mp fresh
    subst event
    cases memoryHere

theorem matrix_entry_ready_nonshared_reads
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (thread : ThreadCoord (geometry p))
    (snapshot : EntrySnapshot p initial profile thread (matrixOracle p initial a b thread)) :
    StateNonSharedReads p initial snapshot.ready :=
  loop_ready_nonshared_reads p initial thread snapshot.prefill
    (matrix_entry_prefill_nonshared_reads p profile initial a b pre thread snapshot)


#print axioms matrix_entry_ready_nonshared_reads
end HopperMatmulParam.Witness
