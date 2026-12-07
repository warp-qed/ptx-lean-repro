import Kernels.HopperMatmulParam.WitnessEntryPrefillFactsProof
namespace HopperMatmulParam.Witness
open PTX.Model
set_option maxHeartbeats 8000000
set_option maxRecDepth 32768

def StateInitialReads (p : Params) (initial : InitialMemory) (state : MachineState) : Prop :=
  ∀ event operation access,event∈state.events → event.memory?=some operation →
    operation.read=some access → ∀ byte value,
      access.atPhysical (memory p initial).layout byte value → initial byte=value

theorem scalar_parameter_result_initial_reads
    (p : Params) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (thread : ThreadCoord (geometry p)) (state : MachineState) (slot : ScalarParameter)
    (property : StateInitialReads p initial state) :
    StateInitialReads p initial (scalarParameterResult p thread state slot) := by
  intro event operation access member memoryHere selected byte value physical
  change event∈state.events++[_] at member
  rcases List.mem_append.mp member with old | fresh
  · exact property event operation access old memoryHere selected byte value physical
  · have same := List.mem_singleton.mp fresh
    subst event
    cases memoryHere
    have accessEq : scalarParameterAccess p slot=access := Option.some.inj selected
    subst access
    exact (scalar_parameter_access_initial_facts p initial a b pre slot byte value physical).2

theorem fixed_entry_initial_reads
    (p : Params) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (thread : ThreadCoord (geometry p)) :
    StateInitialReads p initial (fixedEntry p thread) := by
  have descriptor : StateInitialReads p initial (descriptorEntry p thread) := by
    intro event operation access member memoryHere selected byte value physical
    simp [descriptorEntry,descriptorParameterResult,MachineState.initial,MachineState.advance,MachineState.write] at member
    subst event
    cases memoryHere
  exact scalar_parameter_result_initial_reads p initial a b pre thread _ .slices
    (scalar_parameter_result_initial_reads p initial a b pre thread _ .output descriptor)

theorem expect_initial_reads
    (p : Params) (initial : InitialMemory) (thread : ThreadCoord (geometry p)) (stage : Fin 2)
    (state : MachineState) (property : StateInitialReads p initial state) :
    StateInitialReads p initial (expectResult p thread stage state) := by
  intro event operation access member memoryHere selected byte value physical
  change event∈state.events++[_] at member
  rcases List.mem_append.mp member with old | fresh
  · exact property event operation access old memoryHere selected byte value physical
  · have same := List.mem_singleton.mp fresh
    subst event
    cases memoryHere

theorem prefill_entry_initial_reads
    (p : Params) (initial : InitialMemory) (thread : ThreadCoord (geometry p))
    (state : MachineState) (property : StateInitialReads p initial state) :
    StateInitialReads p initial (prefillEntry p thread state) := by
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

theorem transfer_initial_reads
    (p : Params) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (thread : ThreadCoord (geometry p)) (state next : MachineState) (spec : Tma2DInstruction)
    (slice : Fin p.slices.toNat) (stage role : Fin 2)
    (facts : TransferAccessFacts p initial thread state next spec slice stage role
      (fun element=>matrixCopyPayload p initial slice.val role element.val))
    (knownMap : state.memoryPointer (geometry p) thread spec.tensorMap=
      .ok (p.parameterWindow.base+BitVec.ofNat 64 (128*role.val)))
    (property : StateInitialReads p initial state) :
    StateInitialReads p initial next := by
  intro event operation access member memoryHere selected byte value physical
  rcases TransferAccessFacts.read_old_or_initial p initial a b pre thread state next spec slice stage role
    facts knownMap event member operation access memoryHere selected byte value physical with old | fresh
  · exact property event operation access old memoryHere selected byte value physical
  · exact fresh.2

#print axioms fixed_entry_initial_reads
#print axioms prefill_entry_initial_reads
#print axioms transfer_initial_reads
end HopperMatmulParam.Witness
