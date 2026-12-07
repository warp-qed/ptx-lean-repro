import Kernels.HopperMatmulParam.WitnessCopyAnnotatedLoopProof
import Kernels.HopperMatmulParam.WitnessInitialReadInvariantProof
namespace HopperMatmulParam.Witness
open PTX.Model
set_option maxHeartbeats 8000000
set_option maxRecDepth 32768

def StateInitialOrSharedReads (p : Params) (initial : InitialMemory) (state : MachineState) : Prop :=
  ∀ event operation access,event∈state.events → event.memory?=some operation →
    operation.read=some access → ∀ byte value,
      access.atPhysical (memory p initial).layout byte value → initial byte=value ∨ byte.allocation=6

theorem initial_reads_initial_or_shared
    (p : Params) (initial : InitialMemory) (state : MachineState)
    (property : StateInitialReads p initial state) : StateInitialOrSharedReads p initial state := by
  intro event operation access member memoryHere selected byte value physical
  exact Or.inl (property event operation access member memoryHere selected byte value physical)

theorem initial_or_shared_of_events_equal
    (p : Params) (initial : InitialMemory) (first last : MachineState)
    (same : last.events=first.events) (property : StateInitialOrSharedReads p initial first) :
    StateInitialOrSharedReads p initial last := by
  rw [StateInitialOrSharedReads,same]
  exact property

theorem expect_initial_or_shared
    (p : Params) (initial : InitialMemory) (thread : ThreadCoord (geometry p)) (stage : Fin 2)
    (state : MachineState) (property : StateInitialOrSharedReads p initial state) :
    StateInitialOrSharedReads p initial (expectResult p thread stage state) := by
  intro event operation access member memoryHere selected byte value physical
  change event∈state.events++[_] at member
  rcases List.mem_append.mp member with old | fresh
  · exact property event operation access old memoryHere selected byte value physical
  · have same := List.mem_singleton.mp fresh
    subst event
    cases memoryHere

theorem poll_initial_or_shared
    (p : Params) (initial : InitialMemory) (thread : ThreadCoord (geometry p))
    (counter : BitVec 32) (success : Bool) (state : MachineState)
    (property : StateInitialOrSharedReads p initial state) :
    StateInitialOrSharedReads p initial (pollResult p thread counter success state) := by
  intro event operation access member memoryHere selected byte value physical
  cases success <;>
    simp [pollResult,waitResult,MachineState.advance,MachineState.write] at member <;>
    rcases member with old | rfl
  all_goals first
    | exact property event operation access old memoryHere selected byte value physical
    | cases memoryHere

theorem wait_trace_initial_or_shared
    {p : Params} {initial : InitialMemory} {thread : ThreadCoord (geometry p)} {O : Oracle}
    {counter : BitVec 32} {entry final : MachineState} {count : Nat}
    (trace : WaitTrace p thread O counter entry count final) :
    StateInitialOrSharedReads p initial entry → StateInitialOrSharedReads p initial final := by
  induction trace with
  | success state answer =>
    intro property
    exact poll_initial_or_shared p initial thread counter true state property
  | retry state count final answer tail ih =>
    intro property
    exact ih (poll_initial_or_shared p initial thread counter false state property)

theorem multiply_initial_or_shared
    (p : Params) (initial : InitialMemory) (thread : ThreadCoord (geometry p))
    (O : Oracle) (state next : MachineState) (data : MachineState.WgmmaData multiplySpec)
    (valid : data.Valid state next (geometry p) thread (memory p initial) O)
    (property : StateInitialOrSharedReads p initial state) :
    StateInitialOrSharedReads p initial next := by
  intro event operation access member memoryHere selected byte value physical
  rcases data.memory_access_shape state next (geometry p) thread (memory p initial) O valid
      event operation member memoryHere with old | ⟨well,readonly,shape⟩
  · exact property event operation access old memoryHere selected byte value physical
  · obtain ⟨space,size,aligned⟩ := shape access (Or.inl selected)
    exact Or.inr (shared_write_allocation p initial access _ space byte value physical)

theorem computed_controls_initial_or_shared
    (p : Params) (initial : InitialMemory) (thread : ThreadCoord (geometry p))
    (issued : MachineState) (property : StateInitialOrSharedReads p initial issued) :
    StateInitialOrSharedReads p initial (computedState p thread issued) := by
  intro event operation access member memoryHere selected byte value physical
  simp [computedState,afterMultiplyBarrier,afterWaitGroup,afterCommit,
    MachineState.emitKinds,MachineState.advance] at member
  rcases member with old | rfl | rfl | rfl | rfl | rfl | rfl
  · exact property event operation access old memoryHere selected byte value physical
  all_goals cases memoryHere

theorem compute_initial_or_shared
    {p : Params} {initial : InitialMemory} {thread : ThreadCoord (geometry p)} {O : Oracle}
    {counter : BitVec 32} {entry : MachineState}
    (snapshot : ComputeSnapshot p initial thread O counter entry)
    (property : StateInitialOrSharedReads p initial entry) :
    StateInitialOrSharedReads p initial snapshot.final := by
  have staged := initial_or_shared_of_events_equal p initial entry (stagePrefix counter entry 8)
    (stage_frame counter entry 8 (by decide)).2.2.2.2 property
  have waited := wait_trace_initial_or_shared snapshot.trace staged
  have inputs := initial_or_shared_of_events_equal p initial snapshot.waited (descriptorPrefix counter snapshot.waited 5)
    (descriptor_frame counter snapshot.waited 5 (by decide)).2.2.2.2 waited
  exact computed_controls_initial_or_shared p initial thread snapshot.issued
    (multiply_initial_or_shared p initial thread O _ _ snapshot.data snapshot.valid inputs)

theorem transfer_initial_or_shared
    (p : Params) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (thread : ThreadCoord (geometry p)) (state next : MachineState) (spec : Tma2DInstruction)
    (slice : Fin p.slices.toNat) (stage role : Fin 2)
    (facts : TransferAccessFacts p initial thread state next spec slice stage role
      (fun element=>matrixCopyPayload p initial slice.val role element.val))
    (knownMap : state.memoryPointer (geometry p) thread spec.tensorMap=
      .ok (p.parameterWindow.base+BitVec.ofNat 64 (128*role.val)))
    (property : StateInitialOrSharedReads p initial state) :
    StateInitialOrSharedReads p initial next := by
  intro event operation access member memoryHere selected byte value physical
  rcases TransferAccessFacts.read_old_or_initial p initial a b pre thread state next spec slice stage role
    facts knownMap event member operation access memoryHere selected byte value physical with old | fresh
  · exact property event operation access old memoryHere selected byte value physical
  · exact Or.inl fresh.2

#print axioms compute_initial_or_shared
#print axioms transfer_initial_or_shared
end HopperMatmulParam.Witness
