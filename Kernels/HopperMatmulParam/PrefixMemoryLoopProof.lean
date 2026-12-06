import Kernels.HopperMatmulParam.PrefixMemoryEntryProof
import Kernels.HopperMatmulParam.MapRegisterFrameProof
import Kernels.HopperMatmulParam.RawExecutionProof
namespace HopperMatmulParam
open PTX.Model
set_option maxHeartbeats 6000000
set_option maxRecDepth 32768

theorem prefix_memory_poll (p : Params) (initial : InitialMemory)
    (thread : ThreadCoord (geometry p)) (counter : BitVec 32) (success : Bool) (state : MachineState)
    (property : StatePrefixMemory p initial state) :
    StatePrefixMemory p initial (pollResult p thread counter success state):=by
  intro event operation member memoryHere
  have old : event∈state.events:=by
    cases success <;> simp [pollResult,waitResult,MachineState.advance,MachineState.write] at member
    all_goals aesop (add simp Event.memory?)
  exact property event operation old memoryHere

theorem WaitTrace.prefix_memory {p : Params} {initial : InitialMemory}
    {thread : ThreadCoord (geometry p)} {oracle : Oracle} {counter : BitVec 32}
    {entry final : MachineState} {count : Nat} (trace : WaitTrace p thread oracle counter entry count final) :
    StatePrefixMemory p initial entry → StatePrefixMemory p initial final:=by
  induction trace with
  | success state answer=>intro property;exact prefix_memory_poll p initial thread counter true state property
  | retry state count final answer tail ih=>
    intro property
    exact ih (prefix_memory_poll p initial thread counter false state property)

theorem prefix_memory_computed_controls (p : Params) (initial : InitialMemory)
    (thread : ThreadCoord (geometry p)) (issued : MachineState)
    (property : StatePrefixMemory p initial issued) : StatePrefixMemory p initial (computedState p thread issued):=by
  intro event operation member memoryHere
  have old : event∈issued.events:=by
    simp [computedState,afterMultiplyBarrier,afterWaitGroup,afterCommit,
      MachineState.emitKinds,MachineState.advance] at member
    aesop (add simp Event.memory?)
  exact property event operation old memoryHere

theorem ComputeSnapshot.prefix_memory {p : Params} {initial : InitialMemory}
    {thread : ThreadCoord (geometry p)} {oracle : Oracle} {counter : BitVec 32} {entry : MachineState}
    (snapshot : ComputeSnapshot p initial thread oracle counter entry)
    (property : StatePrefixMemory p initial entry) : StatePrefixMemory p initial snapshot.final:=by
  have stage:=prefix_memory_of_events_equal p initial entry (stagePrefix counter entry 8)
    (stage_frame counter entry 8 (by decide)).2.2.2.2 property
  have waited:=snapshot.trace.prefix_memory stage
  have input:=prefix_memory_of_events_equal p initial snapshot.waited (descriptorPrefix counter snapshot.waited 5)
    (descriptor_frame counter snapshot.waited 5 (by decide)).2.2.2.2 waited
  have issued:=prefix_memory_after_multiply p initial thread oracle _ _ snapshot.data snapshot.valid input
  exact prefix_memory_computed_controls p initial thread snapshot.issued issued

theorem prefix_memory_refill_dispatch (p : Params) (initial : InitialMemory)
    (counter tripCount : BitVec 32) (producer : Bool) (state : MachineState)
    (property : StatePrefixMemory p initial state) :
    StatePrefixMemory p initial (refillDispatch counter tripCount producer state):=by
  apply prefix_memory_of_events_equal p initial state _ _ property
  cases flag : refillFlag counter tripCount <;> cases producer <;>
    simp [refillDispatch,refillCoordinate,refillProducerBranch,refillRangeBranch,refillCompare,
      refillAdd,flag,MachineState.write,MachineState.advance]

theorem RefillData.prefix_memory {p : Params} {initial : InitialMemory}
    {thread : ThreadCoord (geometry p)} {oracle : Oracle} {counter tripCount : BitVec 32}
    {producer : Bool} {entry final : MachineState}
    (data : RefillData p initial thread oracle counter tripCount producer entry final)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (known : DescriptorRegisters p entry) (property : StatePrefixMemory p initial entry) :
    StatePrefixMemory p initial final:=by
  have dispatched:=prefix_memory_refill_dispatch p initial counter tripCount producer entry property
  have dispatchKnown : DescriptorRegisters p (refillDispatch counter tripCount producer entry):=by
    intro role
    exact (refill_dispatch_register_frame counter tripCount producer entry (20+role.val)
      (by change 20+role.val≠2;omega) (by change 20+role.val≠9;omega)
      (by change 20+role.val≠10;omega)).trans (known role)
  rcases data with ⟨active,first,second,firstEq,da,db⟩ | ⟨inactive,finalEq⟩
  · have firstKnown : DescriptorRegisters p first:=by
      rw [firstEq];exact dispatchKnown
    have firstSafe : StatePrefixMemory p initial first:=by
      rw [firstEq];exact prefix_memory_expect p initial thread (stageIndex counter) _ dispatched
    have secondKnown:=DescriptorRegisters.of_registers firstKnown da.registers
    have secondSafe:=da.prefix_memory p initial a b pre thread oracle _ _ _ 0 rfl
      (refill_tma_descriptor_pointer p thread _ firstKnown 0) firstSafe
    exact db.prefix_memory p initial a b pre thread oracle _ _ _ 1 rfl
      (refill_tma_descriptor_pointer p thread _ secondKnown 1) secondSafe
  · rw [finalEq];exact dispatched

theorem IterationSnapshot.prefix_memory {p : Params} {initial : InitialMemory} {profile : MachineProfile}
    {thread : ThreadCoord (geometry p)} {oracle : Oracle} {index : Nat}
    {counter tripCount : BitVec 32} {producer : Bool} {entry : MachineState}
    (snapshot : IterationSnapshot p initial profile thread oracle index counter tripCount producer entry)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (known : DescriptorRegisters p entry) (property : StatePrefixMemory p initial entry) :
    DescriptorRegisters p snapshot.final ∧ StatePrefixMemory p initial snapshot.final:=by
  have computedKnown : DescriptorRegisters p snapshot.computed.final:=by
    intro role;exact (snapshot.computed.map_register role).trans (known role)
  have refilled:=snapshot.refillData.prefix_memory a b pre computedKnown (snapshot.computed.prefix_memory property)
  constructor
  · intro role;exact (snapshot.map_register role).trans (known role)
  · apply prefix_memory_of_events_equal p initial snapshot.refilled _ _ refilled
    cases flag : loopFlag counter tripCount <;>
      simp [IterationSnapshot.final,loopBackedge,loopCompare,loopIncrement,flag,
        MachineState.advance,MachineState.write]

theorem LoopTrace.prefix_memory {p : Params} {initial : InitialMemory} {profile : MachineProfile}
    {thread : ThreadCoord (geometry p)} {oracle : Oracle} {tripCount : BitVec 32} {producer : Bool}
    {index count : Nat} {counter : BitVec 32} {entry final : MachineState}
    (trace : LoopTrace p initial profile thread oracle tripCount producer index counter entry count final)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b) :
    DescriptorRegisters p entry → StatePrefixMemory p initial entry →
      DescriptorRegisters p final ∧ StatePrefixMemory p initial final:=by
  induction trace with
  | finish snapshot exit=>intro known property;exact snapshot.prefix_memory a b pre known property
  | advance snapshot again tail ih=>
    intro known property
    have next:=snapshot.prefix_memory a b pre known property
    exact ih next.1 next.2

theorem RawExecutionSnapshot.loop_prefix_memory {p : Params} {initial : InitialMemory} {profile : MachineProfile}
    {thread : ThreadCoord (geometry p)} {oracle : Oracle} {steps : Nat}
    (snapshot : RawExecutionSnapshot p initial profile thread oracle steps)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b) :
    StatePrefixMemory p initial snapshot.loopFinal:=by
  have fixed:=actual_fixed_entry p profile initial a b pre thread oracle
  change runState p profile initial thread oracle 4=fixedEntry p thread at fixed
  have entryKnown : DescriptorRegisters p
      (prefillEntry p thread (runState p profile initial thread oracle 4)):=by
    rw [fixed];exact prefill_entry_descriptor_registers p thread
  have parameters : StatePrefixMemory p initial (runState p profile initial thread oracle 4):=by
    rw [fixed];exact fixed_entry_prefix_memory p initial thread
  have entered:=prefix_memory_prefill_entry p initial thread _ parameters
  have prefilled:=snapshot.entry.prefillData.prefix_memory a b pre entryKnown entered
  have ready:=prefix_memory_loop_ready p initial thread _ prefilled
  have prefillKnown:=snapshot.entry.prefillData.descriptor_registers entryKnown
  have readyKnown : DescriptorRegisters p snapshot.entry.ready:=by
    intro role
    have input : 20+role.val=4 ∨ 20+role.val=20 ∨ 20+role.val=21 ∨ 20+role.val=22:=by
      fin_cases role <;> simp
    exact (loop_ready_preserves_input p thread snapshot.entry.prefill (20+role.val) input).trans (prefillKnown role)
  exact (snapshot.loopTrace.prefix_memory a b pre readyKnown ready).2

#print axioms ComputeSnapshot.prefix_memory
#print axioms RefillData.prefix_memory
#print axioms IterationSnapshot.prefix_memory
#print axioms LoopTrace.prefix_memory
#print axioms RawExecutionSnapshot.loop_prefix_memory
end HopperMatmulParam
