import Kernels.HopperMatmulParam.PrefixMemoryTransferProof
import Kernels.HopperMatmulParam.DescriptorRegisterProof
namespace HopperMatmulParam
open PTX.Model
set_option maxHeartbeats 6000000
set_option maxRecDepth 32768

theorem parameter_prefix_access (p : Params) (initial : InitialMemory)
    (access : MemoryAccess SymbolicByte) (device grid : Nat)
    (space : access.footprint.space=.kernelParam device grid) : PrefixAccess p initial access:=by
  right
  intro byte value written
  obtain ⟨address,atAddress,layout⟩:=written
  have contains : access.footprint.contains address:=by
    by_contra absent
    simp [MemoryAccess.atAddress,absent] at atAddress
  have addressSpace:=contains.1.trans space
  simp only [memory,addressSpace] at layout
  split at layout
  · cases layout
    exact ⟨by change (3:Nat)≠2;decide,by change (3:Nat)≠6;decide⟩
  · cases layout

theorem prefix_memory_scalar_parameter (p : Params) (initial : InitialMemory)
    (thread : ThreadCoord (geometry p)) (state : MachineState) (slot : ScalarParameter)
    (property : StatePrefixMemory p initial state) :
    StatePrefixMemory p initial (scalarParameterResult p thread state slot):=by
  intro event operation member memoryHere
  change event∈state.events++[_] at member
  rcases List.mem_append.mp member with old | fresh
  · exact property event operation old memoryHere
  · have equal:=List.mem_singleton.mp fresh
    subst event
    cases memoryHere
    refine ⟨by simp [MemoryOperation.wellFormed,MemoryAttributes.wellFormed],?_⟩
    intro access selected
    rcases selected with selected | selected
    · cases selected
      exact parameter_prefix_access p initial (scalarParameterAccess p slot) p.launch.device p.launch.grid rfl
    · cases selected

theorem fixed_entry_prefix_memory (p : Params) (initial : InitialMemory)
    (thread : ThreadCoord (geometry p)) : StatePrefixMemory p initial (fixedEntry p thread):=by
  apply prefix_memory_scalar_parameter p initial thread _ .slices
  apply prefix_memory_scalar_parameter p initial thread _ .output
  intro event operation member memoryHere
  change event∈[_] at member
  have equal:=List.mem_singleton.mp member
  subst event
  cases memoryHere

theorem prefix_memory_prefill_entry (p : Params) (initial : InitialMemory)
    (thread : ThreadCoord (geometry p)) (state : MachineState)
    (property : StatePrefixMemory p initial state) :
    StatePrefixMemory p initial (prefillEntry p thread state):=by
  intro event operation member memoryHere
  have old : event∈state.events:=by
    cases flag : producerFlag p thread <;>
      simp [prefillEntry,afterFirstBarrier,firstBarrierState,publishedInit,initialized,initResult,
        afterProducerGuard,afterProducerCompare,afterThreadIndex,flag,
        MachineState.emitKinds,MachineState.write,MachineState.advance] at member
    all_goals aesop (add simp Event.memory?)
  exact property event operation old memoryHere

theorem prefix_memory_expect (p : Params) (initial : InitialMemory)
    (thread : ThreadCoord (geometry p)) (stage : Fin 2) (state : MachineState)
    (property : StatePrefixMemory p initial state) : StatePrefixMemory p initial (expectResult p thread stage state):=by
  intro event operation member memoryHere
  have old : event∈state.events:=by
    simp [expectResult,MachineState.advance] at member
    aesop (add simp Event.memory?)
  exact property event operation old memoryHere

theorem PrefillData.prefix_memory {p : Params} {initial : InitialMemory}
    {thread : ThreadCoord (geometry p)} {oracle : Oracle} {entry final : MachineState}
    (data : PrefillData p initial thread oracle entry final)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (known : DescriptorRegisters p entry) (property : StatePrefixMemory p initial entry) :
    StatePrefixMemory p initial final:=by
  rcases data with ⟨flag,a0,b0,a1,da0,db0,da1,db1⟩ | ⟨flag,equal⟩
  · have a0Known:=DescriptorRegisters.of_registers known da0.registers
    have b0Known:=DescriptorRegisters.of_registers a0Known db0.registers
    have a1Known:=DescriptorRegisters.of_registers b0Known da1.registers
    have a0Safe:=da0.prefix_memory p initial a b pre thread oracle _ _ _ 0 rfl
      (initial_tma_descriptor_pointer p thread _ known 0 0)
      (prefix_memory_expect p initial thread 0 entry property)
    have b0Safe:=db0.prefix_memory p initial a b pre thread oracle _ _ _ 1 rfl
      (initial_tma_descriptor_pointer p thread _ a0Known 0 1) a0Safe
    have a1Safe:=da1.prefix_memory p initial a b pre thread oracle _ _ _ 0 rfl
      (initial_tma_descriptor_pointer p thread _ b0Known 1 0)
      (prefix_memory_expect p initial thread 1 b0 b0Safe)
    exact db1.prefix_memory p initial a b pre thread oracle _ _ _ 1 rfl
      (initial_tma_descriptor_pointer p thread _ a1Known 1 1) a1Safe
  · rw [equal];exact property

theorem prefix_memory_loop_ready (p : Params) (initial : InitialMemory)
    (thread : ThreadCoord (geometry p)) (state : MachineState)
    (property : StatePrefixMemory p initial state) : StatePrefixMemory p initial (loopReady p thread state):=by
  intro event operation member memoryHere
  have frame:=(loop_init_frame state 5 (by decide)).2.2.2.2
  have old : event∈state.events:=by
    simp [loopReady,MachineState.emitKinds,MachineState.advance,frame] at member
    aesop (add simp Event.memory?)
  exact property event operation old memoryHere

#print axioms parameter_prefix_access
#print axioms fixed_entry_prefix_memory
#print axioms PrefillData.prefix_memory
#print axioms prefix_memory_loop_ready
end HopperMatmulParam
