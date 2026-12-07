import Kernels.HopperMatmulParam.EntryTensorMapsBaseProof
import Kernels.HopperMatmulParam.DescriptorRegisterProof
namespace HopperMatmulParam
open PTX.Model
set_option maxHeartbeats 6000000
set_option maxRecDepth 32768

theorem entry_maps_scalar_parameter (p : Params) (initial : InitialMemory)
    (thread : ThreadCoord (geometry p)) (state : MachineState) (slot : ScalarParameter)
    (property : StateEntryTensorMaps p initial state) :
    StateEntryTensorMaps p initial (scalarParameterResult p thread state slot) := by
  intro event operation member memoryHere proxy profile
  change event∈state.events++[_] at member
  rcases List.mem_append.mp member with old | fresh
  · exact property event operation old memoryHere proxy profile
  · have equal:=List.mem_singleton.mp fresh
    subst event
    cases memoryHere
    cases proxy

theorem fixed_entry_entry_maps (p : Params) (initial : InitialMemory)
    (thread : ThreadCoord (geometry p)) : StateEntryTensorMaps p initial (fixedEntry p thread) := by
  apply entry_maps_scalar_parameter p initial thread _ .slices
  apply entry_maps_scalar_parameter p initial thread _ .output
  intro event operation member memoryHere
  change event∈[_] at member
  have equal:=List.mem_singleton.mp member
  subst event
  cases memoryHere

theorem entry_maps_prefill_entry (p : Params) (initial : InitialMemory)
    (thread : ThreadCoord (geometry p)) (state : MachineState)
    (property : StateEntryTensorMaps p initial state) :
    StateEntryTensorMaps p initial (prefillEntry p thread state) := by
  intro event operation member memoryHere proxy profile
  have old : event∈state.events := by
    cases flag : producerFlag p thread <;>
      simp [prefillEntry,afterFirstBarrier,firstBarrierState,publishedInit,initialized,initResult,
        afterProducerGuard,afterProducerCompare,afterThreadIndex,flag,
        MachineState.emitKinds,MachineState.write,MachineState.advance] at member
    all_goals aesop (add simp Event.memory?)
  exact property event operation old memoryHere proxy profile

theorem entry_maps_expect (p : Params) (initial : InitialMemory)
    (thread : ThreadCoord (geometry p)) (stage : Fin 2) (state : MachineState)
    (property : StateEntryTensorMaps p initial state) :
    StateEntryTensorMaps p initial (expectResult p thread stage state) := by
  intro event operation member memoryHere proxy profile
  have old : event∈state.events := by
    simp [expectResult,MachineState.advance] at member
    aesop (add simp Event.memory?)
  exact property event operation old memoryHere proxy profile

theorem PrefillData.entry_maps {p : Params} {initial : InitialMemory}
    {thread : ThreadCoord (geometry p)} {oracle : Oracle} {entry final : MachineState}
    (data : PrefillData p initial thread oracle entry final)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (known : DescriptorRegisters p entry) (property : StateEntryTensorMaps p initial entry) :
    StateEntryTensorMaps p initial final := by
  rcases data with ⟨flag,a0,b0,a1,da0,db0,da1,db1⟩ | ⟨flag,equal⟩
  · have a0Known:=DescriptorRegisters.of_registers known da0.registers
    have b0Known:=DescriptorRegisters.of_registers a0Known db0.registers
    have a1Known:=DescriptorRegisters.of_registers b0Known da1.registers
    have a0Safe:=da0.entry_maps p initial a b pre thread oracle _ _ _ 0
      (initial_tma_descriptor_pointer p thread _ known 0 0)
      (entry_maps_expect p initial thread 0 entry property)
    have b0Safe:=db0.entry_maps p initial a b pre thread oracle _ _ _ 1
      (initial_tma_descriptor_pointer p thread _ a0Known 0 1) a0Safe
    have a1Safe:=da1.entry_maps p initial a b pre thread oracle _ _ _ 0
      (initial_tma_descriptor_pointer p thread _ b0Known 1 0)
      (entry_maps_expect p initial thread 1 b0 b0Safe)
    exact db1.entry_maps p initial a b pre thread oracle _ _ _ 1
      (initial_tma_descriptor_pointer p thread _ a1Known 1 1) a1Safe
  · rw [equal];exact property

theorem entry_maps_loop_ready (p : Params) (initial : InitialMemory)
    (thread : ThreadCoord (geometry p)) (state : MachineState)
    (property : StateEntryTensorMaps p initial state) :
    StateEntryTensorMaps p initial (loopReady p thread state) := by
  intro event operation member memoryHere proxy profile
  have frame:=(loop_init_frame state 5 (by decide)).2.2.2.2
  have old : event∈state.events := by
    simp [loopReady,MachineState.emitKinds,MachineState.advance,frame] at member
    aesop (add simp Event.memory?)
  exact property event operation old memoryHere proxy profile

#print axioms fixed_entry_entry_maps
#print axioms PrefillData.entry_maps
end HopperMatmulParam
