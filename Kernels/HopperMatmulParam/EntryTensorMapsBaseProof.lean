import Common.PTX.Composition.SequentialEntryProtocol
import Common.Proof.Relations.TensorMapProxyRules
import Kernels.HopperMatmulParam.PrefixMemoryTransferProof

namespace HopperMatmulParam
open PTX.Model
set_option maxHeartbeats 6000000
set_option maxRecDepth 32768

/-- This source proof invariant classifies actual descriptor operations.
It is not a new input assumption or a memory-consistency condition. -/
def StateEntryTensorMaps (p : Params) (initial : InitialMemory) (state : MachineState) : Prop :=
  ∀ event operation,event∈state.events → event.memory?=some operation →
    operation.attributes.proxy=.tensormap →
    ∀ profile,(kernel p profile initial).EntryTensorMapOperation operation

theorem entry_maps_of_events_equal (p : Params) (initial : InitialMemory)
    (first last : MachineState) (equal : last.events=first.events)
    (property : StateEntryTensorMaps p initial first) : StateEntryTensorMaps p initial last := by
  simpa only [StateEntryTensorMaps,equal] using property

theorem fixed_descriptor_operation (p : Params) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (profile : MachineProfile) (thread : ThreadCoord (geometry p)) (role : Fin 2)
    (access : MemoryAccess SymbolicByte)
    (made : MachineState.makeMemoryAccess (memory p initial) ((geometry p).threadId thread) .generic
      (p.parameterWindow.base+BitVec.ofNat 64 (128*role.val))
      ⟨128,by decide,fun i=>.tensorMapFragment (inputMap p role) i⟩ 64=.ok access) :
    (kernel p profile initial).EntryTensorMapOperation
      ⟨.gpuThread ((geometry p).threadId thread),.load,⟨.weak,none,.tensormap⟩,some access,none⟩ := by
  have bound : 128*role.val<p.parameterWindow.size := by
    have cap:=pre.parameterCapacity
    have roleBound:=role.isLt
    omega
  refine ⟨thread,p.parameterWindow.base+BitVec.ofNat 64 (128*role.val),
    ⟨.kernelParam p.launch.device p.launch.grid,BitVec.ofNat 64 (128*role.val)⟩,
    inputMap p role,⟨128,by decide,fun i=>.tensorMapFragment (inputMap p role) i⟩,
    access,rfl,parameter_alias_at p initial a b pre thread _ bound,?_,made,rfl⟩
  fin_cases role
  · exact parameter_mapA p initial a b pre
  · exact parameter_mapB p initial a b pre

theorem TmaTransfer.entry_maps (p : Params) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (thread : ThreadCoord (geometry p)) (oracle : Oracle) (spec : Tma2DInstruction)
    (state next : MachineState) (transfer : TmaTransfer p initial thread oracle spec state next)
    (role : Fin 2)
    (pointer : state.memoryPointer (geometry p) thread spec.tensorMap=
      .ok (p.parameterWindow.base+BitVec.ofNat 64 (128*role.val)))
    (property : StateEntryTensorMaps p initial state) : StateEntryTensorMaps p initial next := by
  obtain ⟨x,y,destination,barrier,descriptor,effects,query,hx,hy,hd,hb,descriptorRead,elements,events,queries⟩:=
    transfer.fixed_descriptor_data p initial a b pre thread oracle spec state next role pointer
  obtain ⟨raw,descriptorAccess,readPointer,made,descriptorEq⟩:=
    MachineState.tensorMapRead_event_provenance state (geometry p) thread (memory p initial)
      spec (inputMap p role) descriptor descriptorRead
  have rawEq:=Except.ok.inj (readPointer.symm.trans pointer)
  subst raw
  intro event operation member memoryHere proxy profile
  rw [events] at member
  rcases List.mem_append.mp member with old | fresh
  · exact property event operation old memoryHere proxy profile
  · simp only [tma2DEvents,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at fresh
    rcases fresh with ((issue | descriptorIssue | descriptorHere) | effect) | completion
    · subst event;cases memoryHere
    · subst event;cases memoryHere
    · subst event
      rw [descriptorEq] at memoryHere
      cases memoryHere
      exact fixed_descriptor_operation p initial a b pre profile thread role descriptorAccess made
    · have actual:=MachineState.tma2DElements_memory_proxy state (geometry p) thread
        (memory p initial) oracle spec (inputMap p role) x.toInt y.toInt destination query effects
        elements event operation effect memoryHere
      rw [actual] at proxy
      cases proxy
    · subst event;cases memoryHere

theorem entry_maps_after_multiply (p : Params) (initial : InitialMemory)
    (thread : ThreadCoord (geometry p)) (oracle : Oracle) (state next : MachineState)
    (data : MachineState.WgmmaData multiplySpec)
    (valid : data.Valid state next (geometry p) thread (memory p initial) oracle)
    (property : StateEntryTensorMaps p initial state) : StateEntryTensorMaps p initial next := by
  intro event operation member memoryHere proxy profile
  exact property event operation
    (data.tensormap_in_previous state next (geometry p) thread (memory p initial) oracle
      valid event operation member memoryHere proxy) memoryHere proxy profile

#print axioms fixed_descriptor_operation
#print axioms TmaTransfer.entry_maps
#print axioms entry_maps_after_multiply
end HopperMatmulParam
