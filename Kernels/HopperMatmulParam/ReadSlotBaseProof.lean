import Kernels.HopperMatmulParam.SharedWriteBaseProof
import Common.Proof.Execution.Collectives.WgmmaReadSlotRules
namespace HopperMatmulParam
open PTX.Model
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768

/-- Exhaustive source read-origin cases: ordinary entry loads, descriptor
agent 1, ordinary TMA global inputs, or one of the nine WGMMA input slots. -/
def ReadSlotKind (event : Event SymbolicByte) (access : MemoryAccess SymbolicByte) : Prop :=
  event.origin.asyncIdentity?.isNone ∨
  (∃ issuer instruction slot,event.origin=.asynchronous issuer instruction 1 slot) ∨
  (∃ device,access.footprint.space=.global device) ∨
  (∃ issuer instruction slot,slot < 9 ∧ event.origin=.asynchronous issuer instruction 0 slot)

def StateReadSlots (state : MachineState) : Prop :=
  ∀ event operation access,event∈state.events → event.memory?=some operation →
    operation.read=some access → ReadSlotKind event access

theorem read_slots_of_events_equal (first last : MachineState) (equal : last.events=first.events)
    (property : StateReadSlots first) : StateReadSlots last := by
  simpa only [StateReadSlots,equal] using property

theorem read_slots_after_tma (p : Params) (initial : InitialMemory)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (spec : Tma2DInstruction)
    (state next : MachineState) (property : StateReadSlots state)
    (success : state.evalTma2D (geometry p) thread (memory p initial) O spec=.ok next) :
    StateReadSlots next := by
  obtain ⟨map,x,y,destination,barrier,descriptor,effects,query,firstDataQuery,
    mapRead,xRead,yRead,destinationRead,barrierRead,descriptorRead,data,events,queries⟩:=
    MachineState.evalTma2D_inputs_and_data_provenance state next (geometry p) thread (memory p initial) O spec success
  obtain ⟨raw,descriptorAccess,pointer,descriptorValue,descriptorEq⟩:=
    MachineState.tensorMapRead_event_provenance state (geometry p) thread (memory p initial)
      spec map descriptor descriptorRead
  intro event operation access member memoryHere selected
  rw [events] at member
  rcases List.mem_append.mp member with old | fresh
  · exact property event operation access old memoryHere selected
  · simp only [tma2DEvents,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at fresh
    rcases fresh with ((issue | descriptorIssue | descriptorHere) | effect) | completion
    · subst event;cases memoryHere
    · subst event;cases memoryHere
    · subst event
      rw [descriptorEq]
      exact Or.inr (Or.inl ⟨_,_,_,rfl⟩)
    · obtain ⟨element,payload,bound,size,form⟩:=MachineState.tma2DElements_memory_form
        state (geometry p) thread (memory p initial) O spec map x.toInt y.toInt destination query effects
          event operation data effect memoryHere
      rcases form with ⟨source,actual,made,rfl⟩ | ⟨actual,made,rfl⟩
      · cases selected
        obtain ⟨address,resolved,spaceEq,rest⟩:=MachineState.makeMemoryAccess_sound
          (memory p initial) ((geometry p).threadId thread) .global source payload payload.size access made
        have projected:=congrArg (Option.map ByteAddress.space) resolved
        change some (MemorySpace.global p.launch.device)=some address.space at projected
        exact Or.inr (Or.inr (Or.inl ⟨p.launch.device,spaceEq.trans (Option.some.inj projected).symm⟩))
      · cases selected
    · subst event;cases memoryHere

theorem read_slots_after_multiply (p : Params) (initial : InitialMemory)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (state next : MachineState)
    (data : MachineState.WgmmaData multiplySpec) (property : StateReadSlots state)
    (valid : data.Valid state next (geometry p) thread (memory p initial) O) :
    StateReadSlots next := by
  intro event operation access member memoryHere selected
  rw [valid.nextState,data.emitted_events] at member
  simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with ((old | op | issue) | aRead) | bRead
  · exact property event operation access old memoryHere selected
  · subst event;cases memoryHere
  · subst event;cases memoryHere
  · obtain ⟨slot,bound,origin⟩:=MachineState.readWgmmaA_slot_bound state (geometry p) thread
      (memory p initial) O multiplySpec data.a valid.aInputs event aRead
    exact Or.inr (Or.inr (Or.inr ⟨_,_,slot,by omega,origin⟩))
  · obtain ⟨i,inRange,rfl⟩:=List.mem_map.mp bRead
    refine Or.inr (Or.inr (Or.inr ⟨_,_,8+i.val,?_,rfl⟩))
    have bound:=i.isLt
    change i.val < 1 at bound
    omega

#print axioms read_slots_after_tma
#print axioms read_slots_after_multiply
end HopperMatmulParam
