import Kernels.HopperMatmulParam.RawExecutionProof
import Common.Proof.Execution.Collectives.AsyncOperandOwnershipRules
namespace HopperMatmulParam
open PTX.Model
set_option maxHeartbeats 6000000
set_option maxRecDepth 32768

def StateEventOwnership (state : MachineState) : Prop :=
  ∀ event operation,event∈state.events → event.memory?=some operation →
    operation.issuer=event.origin.participant

theorem event_ownership_of_events_equal (first last : MachineState)
    (equal : last.events=first.events) (property : StateEventOwnership first) :
    StateEventOwnership last := by
  simpa only [StateEventOwnership,equal] using property

theorem event_ownership_after_tma (p : Params) (initial : InitialMemory)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (spec : Tma2DInstruction)
    (state next : MachineState) (property : StateEventOwnership state)
    (success : state.evalTma2D (geometry p) thread (memory p initial) O spec=.ok next) :
    StateEventOwnership next := by
  obtain ⟨map,barrier,descriptor,effects,query,x,y,destination,firstDataQuery,
    mapRead,descriptorRead,data,events,queries⟩:=
    MachineState.evalTma2D_event_provenance state next (geometry p) thread (memory p initial) O spec success
  obtain ⟨raw,access,pointer,read,descriptorEq⟩:=
    MachineState.tensorMapRead_event_provenance state (geometry p) thread (memory p initial)
      spec map descriptor descriptorRead
  intro event operation member memoryHere
  rw [events] at member
  rcases List.mem_append.mp member with old | fresh
  · exact property event operation old memoryHere
  · simp only [tma2DEvents,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at fresh
    rcases fresh with ((issue | descriptorIssue | descriptorHere) | effect) | completion
    · subst event;cases memoryHere
    · subst event;cases memoryHere
    · subst event
      rw [descriptorEq] at memoryHere
      cases memoryHere
      rw [descriptorEq]
      rfl
    · exact MachineState.tma2DElements_ownership state (geometry p) thread (memory p initial) O
        spec map _ _ _ query effects data event effect operation memoryHere
    · subst event;cases memoryHere

theorem event_ownership_after_multiply (p : Params) (initial : InitialMemory)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (state next : MachineState)
    (data : MachineState.WgmmaData multiplySpec) (property : StateEventOwnership state)
    (valid : data.Valid state next (geometry p) thread (memory p initial) O) :
    StateEventOwnership next := by
  intro event operation member memoryHere
  rw [valid.nextState,data.emitted_events] at member
  simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with ((old | op | issue) | aRead) | bRead
  · exact property event operation old memoryHere
  · subst event;cases memoryHere
  · subst event;cases memoryHere
  · exact MachineState.readWgmmaA_ownership state (geometry p) thread (memory p initial) O
      multiplySpec data.a valid.aInputs event aRead operation memoryHere
  · obtain ⟨i,inRange,rfl⟩:=List.mem_map.mp bRead
    cases memoryHere
    rfl

#print axioms event_ownership_after_tma
#print axioms event_ownership_after_multiply
end HopperMatmulParam
