import Kernels.HopperMatmulParam.EventOwnershipLoopProof
import Kernels.HopperMatmulParam.GraphMemoryRegimeProof
namespace HopperMatmulParam
open PTX.Model
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768

theorem StoreTrace.event_ownership
    {p : Params} {initial : InitialMemory} {thread : ThreadCoord (geometry p)}
    {pointer : BitVec 64} {values : Fin 4 → ℝ} {entry final : MachineState} {count : Nat}
    (trace : StoreTrace p initial thread pointer values entry count final) :
    StateEventOwnership entry → StateEventOwnership final := by
  induction trace with
  | empty=>intro property;exact property
  | write tail bound access valid ih=>
    intro property event operation member memoryHere
    change event∈_++[_] at member
    rcases List.mem_append.mp member with old | fresh
    · exact ih property event operation old memoryHere
    · rw [List.mem_singleton.mp fresh] at memoryHere
      cases memoryHere
      rw [List.mem_singleton.mp fresh]
      rfl

theorem event_ownership_exit (p : Params) (thread : ThreadCoord (geometry p))
    (state : MachineState) (property : StateEventOwnership state) :
    StateEventOwnership (exitState p thread state) := by
  intro event operation member memoryHere
  have old : event∈state.events := by
    simp [exitState,MachineState.advance] at member
    aesop (add simp Event.memory?)
  exact property event operation old memoryHere

theorem RawExecutionSnapshot.event_ownership
    {p : Params} {initial : InitialMemory} {profile : MachineProfile}
    {thread : ThreadCoord (geometry p)} {O : Oracle} {steps : Nat}
    (snapshot : RawExecutionSnapshot p initial profile thread O steps)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b) :
    StateEventOwnership snapshot.output.final := by
  have address:=event_ownership_of_events_equal snapshot.loopFinal
    (outputPrefix (threadWord p thread) snapshot.entry.output snapshot.loopFinal 9)
    (output_frame (threadWord p thread) snapshot.entry.output snapshot.loopFinal 9 (by decide)).2.2.2.2
    (snapshot.loop_event_ownership a b pre)
  exact event_ownership_exit p thread snapshot.output.written (snapshot.output.trace.event_ownership address)

#print axioms RawExecutionSnapshot.event_ownership
end HopperMatmulParam
