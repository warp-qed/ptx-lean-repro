import Kernels.HopperMatmulParam.CopyWriteLoopProof
namespace HopperMatmulParam
open PTX.Model
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768

def StateSharedCopyWrites (state : MachineState) : Prop :=
  ∀ event operation access,event∈state.events → event.memory?=some operation →
    operation.write=some access → SharedWriteSpace access.footprint.space →
      CopyWriteSource (bulkIssueEvents state.events) event

theorem StoreTrace.shared_copy_writes
    {p : Params} {initial : InitialMemory} {thread : ThreadCoord (geometry p)}
    {pointer : BitVec 64} {values : Fin 4 → ℝ} {entry final : MachineState} {count : Nat}
    (trace : StoreTrace p initial thread pointer values entry count final)
    (property : StateSharedCopyWrites entry) : StateSharedCopyWrites final := by
  induction trace with
  | empty=>exact property
  | @write count state tail bound output valid ih=>
    intro event operation access member memoryHere write shared
    change event∈state.events++[_] at member
    rcases List.mem_append.mp member with old | fresh
    · have source:=ih event operation access old memoryHere write shared
      have projection : bulkIssueEvents (RealMemory.writeResult (geometry p) thread state output).events=
          bulkIssueEvents state.events := by
        simp [RealMemory.writeResult,MachineState.emitMemory,MachineState.advance,
          bulkIssueEvents,Event.bulkIssueOnly?]
      simpa only [projection] using source
    · have equal:=List.mem_singleton.mp fresh
      subst event
      cases memoryHere
      cases write
      obtain ⟨address,resolved,spaceEq,rest⟩:=MachineState.makeMemoryAccess_sound
        (memory p initial) ((geometry p).threadId thread) .global _ _ 4 output valid
      have projected:=congrArg (Option.map ByteAddress.space) resolved
      change some (MemorySpace.global p.launch.device)=some address.space at projected
      rw [spaceEq,←Option.some.inj projected] at shared
      cases shared

theorem shared_copy_writes_exit (p : Params) (thread : ThreadCoord (geometry p))
    (state : MachineState) (property : StateSharedCopyWrites state) :
    StateSharedCopyWrites (exitState p thread state) := by
  intro event operation access member memoryHere write shared
  have old : event∈state.events := by
    simp [exitState,MachineState.advance] at member
    aesop (add simp Event.memory?)
  simpa only [exit_bulk_issue_projection] using
    property event operation access old memoryHere write shared

/-- Only the prefix's actual bulk writes can be shared writes after the four
output stores and ret. The output segment contributes no shared-memory write. -/
theorem RawExecutionSnapshot.shared_copy_writes
    {p : Params} {initial : InitialMemory} {profile : MachineProfile}
    {thread : ThreadCoord (geometry p)} {O : Oracle} {steps : Nat}
    (snapshot : RawExecutionSnapshot p initial profile thread O steps)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b) :
    StateSharedCopyWrites snapshot.output.final := by
  have addressProperty:=copy_writes_of_events_equal snapshot.loopFinal
    (outputPrefix (threadWord p thread) snapshot.entry.output snapshot.loopFinal 9)
    (output_frame (threadWord p thread) snapshot.entry.output snapshot.loopFinal 9 (by decide)).2.2.2.2
    (snapshot.loop_copy_writes a b pre)
  have sharedProperty : StateSharedCopyWrites
      (outputPrefix (threadWord p thread) snapshot.entry.output snapshot.loopFinal 9) := by
    intro event operation access member memoryHere write shared
    exact addressProperty event operation access member memoryHere write
  exact shared_copy_writes_exit p thread snapshot.output.written
    (snapshot.output.trace.shared_copy_writes sharedProperty)

#print axioms StoreTrace.shared_copy_writes
#print axioms RawExecutionSnapshot.shared_copy_writes
end HopperMatmulParam
