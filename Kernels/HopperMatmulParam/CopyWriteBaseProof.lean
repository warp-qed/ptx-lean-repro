import Kernels.HopperMatmulParam.BulkIssueProjectionLoopProof
import Kernels.HopperMatmulParam.SharedWriteBaseProof
import Common.Proof.Execution.Collectives.TmaAsyncIdentityRules
import Common.Proof.Execution.Collectives.TmaWriteSlotRules
namespace HopperMatmulParam
open PTX.Model
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768

/-- A real companion bulk issue in the state's emitted inventory, linked to
this write by the actual async identity. No synthetic issue is accepted. -/
def CopyWriteSource (issues : List (Event SymbolicByte)) (event : Event SymbolicByte) : Prop :=
  ∃ (point : ProgramPoint) (record : AsyncIssueRecord) (address : ByteAddress) (bytes : Nat),
    IssueIn issues point record ∧ record.completion=.mbarrier address bytes ∧
    event.origin.asyncIdentity?=some record.identity ∧
    ∀ (operation : MemoryOperation SymbolicByte) (access : MemoryAccess SymbolicByte),
      event.memory?=some operation → operation.write=some access →
      operation.attributes.proxy=.async ∧ ∃ element,
        event.origin=.asynchronous record.identity.issuer record.identity.instruction
          record.identity.agent (2*element+2) ∧ (element+1)*access.footprint.size ≤ bytes

def StateCopyWrites (state : MachineState) : Prop :=
  ∀ event operation access,event∈state.events → event.memory?=some operation →
    operation.write=some access → CopyWriteSource (bulkIssueEvents state.events) event

theorem CopyWriteSource.mono {first last : List (Event SymbolicByte)} {event : Event SymbolicByte}
    (source : CopyWriteSource first event) (included : first⊆last) :
    CopyWriteSource last event := by
  obtain ⟨point,record,address,bytes,issue,completion,identity,slots⟩:=source
  exact ⟨point,record,address,bytes,included issue,completion,identity,slots⟩

theorem copy_writes_of_events_equal (first last : MachineState)
    (equal : last.events=first.events) (property : StateCopyWrites first) : StateCopyWrites last := by
  simpa only [StateCopyWrites,equal] using property

theorem copy_writes_after_tma (p : Params) (initial : InitialMemory)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (spec : Tma2DInstruction)
    (state next : MachineState) (property : StateCopyWrites state)
    (success : state.evalTma2D (geometry p) thread (memory p initial) O spec=.ok next) :
    StateCopyWrites next := by
  obtain ⟨map,x,y,destination,barrier,descriptor,effects,query,firstDataQuery,
    mapRead,xRead,yRead,destinationRead,barrierRead,descriptorRead,data,events,queries⟩:=
    MachineState.evalTma2D_inputs_and_data_provenance state next (geometry p) thread (memory p initial) O spec success
  obtain ⟨raw,descriptorAccess,pointer,read,descriptorEq⟩:=
    MachineState.tensorMapRead_event_provenance state (geometry p) thread (memory p initial)
      spec map descriptor descriptorRead
  have empty:=bulkIssueEvents_empty_of_memory effects
    (MachineState.tma2DElements_effect_memory state (geometry p) thread (memory p initial) O
      spec map x.toInt y.toInt destination query effects data)
  have projection : bulkIssueEvents next.events=bulkIssueEvents state.events++
      [⟨.program ⟨(geometry p).threadId thread,state.instruction,0,0⟩,
        .asyncIssue ⟨⟨(geometry p).threadId thread,state.instruction,0⟩,
          .mbarrier barrier map.transferBytes⟩⟩] := by
    rw [events]
    simp only [tma2DEvents,bulkIssueEvents_append,empty,List.append_nil]
    simp [bulkIssueEvents,Event.bulkIssueOnly?,descriptorEq]
  intro event operation access member memoryHere write
  rw [events] at member
  rcases List.mem_append.mp member with old | fresh
  · have source:=property event operation access old memoryHere write
    apply source.mono
    rw [projection]
    exact List.subset_append_left _ _
  · simp only [tma2DEvents,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at fresh
    rcases fresh with ((issue | descriptorIssue | descriptorHere) | effect) | completion
    · subst event;cases memoryHere
    · subst event;cases memoryHere
    · subst event
      rw [descriptorEq] at memoryHere
      cases memoryHere
      cases write
    · refine ⟨⟨(geometry p).threadId thread,state.instruction,0,0⟩,
        ⟨⟨(geometry p).threadId thread,state.instruction,0⟩,.mbarrier barrier map.transferBytes⟩,
        barrier,map.transferBytes,?_,rfl,?_,?_⟩
      · change _∈bulkIssueEvents next.events
        rw [projection]
        exact List.mem_append_right _ (by simp)
      · exact MachineState.tma2DElements_async_identity state (geometry p) thread (memory p initial) O
          spec map x.toInt y.toInt destination query effects data event effect
      · intro actual actualAccess memoryHere writeHere
        obtain ⟨element,bound,origin,proxy,size⟩:=MachineState.tma2DElements_write_slot
          state (geometry p) thread (memory p initial) O spec map x.toInt y.toInt destination
            query effects data event actual actualAccess effect memoryHere writeHere
        refine ⟨proxy,element,origin,?_⟩
        rw [size]
        exact Nat.mul_le_mul_right map.element.bytes (by omega)
    · subst event;cases memoryHere

theorem copy_writes_after_multiply (p : Params) (initial : InitialMemory)
    (thread : ThreadCoord (geometry p)) (O : Oracle)
    (state next : MachineState) (data : MachineState.WgmmaData multiplySpec)
    (property : StateCopyWrites state)
    (valid : data.Valid state next (geometry p) thread (memory p initial) O) :
    StateCopyWrites next := by
  intro event operation access member memoryHere write
  have previous:=data.new_write_in_previous state next (geometry p) thread (memory p initial) O
    valid event operation access member memoryHere write
  have source:=property event operation access previous memoryHere write
  simpa only [data.bulk_issue_projection state next (geometry p) thread (memory p initial) O valid] using source

#print axioms copy_writes_after_tma
#print axioms copy_writes_after_multiply
end HopperMatmulParam
