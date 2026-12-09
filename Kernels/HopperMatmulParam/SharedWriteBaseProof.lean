import Kernels.HopperMatmulParam.RawExecutionProof
import Common.Proof.Execution.Collectives.TmaDataRules
import Common.Proof.Execution.Collectives.WgmmaReadOnlyRules
namespace HopperMatmulParam
open PTX.Model
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768

/-- Shared-only write space of the source prefix before the output segment. No initial value or race-freedom
assumption is used in this provenance property. -/
def SharedWriteSpace : MemorySpace → Prop
  | .shared _=>True
  | _=>False

def StateSharedWrites (state : MachineState) : Prop :=
  ∀ event operation access,event∈state.events → event.memory?=some operation →
    operation.write=some access → SharedWriteSpace access.footprint.space

theorem shared_writes_of_events_equal (first last : MachineState)
    (equal : last.events=first.events) (property : StateSharedWrites first) :
    StateSharedWrites last := by
  simpa only [StateSharedWrites,equal] using property

theorem made_access_shared_space (p : Params) (initial : InitialMemory) (thread : ThreadCoord (geometry p))
    (space : AddressSpace) (raw : BitVec 64) (encoded : EncodedScalar) (access : MemoryAccess SymbolicByte)
    (allowed : space=.sharedCTA)
    (made : MachineState.makeMemoryAccess (memory p initial) ((geometry p).threadId thread)
      space raw encoded encoded.size=.ok access) : SharedWriteSpace access.footprint.space := by
  obtain ⟨address,resolved,spaceEq,rest⟩:=MachineState.makeMemoryAccess_sound
    (memory p initial) ((geometry p).threadId thread) space raw encoded encoded.size access made
  have projected:=congrArg (Option.map ByteAddress.space) resolved
  subst space
  change some (MemorySpace.shared ((geometry p).threadId thread).cta)=some address.space at projected
  rw [spaceEq,←Option.some.inj projected]
  trivial

theorem shared_writes_after_tma (p : Params) (initial : InitialMemory) (thread : ThreadCoord (geometry p))
    (O : Oracle) (spec : Tma2DInstruction) (state next : MachineState)
    (shared : spec.destinationSpace=.sharedCTA) (property : StateSharedWrites state)
    (success : state.evalTma2D (geometry p) thread (memory p initial) O spec=.ok next) :
    StateSharedWrites next := by
  obtain ⟨map,x,y,destination,barrier,descriptor,effects,query,firstDataQuery,
    mapRead,xRead,yRead,destinationRead,barrierRead,descriptorRead,data,events,queries⟩:=
    MachineState.evalTma2D_inputs_and_data_provenance state next (geometry p) thread (memory p initial) O spec success
  obtain ⟨raw,descriptorAccess,pointer,read,descriptorEq⟩:=
    MachineState.tensorMapRead_event_provenance state (geometry p) thread (memory p initial)
      spec map descriptor descriptorRead
  intro event operation access member eventMemory write
  rw [events] at member
  rcases List.mem_append.mp member with old | fresh
  · exact property event operation access old eventMemory write
  · simp only [tma2DEvents,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at fresh
    rcases fresh with ((issue | descriptorIssue | descriptorHere) | effect) | completion
    · subst event;cases eventMemory
    · subst event;cases eventMemory
    · subst event
      rw [descriptorEq] at eventMemory
      cases eventMemory
      cases write
    · obtain ⟨element,payload,bound,size,form⟩:=MachineState.tma2DElements_memory_form
        state (geometry p) thread (memory p initial) O spec map x.toInt y.toInt destination query effects
        event operation data effect eventMemory
      rcases form with ⟨raw,readAccess,made,rfl⟩ | ⟨writeAccess,made,rfl⟩
      · cases write
      · cases write
        exact made_access_shared_space p initial thread spec.destinationSpace _ payload access shared made
    · subst event;cases eventMemory

theorem shared_writes_after_multiply (p : Params) (initial : InitialMemory) (thread : ThreadCoord (geometry p))
    (O : Oracle) (state next : MachineState) (data : MachineState.WgmmaData multiplySpec)
    (property : StateSharedWrites state)
    (valid : data.Valid state next (geometry p) thread (memory p initial) O) : StateSharedWrites next := by
  intro event operation access member eventMemory write
  exact property event operation access
    (data.new_write_in_previous state next (geometry p) thread (memory p initial) O valid
      event operation access member eventMemory write) eventMemory write

#print axioms shared_writes_of_events_equal
#print axioms made_access_shared_space
#print axioms shared_writes_after_tma
#print axioms shared_writes_after_multiply
end HopperMatmulParam
