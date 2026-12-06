import Kernels.HopperMatmul.RawExecutionProof
import Common.PTX.TmaDataRules
import Common.PTX.WgmmaReadOnlyRules
namespace HopperMatmul
open PTX.Model
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768

/-- Every actual write is weak. This is source provenance, without memory-law,
race-freedom, descriptor-value or scheduling assumptions. -/
def StateWeakWrites (state : MachineState) : Prop :=
  ∀ event operation access,event∈state.events → event.memory?=some operation →
    operation.write=some access → operation.attributes.semantics=.weak

theorem weak_writes_of_events_equal (first last : MachineState)
    (equal : last.events=first.events) (property : StateWeakWrites first) :
    StateWeakWrites last := by
  simpa only [StateWeakWrites,equal] using property

theorem weak_writes_after_tma (p : Params) (thread : ThreadCoord (geometry p))
    (O : Oracle) (spec : Tma2DInstruction) (state next : MachineState)
    (property : StateWeakWrites state)
    (success : state.evalTma2D (geometry p) thread (memory p) O spec=.ok next) :
    StateWeakWrites next := by
  obtain ⟨map,x,y,destination,barrier,descriptor,effects,query,firstDataQuery,
    mapRead,xRead,yRead,destinationRead,barrierRead,descriptorRead,data,events,queries⟩:=
    MachineState.evalTma2D_inputs_and_data_provenance state next (geometry p) thread (memory p) O spec success
  obtain ⟨raw,descriptorAccess,pointer,read,descriptorEq⟩:=
    MachineState.tensorMapRead_event_provenance state (geometry p) thread (memory p)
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
        state (geometry p) thread (memory p) O spec map x.toInt y.toInt destination query effects
        event operation data effect eventMemory
      rcases form with ⟨raw,readAccess,made,rfl⟩ | ⟨writeAccess,made,rfl⟩
      · cases write
      · cases write
        rfl
    · subst event;cases eventMemory

theorem weak_writes_after_multiply (p : Params) (thread : ThreadCoord (geometry p))
    (O : Oracle) (state next : MachineState) (data : MachineState.WgmmaData multiplySpec)
    (property : StateWeakWrites state)
    (valid : data.Valid state next (geometry p) thread (memory p) O) : StateWeakWrites next := by
  intro event operation access member eventMemory write
  exact property event operation access
    (data.new_write_in_previous state next (geometry p) thread (memory p) O valid
      event operation access member eventMemory write) eventMemory write

#print axioms weak_writes_of_events_equal
#print axioms weak_writes_after_tma
#print axioms weak_writes_after_multiply
end HopperMatmul
