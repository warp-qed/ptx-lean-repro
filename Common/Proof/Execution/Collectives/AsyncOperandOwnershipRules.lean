import Common.Proof.Execution.Collectives.TmaAsyncIdentityRules
import Common.Proof.Execution.Collectives.TmaBarrierEventRules
import Common.Proof.Execution.Collectives.WgmmaInputShapeRules
namespace PTX.Model
set_option maxHeartbeats 6000000
set_option maxRecDepth 32768

/-- Async source identity fixes the participant that owns its memory event. -/
theorem EventOrigin.participant_of_async_identity (origin : EventOrigin) (identity : AsyncIdentity)
    (found : origin.asyncIdentity?=some identity) : origin.participant=.gpuThread identity.issuer:=by
  cases origin <;> simp_all [EventOrigin.asyncIdentity?,EventOrigin.participant]
  exact congrArg AsyncIdentity.issuer found

namespace MachineState
private theorem ownership_bind_success {α β : Type} (input : Except MachineFault α)
    (action : α → Except MachineFault β) (value : β) (h : (input >>= action)=.ok value) :
    ∃ result,input=.ok result ∧ action result=.ok value:=by
  cases input with
  | error fault=>cases h
  | ok result=>exact ⟨result,rfl,h⟩

/-- Every actual TMA data event retains its issuing participant. Both
in-bounds reads/writes and out-of-bounds fill writes are included. -/
theorem tma2DElements_ownership (state : MachineState) (geometry : LaunchGeometry)
    (thread : ThreadCoord geometry) (memory : MemoryEnvironment) (oracle : Oracle)
    (spec : Tma2DInstruction) (map : TensorMap2D) (x y : Int) (destination : BitVec 64) {firstDataQuery : Nat}
    (query : Nat) (events : List (Event SymbolicByte))
    (success : state.tma2DElements geometry thread memory oracle spec map x y destination firstDataQuery=.ok (query,events)) :
    ∀ event∈events,event.ownershipOK:=by
  intro event member operation memoryHere
  have identity:=tma2DElements_async_identity state geometry thread memory oracle spec map x y destination query events
    success event member
  have participant:=event.origin.participant_of_async_identity _ identity
  obtain ⟨element,payload,bound,size,form⟩:=tma2DElements_memory_form state geometry thread memory oracle spec map
    x y destination query events event operation success member memoryHere
  rcases form with ⟨raw,access,made,operationEq⟩ | ⟨access,made,operationEq⟩
  all_goals rw [operationEq];exact participant.symm

/-- The actual A operand reader emits only memory events owned by its
actual issuer. Register A has no such events; shared A covers all lanes. -/
theorem readWgmmaA_ownership (state : MachineState) (geometry : LaunchGeometry)
    (thread : ThreadCoord geometry) (memory : MemoryEnvironment) (oracle : Oracle)
    (spec : WgmmaInstruction) (result : WgmmaAInputs)
    (success : state.readWgmmaA geometry thread memory oracle spec=.ok result) :
    ∀ event∈result.events,event.ownershipOK:=by
  cases form : spec.a with
  | registers fragments=>
    simp only [readWgmmaA,form] at success
    obtain ⟨values,readValues,success⟩:=ownership_bind_success _ _ _ success
    simp only [pure,Except.pure,Except.ok.injEq] at success
    subst result
    intro event member
    cases member
  | shared descriptor transpose=>
    simp only [readWgmmaA,form] at success
    obtain ⟨operand,readOperand,success⟩:=ownership_bind_success _ _ _ success
    obtain ⟨raw,readBits,success⟩:=ownership_bind_success _ _ _ success
    obtain ⟨reads,readValues,success⟩:=ownership_bind_success _ _ _ success
    simp only [pure,Except.pure,Except.ok.injEq] at success
    subst result
    intro event member operation memoryHere
    obtain ⟨element,here,rfl⟩:=List.mem_map.mp member
    cases memoryHere
    rfl
end MachineState

#print axioms EventOrigin.participant_of_async_identity
#print axioms MachineState.tma2DElements_ownership
#print axioms MachineState.readWgmmaA_ownership
end PTX.Model
