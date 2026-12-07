import Kernels.HopperMatmulParam.WitnessTmaElementAccessFactsProof
namespace HopperMatmulParam.Witness
open PTX.Model
set_option maxHeartbeats 8000000
set_option maxRecDepth 32768

/-- Facts about the actual effects of one source transfer; no shadow
execution or synthetic graph events are introduced. -/
def TransferAccessFacts (p : Params) (initial : InitialMemory)
    (thread : ThreadCoord (geometry p)) (state next : MachineState) (spec : Tma2DInstruction)
    (slice : Fin p.slices.toNat) (stage role : Fin 2)
    (payload : Fin (roleElementCount role) → EncodedScalar) : Prop :=
  ∃ barrier descriptor effects,
    state.tensorMapRead (geometry p) thread (memory p initial) spec (inputMap p role)=.ok descriptor ∧
    next.events=state.events++tma2DEvents ((geometry p).threadId thread) state.instruction
      barrier (inputMap p role) descriptor effects ∧
    (∀ event∈effects,TmaElementAccessFact p initial thread state spec slice stage role payload event)

theorem transfer_element_access_facts_of_answers
    (p : Params) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (thread : ThreadCoord (geometry p)) (O : Oracle)
    (state next : MachineState) (spec : Tma2DInstruction)
    (transfer : TmaTransfer p initial thread O spec state next)
    (slice : Fin p.slices.toNat) (stage role : Fin 2)
    (knownMap : state.memoryPointer (geometry p) thread spec.tensorMap=
      .ok (p.parameterWindow.base+BitVec.ofNat 64 (128*role.val)))
    (knownX : (state.operand (geometry p) thread spec.x >>= MachineState.bits 32)=
      .ok (BitVec.ofNat 32 (16*slice.val)))
    (knownY : (state.operand (geometry p) thread spec.y >>= MachineState.bits 32)=.ok 0)
    (knownDestination : state.memoryPointer (geometry p) thread spec.destination=
      .ok (BitVec.ofNat 64 (tileOffset stage role)))
    (space : spec.destinationSpace=.sharedCTA)
    (payload : Fin (roleElementCount role) → EncodedScalar)
    (two : ∀ element,(payload element).size=2)
    (answers : ∀ element,O (state.query+element.val)=
      .bytes (payload element).size (payload element).bytes) :
    next.query=state.query+roleElementCount role ∧
      TransferAccessFacts p initial thread state next spec slice stage role payload := by
  obtain ⟨x,y,destination,barrier,descriptor,effects,query,xRead,yRead,destinationRead,
    barrierRead,descriptorRead,data,events,nextQuery⟩ :=
    transfer.fixed_descriptor_data p initial a b pre thread O spec state next role knownMap
  have xEq := Except.ok.inj (xRead.symm.trans knownX)
  have yEq := Except.ok.inj (yRead.symm.trans knownY)
  have destinationEq := Except.ok.inj (destinationRead.symm.trans knownDestination)
  subst x
  subst y
  subst destination
  have signed := signed_tile_coordinate p initial a b pre slice.val slice.isLt
  rw [signed] at data
  obtain ⟨actual,executed,facts⟩ := original_tma_elements_with_access_facts p initial a b pre
    thread state O spec space slice stage role payload two answers
  have equal := Except.ok.inj (data.symm.trans executed)
  have queryEq := congrArg Prod.fst equal
  have eventsEq := congrArg Prod.snd equal
  dsimp only at queryEq eventsEq
  refine ⟨nextQuery.trans queryEq,barrier,descriptor,actual,descriptorRead,?_,facts⟩
  rw [←eventsEq]
  exact events

#print axioms transfer_element_access_facts_of_answers
end HopperMatmulParam.Witness
