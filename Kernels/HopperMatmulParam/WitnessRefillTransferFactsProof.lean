import Kernels.HopperMatmulParam.WitnessEntryInitialReadsProof
namespace HopperMatmulParam.Witness
open PTX.Model
set_option maxHeartbeats 8000000
set_option maxRecDepth 32768

/-- Bind the actual refill call to its selected ordinary data answers.
The original coordinate, map and shared-pointer registers remain checked. -/
theorem refill_transfer_access_facts
    (p : Params) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (state next : MachineState)
    (counter : BitVec 32) (slice : Fin p.slices.toNat) (role : Fin 2)
    (transfer : TmaTransfer p initial thread O (refillTmaSpec role) state next)
    (mapRegister : state.registers (20+role.val)=
      some (.bits 64 (p.parameterWindow.base+BitVec.ofNat 64 (128*role.val))))
    (xRegister : state.registers 10=some (.bits 32 (BitVec.ofNat 32 (16*slice.val))))
    (destinationRegister : state.registers (11+role.val)=some (.bits 32 (stageDataWord counter role)))
    (payload : Fin (roleElementCount role) → EncodedScalar)
    (two : ∀ element,(payload element).size=2)
    (answers : ∀ element,O (state.query+element.val)=
      .bytes (payload element).size (payload element).bytes) :
    next.query=state.query+roleElementCount role ∧
      TransferAccessFacts p initial thread state next (refillTmaSpec role) slice (stageIndex counter) role payload := by
  have pointer : state.memoryPointer (geometry p) thread (refillTmaSpec role).tensorMap=
      .ok (p.parameterWindow.base+BitVec.ofNat 64 (128*role.val)) := by
    simp [refillTmaSpec,MachineState.memoryPointer,MachineState.pointerBits,MachineState.operand,
      mapRegister,bind,pure,Except.bind,Except.pure]
  have coordinates := refill_tma_coordinates p thread state role (BitVec.ofNat 32 (16*slice.val)) xRegister
  exact transfer_element_access_facts_of_answers p initial a b pre thread O state next (refillTmaSpec role)
    transfer slice (stageIndex counter) role pointer coordinates.1 coordinates.2
    (refill_tma_destination p thread state counter role destinationRegister) rfl payload two answers

#print axioms refill_transfer_access_facts
end HopperMatmulParam.Witness
