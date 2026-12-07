import Kernels.HopperMatmulParam.WitnessRefillTransferFactsProof
namespace HopperMatmulParam.Witness
open PTX.Model
set_option maxHeartbeats 8000000
set_option maxRecDepth 32768

/-- Both actual refill calls use the SAME selected suffix and retain the
two real checked transfers. No memory law or completion phase is assumed. -/
theorem refill_pair_transfer_access_facts
    (p : Params) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (counter : BitVec 32)
    (slice : Fin p.slices.toNat) (state aState final : MachineState)
    (dataA : TmaTransfer p initial thread O (refillTmaSpec 0)
      (expectResult p thread (stageIndex counter) state) aState)
    (dataB : TmaTransfer p initial thread O (refillTmaSpec 1) aState final)
    (mapRegisters : ∀ role : Fin 2,state.registers (20+role.val)=
      some (.bits 64 (p.parameterWindow.base+BitVec.ofNat 64 (128*role.val))))
    (xRegister : state.registers 10=some (.bits 32 (BitVec.ofNat 32 (16*slice.val))))
    (destinationRegisters : ∀ role : Fin 2,state.registers (11+role.val)=some (.bits 32 (stageDataWord counter role)))
    (tail : Oracle)
    (atQuery : ∀ offset,O (state.query+offset)=refillOracle
      (fun role element=>matrixCopyPayload p initial slice.val role element.val) tail offset) :
    TransferAccessFacts p initial thread (expectResult p thread (stageIndex counter) state) aState
        (refillTmaSpec 0) slice (stageIndex counter) 0
        (fun element=>matrixCopyPayload p initial slice.val 0 element.val) ∧
      TransferAccessFacts p initial thread aState final (refillTmaSpec 1) slice (stageIndex counter) 1
        (fun element=>matrixCopyPayload p initial slice.val 1 element.val) ∧
      final.query=state.query+1152 := by
  let first := expectResult p thread (stageIndex counter) state
  have firstFrame := expect_frame p thread (stageIndex counter) state
  have firstRegisters : first.registers=state.registers := firstFrame.2.2.1
  have firstQuery : first.query=state.query := firstFrame.2.2.2.2
  have elementAnswers (role : Fin 2) (element : Fin (roleElementCount role)) :
      O (state.query+(1024*role.val+element.val))=
        .bytes (matrixCopyPayload p initial slice.val role element.val).size
          (matrixCopyPayload p initial slice.val role element.val).bytes :=
    (atQuery _).trans (refill_oracle_element
      (fun role element=>matrixCopyPayload p initial slice.val role element.val) tail role element)
  have factsA := refill_transfer_access_facts p initial a b pre thread O first aState counter slice 0 dataA
    (by rw [firstRegisters];exact mapRegisters 0)
    (by rw [firstRegisters];exact xRegister)
    (by rw [firstRegisters];exact destinationRegisters 0)
    (fun element=>matrixCopyPayload p initial slice.val 0 element.val) (by intro element;rfl)
    (by
      intro element
      rw [firstQuery]
      simpa only [Fin.val_zero,Nat.mul_zero,Nat.zero_add,Nat.add_assoc] using elementAnswers 0 element)
  have aRegisters : aState.registers=state.registers := dataA.registers.trans firstRegisters
  have aQuery : aState.query=state.query+1024 := by
    simpa only [firstQuery,roleElementCount,Fin.val_zero,↓reduceIte,Nat.add_assoc] using factsA.1
  have factsB := refill_transfer_access_facts p initial a b pre thread O aState final counter slice 1 dataB
    (by rw [aRegisters];exact mapRegisters 1)
    (by rw [aRegisters];exact xRegister)
    (by rw [aRegisters];exact destinationRegisters 1)
    (fun element=>matrixCopyPayload p initial slice.val 1 element.val) (by intro element;rfl)
    (by
      intro element
      rw [aQuery]
      simpa only [Fin.val_one,Nat.mul_one,Nat.add_assoc] using elementAnswers 1 element)
  refine ⟨factsA.2,factsB.2,?_⟩
  simpa only [aQuery,roleElementCount,Fin.val_one,show (1:Nat)≠0 by decide,↓reduceIte,Nat.add_assoc] using factsB.1

#print axioms refill_pair_transfer_access_facts
end HopperMatmulParam.Witness
