import Kernels.HopperMatmul.WitnessRefillOracleProof
namespace HopperMatmul.Witness
open PTX.Model
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

/-- Construct and execute the real refill triple for an original input slice.
The source controller supplies the registers; the given ordinary-data suffix
constructs the two original maps and their actual finite element payloads.
This theorem assumes neither Complete nor consistency of the entire kernel. -/
theorem original_refill_pair_exists
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (counter : BitVec 32)
    (slice : Fin p.slices.toNat) (state : MachineState) (index : Nat)
    (reached : runState p profile thread O index=state) (pc : state.pc=48) (running : state.status=.running)
    (mapRegisters : ∀ role : Fin 2,state.registers (20+role.val)=some (.bits 64 (p.pointer (tensorMapBuffer role))))
    (xRegister : state.registers 10=some (.bits 32 (BitVec.ofNat 32 (16*slice.val))))
    (destinationRegisters : ∀ role : Fin 2,state.registers (11+role.val)=some (.bits 32 (stageDataWord counter role)))
    (barrier : state.registers 13=some (.bits 32 (barrierWord counter)))
    (payload : RefillPayload) (two : ∀ role element,(payload role element).size=2) (tail : Oracle)
    (atQuery : ∀ offset,O (state.query+offset)=refillOracle p payload tail offset) :
    ∃ aState final,
      TmaTransfer p thread O (refillTmaSpec 0) (expectResult p thread (stageIndex counter) state) aState ∧
      TmaTransfer p thread O (refillTmaSpec 1) aState final ∧
      runState p profile thread O (index+3)=final ∧ final.pc=51 ∧ final.status=.running ∧
      final.registers=state.registers ∧ final.query=state.query+1154 ∧ final.instruction=state.instruction+3:=by
  let first:=expectResult p thread (stageIndex counter) state
  have firstFrame:=expect_frame p thread (stageIndex counter) state
  have firstRegisters : first.registers=state.registers:=firstFrame.2.2.1
  have firstQuery : first.query=state.query:=firstFrame.2.2.2.2
  have mapAnswers (role : Fin 2) : O (state.query+1025*role.val)=.tensorMap2D (originalTensorMap p role):=
    (atQuery _).trans (refill_oracle_map p payload tail role)
  have elementAnswers (role : Fin 2) (element : Fin (roleElementCount role)) :
      O (state.query+(1025*role.val+1+element.val))=.bytes (payload role element).size (payload role element).bytes:=
    (atQuery _).trans (refill_oracle_element p payload tail role element)
  obtain ⟨aState,dataA,queryA⟩:=refill_original_tma_exists p initial a b pre thread first O counter slice 0
    (by rw [firstRegisters];exact mapRegisters 0)
    (by rw [firstRegisters];exact xRegister)
    (by rw [firstRegisters];exact destinationRegisters 0)
    (by rw [firstRegisters];exact barrier)
    (by rw [firstQuery];simpa only [Fin.val_zero,Nat.mul_zero,Nat.add_zero] using mapAnswers 0)
    (payload 0) (two 0)
    (by intro element;rw [firstQuery];simpa only [Fin.val_zero,Nat.mul_zero,Nat.zero_add,Nat.add_assoc] using elementAnswers 0 element)
  have aRegisters : aState.registers=state.registers:=dataA.registers.trans firstRegisters
  have aQuery : aState.query=state.query+1025:=by
    simpa only [firstQuery,roleElementCount,Fin.val_zero,↓reduceIte,Nat.add_assoc] using queryA
  obtain ⟨final,dataB,queryB⟩:=refill_original_tma_exists p initial a b pre thread aState O counter slice 1
    (by rw [aRegisters];exact mapRegisters 1)
    (by rw [aRegisters];exact xRegister)
    (by rw [aRegisters];exact destinationRegisters 1)
    (by rw [aRegisters];exact barrier)
    (by rw [aQuery];simpa only [Fin.val_one,Nat.mul_one] using mapAnswers 1)
    (payload 1) (two 1)
    (by intro element;rw [aQuery];simpa only [Fin.val_one,Nat.mul_one,Nat.add_assoc] using elementAnswers 1 element)
  have executed:=refill_pair_forward p profile thread O counter state aState final index reached pc running barrier dataA dataB
  refine ⟨aState,final,dataA,dataB,executed.1,executed.2.1,executed.2.2.1,executed.2.2.2.1,?_,executed.2.2.2.2⟩
  simpa only [aQuery,roleElementCount,Fin.val_one,show (1:Nat)≠0 by decide,↓reduceIte,Nat.add_assoc] using queryB

#print axioms original_refill_pair_exists
end HopperMatmul.Witness
