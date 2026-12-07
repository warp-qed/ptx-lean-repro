import Kernels.HopperMatmulParam.WitnessTransferReadValueProof
namespace HopperMatmulParam.Witness
open PTX.Model
set_option maxHeartbeats 8000000
set_option maxRecDepth 32768

/-- Actual store payloads, not expected consumer values: the original
selected initial bytes determine each f16 matrix element transported here. -/
theorem TmaElementAccessFact.write_matrix_payload
    (p : Params) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (thread : ThreadCoord (geometry p)) (state : MachineState) (spec : Tma2DInstruction)
    (slice : Fin p.slices.toNat) (stage role : Fin 2)
    (event : Event SymbolicByte)
    (fact : TmaElementAccessFact p initial thread state spec slice stage role
      (fun element=>matrixCopyPayload p initial slice.val role element.val) event)
    (operation : MemoryOperation SymbolicByte) (access : MemoryAccess SymbolicByte)
    (memoryHere : event.memory?=some operation) (selected : operation.write=some access) :
    ∃ (element : Fin (roleElementCount role))
      (inside : 2*(element.val+1) ≤ roleTransferBytes role) (width : access.footprint.size=2),
      event.origin=.asynchronous ((geometry p).threadId thread) state.instruction 0 (2*element.val+2) ∧
      MachineState.makeMemoryAccess (memory p initial) ((geometry p).threadId thread) spec.destinationSpace
        ((inputMap p role).sharedByte (BitVec.ofNat 64 (tileOffset stage role)) element.val)
        (matrixCopyPayload p initial slice.val role element.val) 2=.ok access ∧
      (∀ i,access.payload i=realBytes .f16
        (copyMatrixValue p a b (slice.val,role,state.instruction) slice.isLt element.val inside) (i.cast width)) := by
  obtain ⟨element,read,write,madeRead,madeWrite,member⟩ := fact
  simp only [tmaPiece,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with same | same
  · subst event
    cases memoryHere
    cases selected
  · subst event
    cases memoryHere
    have accessEq : write=access := Option.some.inj selected
    subst access
    have inside : 2*(element.val+1) ≤ roleTransferBytes role := by
      have bound := element.isLt
      fin_cases role <;>
        simp only [roleElementCount,roleTransferBytes,Fin.val_zero,Fin.val_one,ite_true,
          show (1:Nat)≠0 by decide,ite_false] at bound ⊢
      all_goals omega
    obtain ⟨address,resolved,space,base,size,values,rest⟩ :=
      MachineState.makeMemoryAccess_sound (memory p initial) ((geometry p).threadId thread) spec.destinationSpace
        _ (matrixCopyPayload p initial slice.val role element.val) 2 write madeWrite
    have width : write.footprint.size=2 := size
    refine ⟨element,inside,width,rfl,madeWrite,?_⟩
    intro i
    have fromPayload := write.payload_apply_of_heq
      (matrixCopyPayload p initial slice.val role element.val).bytes size values i
    have realValue := matrix_copy_payload_real_bytes p initial a b pre (slice.val,role,state.instruction)
      slice.isLt element.val inside (i.cast width)
    exact fromPayload.trans realValue

#print axioms TmaElementAccessFact.write_matrix_payload
end HopperMatmulParam.Witness
