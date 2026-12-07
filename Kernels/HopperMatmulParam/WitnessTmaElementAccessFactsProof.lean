import Kernels.HopperMatmulParam.WitnessTmaElementAccessesProof
namespace HopperMatmulParam.Witness
open PTX.Model
set_option maxHeartbeats 8000000
set_option maxRecDepth 32768

def transferInputPointer (p : Params) (role : Fin 2) : BitVec 64 :=
  if role.val=0 then p.a else p.b

/-- Proof metadata for an actual incoming-copy event, preserving the
precise source/destination constructors and chosen element payload. -/
def TmaElementAccessFact (p : Params) (initial : InitialMemory)
    (thread : ThreadCoord (geometry p)) (state : MachineState) (spec : Tma2DInstruction)
    (slice : Fin p.slices.toNat) (stage role : Fin 2)
    (payload : Fin (roleElementCount role) → EncodedScalar) (event : Event SymbolicByte) : Prop :=
  ∃ (element : Fin (roleElementCount role)) (read write : MemoryAccess SymbolicByte),
    MachineState.makeMemoryAccess (memory p initial) ((geometry p).threadId thread) .global
      (BitVec.ofNat 64 ((transferInputPointer p role).toNat+
        2*((element.val/16)*inner p+16*slice.val+element.val%16)))
      (payload element) (payload element).size=.ok read ∧
    MachineState.makeMemoryAccess (memory p initial) ((geometry p).threadId thread) spec.destinationSpace
      ((inputMap p role).sharedByte (BitVec.ofNat 64 (tileOffset stage role)) element.val)
      (payload element) (payload element).size=.ok write ∧
    event ∈ tmaPiece p thread state element.val read write

/-- The SAME successful general evaluator emits only actual element
constructors using the selected ordinary data answers. It does not assert
global consistency, completion, or consumer visibility. -/
theorem original_tma_elements_with_access_facts
    (p : Params) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (thread : ThreadCoord (geometry p)) (state : MachineState) (O : Oracle)
    (spec : Tma2DInstruction) (space : spec.destinationSpace=.sharedCTA)
    (slice : Fin p.slices.toNat) (stage role : Fin 2)
    (payload : Fin (roleElementCount role) → EncodedScalar)
    (two : ∀ element,(payload element).size=2)
    (answers : ∀ element,O (state.query+element.val)=
      .bytes (payload element).size (payload element).bytes) :
    ∃ effects : List (Event SymbolicByte),
      state.tma2DElements (geometry p) thread (memory p initial) O spec (inputMap p role)
        (16*(slice.val:Int)) 0 (BitVec.ofNat 64 (tileOffset stage role)) state.query=
        .ok (state.query+roleElementCount role,effects) ∧
      ∀ event∈effects,TmaElementAccessFact p initial thread state spec slice stage role payload event := by
  obtain ⟨reversed,foldHere,facts⟩ := forward_element_fold_with_facts
    (state.tmaElementStep (geometry p) thread (memory p initial) O spec (inputMap p role)
      (16*(slice.val:Int)) 0 (BitVec.ofNat 64 (tileOffset stage role)))
    state.query (roleElementCount role)
    (TmaElementAccessFact p initial thread state spec slice stage role payload) (by
      intro index inside previous
      let element : Fin (roleElementCount role) := ⟨index,inside⟩
      fin_cases role
      · obtain ⟨read,write,madeRead,madeWrite,step⟩ :=
          a_tma_element_with_accesses p initial a b pre thread state O spec space slice stage element
            (state.query+index) previous (payload element) (two element) (answers element)
        refine ⟨tmaPiece p thread state index read write,?_,?_⟩
        · simpa only [inputMap,Fin.val_zero,↓reduceIte,a_buffer_start_bytes,tileOffset] using step
        · intro event member
          refine ⟨element,read,write,?_,?_,member⟩
          · simpa only [transferInputPointer,Fin.val_zero,↓reduceIte] using madeRead
          · simpa only [inputMap,Fin.val_zero,↓reduceIte,a_buffer_start_bytes,tileOffset] using madeWrite
      · obtain ⟨read,write,madeRead,madeWrite,step⟩ :=
          b_tma_element_with_accesses p initial a b pre thread state O spec space slice stage element
            (state.query+index) previous (payload element) (two element) (answers element)
        refine ⟨tmaPiece p thread state index read write,?_,?_⟩
        · simpa only [inputMap,Fin.val_one,show (1:Nat)≠0 by decide,↓reduceIte,b_buffer_start_bytes,tileOffset] using step
        · intro event member
          refine ⟨element,read,write,?_,?_,member⟩
          · simpa only [transferInputPointer,Fin.val_one,show (1:Nat)≠0 by decide,↓reduceIte] using madeRead
          · simpa only [inputMap,Fin.val_one,show (1:Nat)≠0 by decide,↓reduceIte,b_buffer_start_bytes,tileOffset] using madeWrite)
  refine ⟨reversed.reverse.flatten,?_,?_⟩
  · simp only [MachineState.tma2DElements,original_map_element_count,foldHere,bind,pure,Except.bind,Except.pure]
  · intro event member
    apply facts event
    simpa only [List.mem_flatten,List.mem_reverse] using member

#print axioms original_tma_elements_with_access_facts
end HopperMatmulParam.Witness
