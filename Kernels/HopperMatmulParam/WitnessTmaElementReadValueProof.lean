import Kernels.HopperMatmulParam.WitnessTransferAccessFactsProof
namespace HopperMatmulParam.Witness
open PTX.Model
set_option maxHeartbeats 8000000
set_option maxRecDepth 32768

def transferInputBuffer (role : Fin 2) : Buffer := if role.val=0 then .a else .b

def matrixCopyOffset (p : Params) (tile element : Nat) : Nat :=
  2*((element/16)*inner p+16*tile+element%16)

theorem matrix_copy_payload_input_span
    (p : Params) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (slice : Fin p.slices.toNat) (role : Fin 2) (element : Fin (roleElementCount role)) :
    matrixCopyOffset p slice.val element.val+2 ≤ p.byteLength (transferInputBuffer role) := by
  let k : Fin (inner p) := ⟨16*slice.val+element.val%16,by
    have tileBound:=slice.isLt
    have remainder:=Nat.mod_lt element.val (by decide : 0 < 16)
    unfold inner
    omega⟩
  fin_cases role
  · have elementBound : element.val < 1024 := element.isLt
    let row : Fin 64 := ⟨element.val/16,by omega⟩
    have cell := matrix_cell_bound 64 (inner p) row k
    change row.val*inner p+k.val < 64*inner p at cell
    change matrixCopyOffset p slice.val element.val+2 ≤ 2*(64*inner p)
    dsimp only [matrixCopyOffset,row,k] at *
    omega
  · have elementBound : element.val < 128 := element.isLt
    let column : Fin 8 := ⟨element.val/16,by omega⟩
    have cell := matrix_cell_bound 8 (inner p) column k
    change column.val*inner p+k.val < 8*inner p at cell
    change matrixCopyOffset p slice.val element.val+2 ≤ 2*(inner p*8)
    rw [Nat.mul_comm (inner p) 8]
    dsimp only [matrixCopyOffset,column,k] at *
    omega

theorem TmaElementAccessFact.read_initial_value
    (p : Params) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (thread : ThreadCoord (geometry p)) (state : MachineState) (spec : Tma2DInstruction)
    (slice : Fin p.slices.toNat) (stage role : Fin 2)
    (event : Event SymbolicByte)
    (fact : TmaElementAccessFact p initial thread state spec slice stage role
      (fun element=>matrixCopyPayload p initial slice.val role element.val) event)
    (operation : MemoryOperation SymbolicByte) (access : MemoryAccess SymbolicByte)
    (memoryHere : event.memory?=some operation) (selected : operation.read=some access)
    (byte : PhysicalByte) (value : SymbolicByte)
    (physical : access.atPhysical (memory p initial).layout byte value) :
    byte.allocation=(transferInputBuffer role).allocation ∧ initial byte=value := by
  obtain ⟨element,read,write,madeRead,madeWrite,member⟩ := fact
  simp only [tmaPiece,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with same | same
  · subst event
    cases memoryHere
    have accessEq : read=access := Option.some.inj selected
    subst access
    have bytes : ∀ i,(matrixCopyPayload p initial slice.val role element.val).bytes i =
        initial ⟨(transferInputBuffer role).allocation,matrixCopyOffset p slice.val element.val+i.val⟩ := by
      intro i
      fin_cases role <;> rfl
    have actualRead : MachineState.makeMemoryAccess (memory p initial) ((geometry p).threadId thread) .global
        (p.pointer (transferInputBuffer role)+BitVec.ofNat 64 (matrixCopyOffset p slice.val element.val))
        (matrixCopyPayload p initial slice.val role element.val) 2=.ok read := by
      have pointerEq : transferInputPointer p role=p.pointer (transferInputBuffer role) := by
        fin_cases role <;> rfl
      simpa only [pointerEq,BitVec.ofNat_add,BitVec.ofNat_toNat,BitVec.setWidth_eq,matrixCopyOffset,matrixCopyPayload]
        using madeRead
    exact global_input_access_initial_facts p initial a b pre thread (transferInputBuffer role)
      (matrixCopyOffset p slice.val element.val) (matrixCopyPayload p initial slice.val role element.val)
      (matrix_copy_payload_input_span p initial a b pre slice role element) bytes read actualRead byte value physical
  · subst event
    cases memoryHere
    cases selected

#print axioms matrix_copy_payload_input_span
#print axioms TmaElementAccessFact.read_initial_value
end HopperMatmulParam.Witness
