import Kernels.AmpereTiledMatmul.WitnessMatrixPointerProof

namespace AmpereTiledMatmul.Witness
open PTX.Model
open Verification
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000


def aValues (p : Params) (c : ActiveInput p) (slice : Fin (p.k.toNat/16))
    (matrix : Fin 4) (half : Fin 2) : ℝ:=
  let element : Fin 8:=⟨2*matrix.val+half.val,by omega⟩
  let point:=mma16816A ((geometry p).threadId c.thread).lane element
  aInputTile p c.initial c.a c.b c.pre c.thread c.active slice.val slice.isLt point.row point.column

noncomputable def aMatrixPayload (p : Params) (c : ActiveInput p) (slice : Fin (p.k.toNat/16))
    (component : Fin 8) : EncodedScalar:=
  ⟨2,by decide,realBytes .f16 (aValues p c slice
    ⟨component.val/2,by omega⟩ ⟨component.val%2,by omega⟩)⟩

theorem a_matrix_access_exists (p : Params) (c : ActiveInput p)
    (slice : Fin (p.k.toNat/16)) (component : Fin 8) :
    ∃ access : MemoryAccess SymbolicByte,
      MachineState.makeMemoryAccess (memory p) ((geometry p).threadId c.thread) .sharedCTA
        (aMatrixPointer p c.thread component) (aMatrixPayload p c slice component) 2=.ok access ∧
      access.footprint.space=.shared ((geometry p).threadId c.thread).cta := by
  obtain ⟨access,made,space,_⟩:=shared_access_exists p c.thread c.pre.fullWarps.2
    (aMatrixPointer p c.thread component) (aMatrixPayload p c slice component)
    (a_matrix_pointer_bounds p c.thread c.pre.fullWarps.2 component).1
    (a_matrix_pointer_bounds p c.thread c.pre.fullWarps.2 component).2
  exact ⟨access,made,space⟩

noncomputable def aMatrixAccess (p : Params) (c : ActiveInput p)
    (slice : Fin (p.k.toNat/16)) (component : Fin 8) : MemoryAccess SymbolicByte:=
  Classical.choose (a_matrix_access_exists p c slice component)

theorem a_matrix_access_valid (p : Params) (c : ActiveInput p)
    (slice : Fin (p.k.toNat/16)) (component : Fin 8) :
    MachineState.makeMemoryAccess (memory p) ((geometry p).threadId c.thread) .sharedCTA
      (aMatrixPointer p c.thread component) (aMatrixPayload p c slice component) 2=
        .ok (aMatrixAccess p c slice component) ∧
    (aMatrixAccess p c slice component).footprint.space=.shared ((geometry p).threadId c.thread).cta :=
  Classical.choose_spec (a_matrix_access_exists p c slice component)

theorem chosen_a_order (p : Params) (c : ActiveInput p) (tail : Oracle)
    (slice : Fin (p.k.toNat/16)) :
    chosenOracle p c tail (2+26*slice.val)=
      .permutation 8 (EventOrder.identity 8) := by
  have answer:=chosen_cycle p c tail slice ⟨2,by decide⟩
  have index : 26*slice.val+2=2+26*slice.val:=by omega
  simpa [cycleAnswer,index] using answer

theorem chosen_a_packed (p : Params) (c : ActiveInput p) (tail : Oracle)
    (slice : Fin (p.k.toNat/16)) (matrix : Fin 4) :
    chosenOracle p c tail (3+26*slice.val+matrix.val)=
      .scalar (.packedReal .f16 2 (aValues p c slice matrix)) := by
  have matrixBound:=matrix.isLt
  have answer:=chosen_cycle p c tail slice ⟨3+matrix.val,by omega⟩
  have index : 26*slice.val+(3+matrix.val)=3+26*slice.val+matrix.val:=by omega
  rw [index] at answer
  unfold aValues
  fin_cases matrix <;> simpa [cycleAnswer] using answer

theorem chosen_a_address (p : Params) (c : ActiveInput p) (tail : Oracle)
    (slice : Fin (p.k.toNat/16)) (component : Fin 8) :
    chosenOracle p c tail (7+26*slice.val+component.val)=
      .scalar (.bits 64 ((sharedARow p (warpPeer p c.thread
        (aSelection ((geometry p).threadId c.thread).lane component).addressLane)).setWidth 64)) := by
  have componentBound:=component.isLt
  have answer:=chosen_cycle p c tail slice ⟨7+component.val,by omega⟩
  have index : 26*slice.val+(7+component.val)=7+26*slice.val+component.val:=by omega
  rw [index] at answer
  fin_cases component <;> simpa [cycleAnswer,aSelection] using answer

#print axioms a_matrix_access_exists
#print axioms chosen_a_order
#print axioms chosen_a_packed
#print axioms chosen_a_address

def bValues (p : Params) (c : ActiveInput p) (slice : Fin (p.k.toNat/16))
    (matrix : Fin 2) (half : Fin 2) : ℝ:=
  let element : Fin 4:=⟨2*matrix.val+half.val,by omega⟩
  let point:=mma16816B ((geometry p).threadId c.thread).lane element
  bInputTile p c.initial c.a c.b c.pre c.thread c.active slice.val slice.isLt point.row point.column

noncomputable def bMatrixPayload (p : Params) (c : ActiveInput p) (slice : Fin (p.k.toNat/16))
    (component : Fin 4) : EncodedScalar:=
  ⟨2,by decide,realBytes .f16 (bValues p c slice
    ⟨component.val/2,by omega⟩ ⟨component.val%2,by omega⟩)⟩

theorem b_matrix_access_exists (p : Params) (c : ActiveInput p)
    (slice : Fin (p.k.toNat/16)) (component : Fin 4) :
    ∃ access : MemoryAccess SymbolicByte,
      MachineState.makeMemoryAccess (memory p) ((geometry p).threadId c.thread) .sharedCTA
        (bMatrixPointer p c.thread component) (bMatrixPayload p c slice component) 2=.ok access ∧
      access.footprint.space=.shared ((geometry p).threadId c.thread).cta := by
  obtain ⟨access,made,space,_⟩:=shared_access_exists p c.thread c.pre.fullWarps.2
    (bMatrixPointer p c.thread component) (bMatrixPayload p c slice component)
    (b_matrix_pointer_bounds p c.thread c.pre.fullWarps.2 component).1
    (b_matrix_pointer_bounds p c.thread c.pre.fullWarps.2 component).2
  exact ⟨access,made,space⟩

noncomputable def bMatrixAccess (p : Params) (c : ActiveInput p)
    (slice : Fin (p.k.toNat/16)) (component : Fin 4) : MemoryAccess SymbolicByte:=
  Classical.choose (b_matrix_access_exists p c slice component)

theorem b_matrix_access_valid (p : Params) (c : ActiveInput p)
    (slice : Fin (p.k.toNat/16)) (component : Fin 4) :
    MachineState.makeMemoryAccess (memory p) ((geometry p).threadId c.thread) .sharedCTA
      (bMatrixPointer p c.thread component) (bMatrixPayload p c slice component) 2=
        .ok (bMatrixAccess p c slice component) ∧
    (bMatrixAccess p c slice component).footprint.space=.shared ((geometry p).threadId c.thread).cta :=
  Classical.choose_spec (b_matrix_access_exists p c slice component)

theorem chosen_b_order (p : Params) (c : ActiveInput p) (tail : Oracle)
    (slice : Fin (p.k.toNat/16)) :
    chosenOracle p c tail (15+26*slice.val)=
      .permutation 4 (EventOrder.identity 4) := by
  have answer:=chosen_cycle p c tail slice ⟨15,by decide⟩
  have index : 26*slice.val+15=15+26*slice.val:=by omega
  simpa [cycleAnswer,index] using answer

theorem chosen_b_packed (p : Params) (c : ActiveInput p) (tail : Oracle)
    (slice : Fin (p.k.toNat/16)) (matrix : Fin 2) :
    chosenOracle p c tail (16+26*slice.val+matrix.val)=
      .scalar (.packedReal .f16 2 (bValues p c slice matrix)) := by
  have matrixBound:=matrix.isLt
  have answer:=chosen_cycle p c tail slice ⟨16+matrix.val,by omega⟩
  have index : 26*slice.val+(16+matrix.val)=16+26*slice.val+matrix.val:=by omega
  rw [index] at answer
  unfold bValues
  fin_cases matrix <;> simpa [cycleAnswer] using answer

theorem chosen_b_address (p : Params) (c : ActiveInput p) (tail : Oracle)
    (slice : Fin (p.k.toNat/16)) (component : Fin 4) :
    chosenOracle p c tail (18+26*slice.val+component.val)=
      .scalar (.bits 64 ((sharedBRow p (warpPeer p c.thread
        (bSelection ((geometry p).threadId c.thread).lane component).addressLane)).setWidth 64)) := by
  have componentBound:=component.isLt
  have answer:=chosen_cycle p c tail slice ⟨18+component.val,by omega⟩
  have index : 26*slice.val+(18+component.val)=18+26*slice.val+component.val:=by omega
  rw [index] at answer
  fin_cases component <;> simpa [cycleAnswer,bSelection] using answer

#print axioms b_matrix_access_exists
#print axioms chosen_b_order
#print axioms chosen_b_packed
#print axioms chosen_b_address
end AmpereTiledMatmul.Witness
