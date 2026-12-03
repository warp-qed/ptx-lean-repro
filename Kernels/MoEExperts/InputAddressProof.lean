import Kernels.MoEExperts.RouteValueProof
namespace MoEExperts
open PTX.Model
set_option maxHeartbeats 3000000
set_option maxRecDepth 32768

theorem pointer_after_closed (pointer increment : BitVec 64) (j : Nat) :
    pointerAfter pointer increment j=pointer+BitVec.ofNat 64 j*increment := by
  induction j with
  | zero=>simp [pointerAfter]
  | succ j ih=>
    rw [pointerAfter,ih]
    simp [BitVec.ofNat_add,BitVec.add_mul,BitVec.add_assoc]

theorem stride_bytes_closed (p : Params) :
    strideBytes p=BitVec.ofNat 64 (4*p.arena.h.toNat):=by
  change BitVec.ofNat 64 (p.arena.h.toNat*4)=_
  congr 1
  omega

theorem x_row_bytes_closed (p : Params) (thread : ThreadCoord (geometry p))
    (rowBound : p.grid.y*p.block.y≤2^32) :
    xRowBytes p thread=BitVec.ofNat 64 (4*(row p thread*p.arena.d.toNat)):=by
  have hr : (rowWord p thread).toNat=row p thread:=row_word_no_wrap p thread rowBound
  change BitVec.ofNat 64 ((rowWord p thread).toNat*p.arena.d.toNat) <<< (2 : Nat)=_
  rw [hr,BitVec.shiftLeft_eq_mul_twoPow]
  change BitVec.ofNat 64 (row p thread*p.arena.d.toNat)*BitVec.ofNat 64 4=_
  rw [←BitVec.ofNat_mul]
  congr 1
  omega

theorem column_bytes_closed (p : Params) (thread : ThreadCoord (geometry p))
    (colBound : p.grid.x*p.block.x≤2^32) :
    columnBytes p thread=BitVec.ofNat 64 (4*col p thread):=by
  have hc : (colWord p thread).toNat=col p thread:=col_word_no_wrap p thread colBound
  change BitVec.ofNat 64 ((colWord p thread).toNat*4)=_
  rw [hc]
  congr 1
  omega

theorem input_x_pointer_closed (p : Params) (thread : ThreadCoord (geometry p))
    (rowBound : p.grid.y*p.block.y≤2^32) (j : Nat) :
    pointerAfter (p.arena.pointer 3+xRowBytes p thread) 4 j=
      elementAddress p 1 (row p thread*p.arena.d.toNat+j):=by
  rw [pointer_after_closed,x_row_bytes_closed p thread rowBound]
  change (p.arena.pointer 3+BitVec.ofNat 64 (4*(row p thread*p.arena.d.toNat)))+
    BitVec.ofNat 64 j*BitVec.ofNat 64 4=_
  rw [←BitVec.ofNat_mul,BitVec.add_assoc,←BitVec.ofNat_add]
  simp only [elementAddress,bufferPointer,bufferIndex]
  congr 2 <;> simp [Nat.mul_add,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm,Nat.add_comm]

theorem input_weight_pointer_closed (p : Params) (thread : ThreadCoord (geometry p))
    (grids : p.grid.z=2) (colBound : p.grid.x*p.block.x≤2^32) (j : Nat) :
    pointerAfter (selectedWeight p thread+columnBytes p thread) (strideBytes p) j=
      elementAddress p (weightBuffer p thread grids) (j*p.arena.h.toNat+col p thread):=by
  rw [pointer_after_closed,column_bytes_closed p thread colBound,stride_bytes_closed,
    selected_weight_buffer p thread grids]
  rw [←BitVec.ofNat_mul,BitVec.add_assoc,←BitVec.ofNat_add]
  simp only [elementAddress]
  congr 2 <;> simp [Nat.mul_add,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm,Nat.add_comm]

theorem weight_buffer_elements (p : Params) (thread : ThreadCoord (geometry p)) (grids : p.grid.z=2) :
    elements p (weightBuffer p thread grids)=p.arena.d.toNat*p.arena.h.toNat:=by
  have h:=(expert_word_nat p thread grids).2
  have possibilities : thread.block.z.val=0 ∨ thread.block.z.val=1:=by omega
  rcases possibilities with hz|hz <;> simp [elements,weightBuffer,hz]

#print axioms pointer_after_closed
#print axioms stride_bytes_closed
#print axioms x_row_bytes_closed
#print axioms column_bytes_closed
#print axioms input_x_pointer_closed
#print axioms input_weight_pointer_closed
#print axioms weight_buffer_elements
end MoEExperts
