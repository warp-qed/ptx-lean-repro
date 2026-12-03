import Kernels.MoEExperts.FinalEventsProof
import Kernels.MoEExperts.BufferAccessProof
namespace MoEExperts
open PTX.Model
set_option maxHeartbeats 3000000
set_option maxRecDepth 32768

theorem active_row_lt (p : Params) (thread : ThreadCoord (geometry p))
    (bound : p.grid.y*p.block.y≤2^32) (active : rowInactive p thread p.arena.n=false) :
    row p thread<p.arena.n.toNat := by
  have word : (rowWord p thread).toNat=row p thread := row_word_no_wrap p thread bound
  change decide (p.arena.n.toNat≤(rowWord p thread).toNat)=false at active
  have less:=of_decide_eq_false active
  omega
theorem active_col_lt (p : Params) (thread : ThreadCoord (geometry p))
    (bound : p.grid.x*p.block.x≤2^32) (active : colInactive p thread p.arena.h=false) :
    col p thread<p.arena.h.toNat := by
  have word : (colWord p thread).toNat=col p thread := col_word_no_wrap p thread bound
  change decide (p.arena.h.toNat≤(colWord p thread).toNat)=false at active
  have less:=of_decide_eq_false active
  omega

def expertIndex (p : Params) (thread : ThreadCoord (geometry p)) (grids : p.grid.z=2) : Fin 2 :=
  ⟨thread.block.z.val,(expert_word_nat p thread grids).2⟩
def outputBuffer (p : Params) (thread : ThreadCoord (geometry p)) (grids : p.grid.z=2) : Buffer :=
  ⟨4+thread.block.z.val,by have h:=(expert_word_nat p thread grids).2;omega⟩
def weightBuffer (p : Params) (thread : ThreadCoord (geometry p)) (grids : p.grid.z=2) : Buffer :=
  ⟨2+thread.block.z.val,by have h:=(expert_word_nat p thread grids).2;omega⟩

theorem selected_output_buffer (p : Params) (thread : ThreadCoord (geometry p)) (grids : p.grid.z=2) :
    selectedOutput p thread=bufferPointer p (outputBuffer p thread grids):=by
  have h:=(expert_word_nat p thread grids).2
  have possibilities : thread.block.z.val=0 ∨ thread.block.z.val=1:=by omega
  rcases possibilities with hz|hz <;>
    simp [selectedOutput,expertZero,expertWord,integerCompare,bufferPointer,bufferIndex,outputBuffer,hz]
theorem selected_weight_buffer (p : Params) (thread : ThreadCoord (geometry p)) (grids : p.grid.z=2) :
    selectedWeight p thread=bufferPointer p (weightBuffer p thread grids):=by
  have h:=(expert_word_nat p thread grids).2
  have possibilities : thread.block.z.val=0 ∨ thread.block.z.val=1:=by omega
  rcases possibilities with hz|hz <;>
    simp [selectedWeight,expertZero,expertWord,integerCompare,bufferPointer,bufferIndex,weightBuffer,hz]

theorem output_offset_closed (p : Params) (thread : ThreadCoord (geometry p))
    (rowBound : p.grid.y*p.block.y≤2^32) (colBound : p.grid.x*p.block.x≤2^32) :
    outputOffset (rowWord p thread) (colWord p thread) p.arena.h=
      BitVec.ofNat 64 (4*(row p thread*p.arena.h.toNat+col p thread)) := by
  have hr : (rowWord p thread).toNat=row p thread:=row_word_no_wrap p thread rowBound
  have hc : (colWord p thread).toNat=col p thread:=col_word_no_wrap p thread colBound
  have widened : (colWord p thread).setWidth 64=BitVec.ofNat 64 (col p thread) := by
    rw [←BitVec.ofNat_toNat,hc]
  have element : outputElement (rowWord p thread) (colWord p thread) p.arena.h=
      BitVec.ofNat 64 (row p thread*p.arena.h.toNat+col p thread) := by
    simp only [outputElement,integerWideProduct,Bool.false_eq_true,reduceIte]
    rw [hr,widened,←BitVec.ofNat_add]
  change outputElement (rowWord p thread) (colWord p thread) p.arena.h <<< (2 : Nat)=_
  rw [element,BitVec.shiftLeft_eq_mul_twoPow]
  change BitVec.ofNat 64 (row p thread*p.arena.h.toNat+col p thread)*BitVec.ofNat 64 4=_
  rw [←BitVec.ofNat_mul]
  congr 1
  omega

theorem matrix_cell_lt {rows cols r c : Nat} (hr : r<rows) (hc : c<cols) :
    r*cols+c<rows*cols := by
  calc
    r*cols+c<r*cols+cols:=Nat.add_lt_add_left hc _
    _=(r+1)*cols:=(Nat.succ_mul _ _).symm
    _≤rows*cols:=Nat.mul_le_mul_right cols hr

theorem active_output_cell_lt (p : Params) (thread : ThreadCoord (geometry p))
    (rowBound : p.grid.y*p.block.y≤2^32) (colBound : p.grid.x*p.block.x≤2^32)
    (activeRow : rowInactive p thread p.arena.n=false) (activeCol : colInactive p thread p.arena.h=false) :
    row p thread*p.arena.h.toNat+col p thread<p.arena.n.toNat*p.arena.h.toNat:=
  matrix_cell_lt (active_row_lt p thread rowBound activeRow) (active_col_lt p thread colBound activeCol)

theorem output_buffer_elements (p : Params) (thread : ThreadCoord (geometry p)) (grids : p.grid.z=2) :
    elements p (outputBuffer p thread grids)=p.arena.n.toNat*p.arena.h.toNat:=by
  have h:=(expert_word_nat p thread grids).2
  have possibilities : thread.block.z.val=0 ∨ thread.block.z.val=1:=by omega
  rcases possibilities with hz|hz <;> simp [elements,outputBuffer,hz]

theorem output_address_closed (p : Params) (thread : ThreadCoord (geometry p)) (grids : p.grid.z=2)
    (rowBound : p.grid.y*p.block.y≤2^32) (colBound : p.grid.x*p.block.x≤2^32) :
    outputAddress (rowWord p thread) (colWord p thread) p.arena.h (selectedOutput p thread)=
      elementAddress p (outputBuffer p thread grids) (row p thread*p.arena.h.toNat+col p thread):=by
  simp only [outputAddress,selected_output_buffer p thread grids,output_offset_closed p thread rowBound colBound]
  rfl

#print axioms active_row_lt
#print axioms active_col_lt
#print axioms selected_output_buffer
#print axioms selected_weight_buffer
#print axioms output_offset_closed
#print axioms matrix_cell_lt
#print axioms active_output_cell_lt
#print axioms output_buffer_elements
#print axioms output_address_closed
end MoEExperts
