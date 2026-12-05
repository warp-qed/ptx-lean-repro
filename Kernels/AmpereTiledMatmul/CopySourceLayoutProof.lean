import Kernels.AmpereTiledMatmul.OutputLayoutProof

namespace AmpereTiledMatmul.Verification
open PTX.Model
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

def aCopyStartElement (p : Params) (thread : ThreadCoord (geometry p)) : Nat :=
  (16*(tileIndex p thread/(p.n.toNat/8))+((geometry p).threadId thread).lane.val/2)*p.k.toNat+
    8*(((geometry p).threadId thread).lane.val%2)

def bCopyStartElement (p : Params) (thread : ThreadCoord (geometry p)) : Nat :=
  (8*(tileIndex p thread%(p.n.toNat/8))+((geometry p).threadId thread).lane.val/4)*p.k.toNat+
    4*(((geometry p).threadId thread).lane.val%4)

def aCopyByteOffset (p : Params) (thread : ThreadCoord (geometry p)) (slice : Nat) (byte : Fin 16) : Nat :=
  2*(aCopyStartElement p thread+16*slice)+byte.val
def bCopyByteOffset (p : Params) (thread : ThreadCoord (geometry p)) (slice : Nat) (byte : Fin 8) : Nat :=
  2*(bCopyStartElement p thread+16*slice)+byte.val

theorem lane_copy_offsets (lane : Fin 32) :
    (integerShift false false (BitVec.ofNat 32 lane.val) 1).toNat=lane.val/2 ∧
    (integerShift true false ((BitVec.ofNat 32 lane.val) &&& 1) 3).toNat=8*(lane.val%2) ∧
    (integerShift false false (BitVec.ofNat 32 lane.val) 2).toNat=lane.val/4 ∧
    (integerShift true false ((BitVec.ofNat 32 lane.val) &&& 3) 2).toNat=4*(lane.val%4) := by
  fin_cases lane <;> decide

theorem copy_lane_values (p : Params) (thread : ThreadCoord (geometry p)) (hw : p.warps≤32) :
    (laneARow p thread).toNat=((geometry p).threadId thread).lane.val/2 ∧
    (laneAColumn p thread).toNat=8*(((geometry p).threadId thread).lane.val%2) ∧
    (laneBColumn p thread).toNat=((geometry p).threadId thread).lane.val/4 ∧
    (laneBRow p thread).toNat=4*(((geometry p).threadId thread).lane.val%4) := by
  simpa only [laneARow,laneAColumn,laneBColumn,laneBRow,thread_lane_word p thread hw] using
    lane_copy_offsets ((geometry p).threadId thread).lane

private theorem copy_widen32 (value : Word) :
    value.setWidth 64=BitVec.ofNat 64 value.toNat :=
  (BitVec.ofNat_toNat 64 value).symm

theorem a_copy_elements_closed (p : Params) (thread : ThreadCoord (geometry p)) (hw : p.warps≤32) :
    aCopyElements p thread p.n p.k=BitVec.ofNat 64 (aCopyStartElement p thread) := by
  unfold aCopyElements
  rw [tile_row_word_closed p thread hw,copy_widen32,copy_widen32,copy_widen32,
    (copy_lane_values p thread hw).1,(copy_lane_values p thread hw).2.1,
    ←BitVec.ofNat_add,←BitVec.ofNat_mul,←BitVec.ofNat_add]
  rfl

theorem b_copy_elements_closed (p : Params) (thread : ThreadCoord (geometry p)) (hw : p.warps≤32) :
    bCopyElements p thread p.n p.k=BitVec.ofNat 64 (bCopyStartElement p thread) := by
  unfold bCopyElements
  rw [tile_column_word_closed p thread hw,copy_widen32,copy_widen32,copy_widen32,
    (copy_lane_values p thread hw).2.2.1,(copy_lane_values p thread hw).2.2.2,
    ←BitVec.ofNat_add,←BitVec.ofNat_mul,←BitVec.ofNat_add]
  rfl

theorem a_copy_source_closed (p : Params) (thread : ThreadCoord (geometry p)) (hw : p.warps≤32) :
    aCopySource p thread p.n p.k p.a=p.a+BitVec.ofNat 64 (2*aCopyStartElement p thread) := by
  unfold aCopySource
  rw [a_copy_elements_closed p thread hw]
  change p.a+(BitVec.ofNat 64 (aCopyStartElement p thread) <<< (1:Nat))=_
  rw [BitVec.shiftLeft_eq_mul_twoPow]
  change p.a+(BitVec.ofNat 64 (aCopyStartElement p thread)*BitVec.ofNat 64 2)=_
  rw [←BitVec.ofNat_mul]
  congr 2
  omega

theorem b_copy_source_closed (p : Params) (thread : ThreadCoord (geometry p)) (hw : p.warps≤32) :
    bCopySource p thread p.n p.k p.b=p.b+BitVec.ofNat 64 (2*bCopyStartElement p thread) := by
  unfold bCopySource
  rw [b_copy_elements_closed p thread hw]
  change p.b+(BitVec.ofNat 64 (bCopyStartElement p thread) <<< (1:Nat))=_
  rw [BitVec.shiftLeft_eq_mul_twoPow]
  change p.b+(BitVec.ofNat 64 (bCopyStartElement p thread)*BitVec.ofNat 64 2)=_
  rw [←BitVec.ofNat_mul]
  congr 2
  omega

theorem a_copy_byte_pointer_closed (p : Params) (thread : ThreadCoord (geometry p))
    (hw : p.warps≤32) (slice : Nat) (byte : Fin 16) :
    pointerAt (aCopySource p thread p.n p.k p.a) slice+BitVec.ofNat 64 byte.val=
      p.a+BitVec.ofNat 64 (aCopyByteOffset p thread slice byte) := by
  rw [pointer_at_closed,a_copy_source_closed p thread hw]
  simp only [BitVec.add_assoc,←BitVec.ofNat_add]
  congr 2
  unfold aCopyByteOffset
  omega

theorem b_copy_byte_pointer_closed (p : Params) (thread : ThreadCoord (geometry p))
    (hw : p.warps≤32) (slice : Nat) (byte : Fin 8) :
    pointerAt (bCopySource p thread p.n p.k p.b) slice+BitVec.ofNat 64 byte.val=
      p.b+BitVec.ofNat 64 (bCopyByteOffset p thread slice byte) := by
  rw [pointer_at_closed,b_copy_source_closed p thread hw]
  simp only [BitVec.add_assoc,←BitVec.ofNat_add]
  congr 2
  unfold bCopyByteOffset
  omega


theorem copy_outer_coordinates_in_bounds (p : Params) (initial : InitialMemory)
    (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat)
    (pre : Pre p initial a b) (thread : ThreadCoord (geometry p))
    (active : tileInactive p thread p.m p.n=false) :
    16*(tileIndex p thread/(p.n.toNat/8))+((geometry p).threadId thread).lane.val/2<p.m.toNat ∧
    8*(tileIndex p thread%(p.n.toNat/8))+((geometry p).threadId thread).lane.val/4<p.n.toNat := by
  obtain ⟨_,rowTile,columnTile⟩:=active_tile_coordinate_bounds p thread pre.fullWarps.2 active
  have exactRows : 16*(p.m.toNat/16)=p.m.toNat:=by
    have remainder:=Nat.mod_eq_zero_of_dvd pre.rowsDivisible
    have division:=Nat.mod_add_div p.m.toNat 16
    omega
  have exactColumns : 8*(p.n.toNat/8)=p.n.toNat:=by
    have remainder:=Nat.mod_eq_zero_of_dvd pre.colsDivisible
    have division:=Nat.mod_add_div p.n.toNat 8
    omega
  have laneBound:=((geometry p).threadId thread).lane.isLt
  constructor <;> omega

theorem a_copy_byte_offset_bound (p : Params) (initial : InitialMemory)
    (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat)
    (pre : Pre p initial a b) (thread : ThreadCoord (geometry p))
    (active : tileInactive p thread p.m p.n=false) (slice : Nat)
    (before : slice<p.k.toNat/16) (byte : Fin 16) :
    aCopyByteOffset p thread slice byte<2*(p.m.toNat*p.k.toNat) := by
  let row:=16*(tileIndex p thread/(p.n.toNat/8))+((geometry p).threadId thread).lane.val/2
  let inner:=8*(((geometry p).threadId thread).lane.val%2)+16*slice
  have rowBound : row<p.m.toNat:=
    (copy_outer_coordinates_in_bounds p initial a b pre thread active).1
  have innerBound : 2*inner+byte.val<2*p.k.toNat:=by
    have byteBound:=byte.isLt
    dsimp only [inner]
    omega
  have rowStep:=(Nat.mul_le_mul_right p.k.toNat (Nat.succ_le_of_lt rowBound))
  calc
    aCopyByteOffset p thread slice byte=2*(row*p.k.toNat)+(2*inner+byte.val):=by
      unfold aCopyByteOffset aCopyStartElement
      dsimp only [row,inner]
      omega
    _<2*(row*p.k.toNat)+2*p.k.toNat:=Nat.add_lt_add_left innerBound _
    _=2*((row+1)*p.k.toNat):=by ring
    _≤2*(p.m.toNat*p.k.toNat):=Nat.mul_le_mul_left 2 rowStep

theorem b_copy_byte_offset_bound (p : Params) (initial : InitialMemory)
    (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat)
    (pre : Pre p initial a b) (thread : ThreadCoord (geometry p))
    (active : tileInactive p thread p.m p.n=false) (slice : Nat)
    (before : slice<p.k.toNat/16) (byte : Fin 8) :
    bCopyByteOffset p thread slice byte<2*(p.k.toNat*p.n.toNat) := by
  let column:=8*(tileIndex p thread%(p.n.toNat/8))+((geometry p).threadId thread).lane.val/4
  let inner:=4*(((geometry p).threadId thread).lane.val%4)+16*slice
  have columnBound : column<p.n.toNat:=
    (copy_outer_coordinates_in_bounds p initial a b pre thread active).2
  have innerBound : 2*inner+byte.val<2*p.k.toNat:=by
    have byteBound:=byte.isLt
    dsimp only [inner]
    omega
  have columnStep:=(Nat.mul_le_mul_right p.k.toNat (Nat.succ_le_of_lt columnBound))
  calc
    bCopyByteOffset p thread slice byte=2*(column*p.k.toNat)+(2*inner+byte.val):=by
      unfold bCopyByteOffset bCopyStartElement
      dsimp only [column,inner]
      omega
    _<2*(column*p.k.toNat)+2*p.k.toNat:=Nat.add_lt_add_left innerBound _
    _=2*((column+1)*p.k.toNat):=by ring
    _≤2*(p.n.toNat*p.k.toNat):=Nat.mul_le_mul_left 2 columnStep
    _=2*(p.k.toNat*p.n.toNat):=by rw [Nat.mul_comm p.n.toNat p.k.toNat]

/-- The whole 16-byte A source resolves into A in every active K slice. -/
theorem a_copy_byte_layout (p : Params) (initial : InitialMemory)
    (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat)
    (pre : Pre p initial a b) (thread : ThreadCoord (geometry p))
    (active : tileInactive p thread p.m p.n=false) (slice : Nat)
    (before : slice<p.k.toNat/16) (byte : Fin 16) :
    (memory p).layout ⟨.global p.launch.device,
      pointerAt (aCopySource p thread p.n p.k p.a) slice+BitVec.ofNat 64 byte.val⟩=
        some ⟨0,aCopyByteOffset p thread slice byte⟩ := by
  have address :
      pointerAt (aCopySource p thread p.n p.k p.a) slice+BitVec.ofNat 64 byte.val=
      BitVec.ofNat 64 (p.a.toNat+aCopyByteOffset p thread slice byte):=by
    calc
      _=p.a+BitVec.ofNat 64 (aCopyByteOffset p thread slice byte):=
        a_copy_byte_pointer_closed p thread pre.fullWarps.2 slice byte
      _=BitVec.ofNat 64 p.a.toNat+BitVec.ofNat 64 (aCopyByteOffset p thread slice byte):=by
        rw [BitVec.ofNat_toNat,BitVec.setWidth_eq]
      _=BitVec.ofNat 64 (p.a.toNat+aCopyByteOffset p thread slice byte):=
        (BitVec.ofNat_add _ _).symm
  rw [address]
  exact pre_buffer_layout p initial a b pre .a _ (a_copy_byte_offset_bound p initial a b pre thread active slice before byte)

/-- The whole 8-byte B source resolves into column-major B in every slice. -/
theorem b_copy_byte_layout (p : Params) (initial : InitialMemory)
    (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat)
    (pre : Pre p initial a b) (thread : ThreadCoord (geometry p))
    (active : tileInactive p thread p.m p.n=false) (slice : Nat)
    (before : slice<p.k.toNat/16) (byte : Fin 8) :
    (memory p).layout ⟨.global p.launch.device,
      pointerAt (bCopySource p thread p.n p.k p.b) slice+BitVec.ofNat 64 byte.val⟩=
        some ⟨1,bCopyByteOffset p thread slice byte⟩ := by
  have address :
      pointerAt (bCopySource p thread p.n p.k p.b) slice+BitVec.ofNat 64 byte.val=
      BitVec.ofNat 64 (p.b.toNat+bCopyByteOffset p thread slice byte):=by
    calc
      _=p.b+BitVec.ofNat 64 (bCopyByteOffset p thread slice byte):=
        b_copy_byte_pointer_closed p thread pre.fullWarps.2 slice byte
      _=BitVec.ofNat 64 p.b.toNat+BitVec.ofNat 64 (bCopyByteOffset p thread slice byte):=by
        rw [BitVec.ofNat_toNat,BitVec.setWidth_eq]
      _=BitVec.ofNat 64 (p.b.toNat+bCopyByteOffset p thread slice byte):=
        (BitVec.ofNat_add _ _).symm
  rw [address]
  exact pre_buffer_layout p initial a b pre .b _ (b_copy_byte_offset_bound p initial a b pre thread active slice before byte)

#print axioms lane_copy_offsets
#print axioms copy_lane_values
#print axioms a_copy_elements_closed
#print axioms b_copy_elements_closed
#print axioms a_copy_source_closed
#print axioms b_copy_source_closed
#print axioms a_copy_byte_pointer_closed
#print axioms b_copy_byte_pointer_closed
#print axioms copy_outer_coordinates_in_bounds
#print axioms a_copy_byte_offset_bound
#print axioms b_copy_byte_offset_bound
#print axioms a_copy_byte_layout
#print axioms b_copy_byte_layout
end AmpereTiledMatmul.Verification
