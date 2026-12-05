import Kernels.AmpereTiledMatmul.ObservationDomainProof
import Kernels.AmpereTiledMatmul.OutputStoreTraceProof
import Kernels.AmpereTiledMatmul.GeometryProof

namespace AmpereTiledMatmul.Verification
open PTX.Model
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

def outputRowIndex (p : Params) (thread : ThreadCoord (geometry p)) (i : Fin 4) : Nat :=
  16*(tileIndex p thread/(p.n.toNat/8))+
    (mma16816C ((geometry p).threadId thread).lane i).row.val

def outputColumnIndex (p : Params) (thread : ThreadCoord (geometry p)) (i : Fin 4) : Nat :=
  8*(tileIndex p thread%(p.n.toNat/8))+
    (mma16816C ((geometry p).threadId thread).lane i).column.val

def outputElementIndex (p : Params) (thread : ThreadCoord (geometry p)) (i : Fin 4) : Nat :=
  outputRowIndex p thread i*p.n.toNat+outputColumnIndex p thread i

theorem active_tile_index_lt (p : Params) (thread : ThreadCoord (geometry p))
    (hw : p.warps≤32) (active : tileInactive p thread p.m p.n=false) :
    tileIndex p thread<tileCount p := by
  by_contra wrong
  have inactive:=(inactive_iff_tile_out_of_range p thread hw).mpr (by omega)
  rw [active] at inactive
  cases inactive

theorem active_tile_coordinate_bounds (p : Params) (thread : ThreadCoord (geometry p))
    (hw : p.warps≤32) (active : tileInactive p thread p.m p.n=false) :
    0<p.n.toNat/8 ∧
    tileIndex p thread/(p.n.toNat/8)<p.m.toNat/16 ∧
    tileIndex p thread%(p.n.toNat/8)<p.n.toNat/8 := by
  have bound:=active_tile_index_lt p thread hw active
  have columns : 0<p.n.toNat/8:=by
    by_contra wrong
    have zero : p.n.toNat/8=0:=by omega
    simp [tileCount,zero] at bound
  refine ⟨columns,?_,Nat.mod_lt _ columns⟩
  apply (Nat.div_lt_iff_lt_mul columns).mpr
  simpa [tileCount,Nat.mul_comm] using bound

/-- ISA fragment coordinates fit in the specified output matrix under the
original divisibility and active-tile conditions, including zero-sized launches
(which have no active tile). -/
theorem output_coordinates_in_bounds (p : Params) (initial : InitialMemory)
    (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat)
    (pre : Pre p initial a b) (thread : ThreadCoord (geometry p))
    (active : tileInactive p thread p.m p.n=false) (i : Fin 4) :
    outputRowIndex p thread i<p.m.toNat ∧ outputColumnIndex p thread i<p.n.toNat := by
  obtain ⟨columns,rowTile,columnTile⟩:=active_tile_coordinate_bounds p thread pre.fullWarps.2 active
  have exactRows : 16*(p.m.toNat/16)=p.m.toNat:=by
    have remainder:=Nat.mod_eq_zero_of_dvd pre.rowsDivisible
    have division:=Nat.mod_add_div p.m.toNat 16
    omega
  have exactColumns : 8*(p.n.toNat/8)=p.n.toNat:=by
    have remainder:=Nat.mod_eq_zero_of_dvd pre.colsDivisible
    have division:=Nat.mod_add_div p.n.toNat 8
    omega
  have localRow:=(mma16816C ((geometry p).threadId thread).lane i).row.isLt
  have localColumn:=(mma16816C ((geometry p).threadId thread).lane i).column.isLt
  dsimp only [outputRowIndex,outputColumnIndex]
  constructor <;> omega

theorem output_element_in_bounds (p : Params) (initial : InitialMemory)
    (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat)
    (pre : Pre p initial a b) (thread : ThreadCoord (geometry p))
    (active : tileInactive p thread p.m p.n=false) (i : Fin 4) :
    outputElementIndex p thread i<p.m.toNat*p.n.toNat := by
  obtain ⟨row,column⟩:=output_coordinates_in_bounds p initial a b pre thread active i
  calc
    outputElementIndex p thread i<
        outputRowIndex p thread i*p.n.toNat+p.n.toNat:=
      Nat.add_lt_add_left column _
    _=(outputRowIndex p thread i+1)*p.n.toNat:=by simp [Nat.add_mul]
    _≤p.m.toNat*p.n.toNat:=Nat.mul_le_mul_right _ (Nat.succ_le_of_lt row)

/-- Exact modular forms of the original wide tile-index division and shifts.
No unproved no-wrap claim is introduced for intermediate addresses. -/
theorem tile_row_word_closed (p : Params) (thread : ThreadCoord (geometry p))
    (hw : p.warps≤32) :
    tileRowWord p thread p.n=BitVec.ofNat 64 (16*(tileIndex p thread/(p.n.toNat/8))) := by
  have columns : (columns64 p.n).toNat=p.n.toNat/8:=by
    unfold columns64
    rw [BitVec.toNat_setWidth_of_le (by decide),col_tiles_word_value]
  change ((tileWord p thread).udiv (columns64 p.n)) <<< (4:Nat)=_
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft,BitVec.udiv_eq,BitVec.toNat_udiv,tile_word_value p thread hw,columns]
  simp [Nat.shiftLeft_eq,BitVec.toNat_ofNat,Nat.mul_comm]

theorem tile_column_word_closed (p : Params) (thread : ThreadCoord (geometry p))
    (hw : p.warps≤32) :
    tileColWord p thread p.n=BitVec.ofNat 64 (8*(tileIndex p thread%(p.n.toNat/8))) := by
  have columns : (columns64 p.n).toNat=p.n.toNat/8:=by
    unfold columns64
    rw [BitVec.toNat_setWidth_of_le (by decide),col_tiles_word_value]
  change ((tileWord p thread).umod (columns64 p.n)) <<< (3:Nat)=_
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft,BitVec.umod_eq,BitVec.toNat_umod,tile_word_value p thread hw,columns]
  simp [Nat.shiftLeft_eq,BitVec.toNat_ofNat,Nat.mul_comm]

theorem lane_output_offsets (lane : Fin 32) :
    (integerShift false false (BitVec.ofNat 32 lane.val) 2).toNat=lane.val/4 ∧
    (integerShift true false ((BitVec.ofNat 32 lane.val) &&& 3) 1).toNat=2*(lane.val%4) := by
  fin_cases lane <;> decide

theorem output_lane_values (p : Params) (thread : ThreadCoord (geometry p))
    (hw : p.warps≤32) :
    (outputLaneRow p thread).toNat=((geometry p).threadId thread).lane.val/4 ∧
    (outputLaneColumn p thread).toNat=2*(((geometry p).threadId thread).lane.val%4) := by
  constructor
  · rw [outputLaneRow,thread_lane_word p thread hw]
    exact (lane_output_offsets _).1
  · rw [outputLaneColumn,thread_lane_word p thread hw]
    exact (lane_output_offsets _).2

#print axioms active_tile_index_lt
#print axioms active_tile_coordinate_bounds
#print axioms output_coordinates_in_bounds
#print axioms output_element_in_bounds
#print axioms tile_row_word_closed
#print axioms tile_column_word_closed
#print axioms lane_output_offsets
#print axioms output_lane_values


private theorem output_widen32 (value : Word) :
    value.setWidth 64=BitVec.ofNat 64 value.toNat := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth_of_le (by decide),BitVec.toNat_ofNat]
  have small : value.toNat<2^64:=Nat.lt_of_lt_of_le value.isLt (by decide)
  exact (Nat.mod_eq_of_lt small).symm

theorem output_row_elements_closed (p : Params) (thread : ThreadCoord (geometry p))
    (hw : p.warps≤32) :
    outputRowElements p thread p.n=
      BitVec.ofNat 64 (outputRowIndex p thread 0*p.n.toNat) := by
  unfold outputRowElements
  rw [tile_row_word_closed p thread hw,output_widen32,output_widen32,
    (output_lane_values p thread hw).1,←BitVec.ofNat_add,←BitVec.ofNat_mul]
  congr 1

theorem output_column_elements_closed (p : Params) (thread : ThreadCoord (geometry p))
    (hw : p.warps≤32) :
    outputColumnElements p thread p.n=
      BitVec.ofNat 64 (outputColumnIndex p thread 0) := by
  unfold outputColumnElements
  rw [tile_column_word_closed p thread hw,output_widen32,
    (output_lane_values p thread hw).2,←BitVec.ofNat_add]
  congr 1

theorem output_first_address_closed (p : Params) (thread : ThreadCoord (geometry p))
    (hw : p.warps≤32) :
    outputFirstAddress p thread p.n p.c=
      p.c+BitVec.ofNat 64 (4*outputElementIndex p thread 0) := by
  unfold outputFirstAddress
  rw [output_row_elements_closed p thread hw,output_column_elements_closed p thread hw,
    ←BitVec.ofNat_add]
  change p.c+(BitVec.ofNat 64 (outputRowIndex p thread 0*p.n.toNat+
    outputColumnIndex p thread 0) <<< (2:Nat))=_
  rw [BitVec.shiftLeft_eq_mul_twoPow]
  change p.c+(BitVec.ofNat 64 (outputElementIndex p thread 0)*BitVec.ofNat 64 4)=_
  rw [←BitVec.ofNat_mul]
  congr 2
  omega

theorem output_second_address_closed (p : Params) (thread : ThreadCoord (geometry p))
    (hw : p.warps≤32) :
    outputSecondAddress p thread p.n p.c=
      p.c+BitVec.ofNat 64 (4*(outputElementIndex p thread 0+8*p.n.toNat)) := by
  unfold outputSecondAddress
  rw [output_first_address_closed p thread hw,output_widen32]
  change (p.c+BitVec.ofNat 64 (4*outputElementIndex p thread 0))+
    (BitVec.ofNat 64 p.n.toNat <<< (5:Nat))=_
  rw [BitVec.shiftLeft_eq_mul_twoPow]
  change (p.c+BitVec.ofNat 64 (4*outputElementIndex p thread 0))+
    (BitVec.ofNat 64 p.n.toNat*BitVec.ofNat 64 32)=_
  rw [←BitVec.ofNat_mul,BitVec.add_assoc,←BitVec.ofNat_add]
  congr 2
  omega

theorem output_element_split (p : Params) (thread : ThreadCoord (geometry p)) (i : Fin 4) :
    outputElementIndex p thread i=outputElementIndex p thread 0+
      8*p.n.toNat*(i.val/2)+i.val%2 := by
  fin_cases i <;>
    simp [outputElementIndex,outputRowIndex,outputColumnIndex,mma16816C,Nat.add_mul] <;> omega

/-- All four computed store pointers use the original launch C and the ISA's
actual accumulator fragment coordinates. Equality is modular; the next bound
obligation is what rules out wraparound under the original Pre. -/
theorem output_store_address_closed (p : Params) (thread : ThreadCoord (geometry p))
    (hw : p.warps≤32) (i : Fin 4) :
    outputStoreAddress p thread i=p.c+BitVec.ofNat 64 (4*outputElementIndex p thread i) := by
  fin_cases i
  · change outputFirstAddress p thread p.n p.c+(0#64)=_
    rw [BitVec.add_zero]
    exact output_first_address_closed p thread hw
  · change outputFirstAddress p thread p.n p.c+BitVec.ofNat 64 4=_
    rw [output_first_address_closed p thread hw,BitVec.add_assoc,←BitVec.ofNat_add]
    congr 2 <;>
      simp [outputElementIndex,outputRowIndex,outputColumnIndex,mma16816C,Nat.add_mul] <;> omega
  · change outputSecondAddress p thread p.n p.c+(0#64)=_
    rw [BitVec.add_zero,output_second_address_closed p thread hw]
    congr 2 <;>
      simp [outputElementIndex,outputRowIndex,outputColumnIndex,mma16816C,Nat.add_mul] <;> omega
  · change outputSecondAddress p thread p.n p.c+BitVec.ofNat 64 4=_
    rw [output_second_address_closed p thread hw,BitVec.add_assoc,←BitVec.ofNat_add]
    congr 2 <;>
      simp [outputElementIndex,outputRowIndex,outputColumnIndex,mma16816C,Nat.add_mul] <;> omega

#print axioms output_row_elements_closed
#print axioms output_column_elements_closed
#print axioms output_first_address_closed
#print axioms output_second_address_closed
#print axioms output_element_split
#print axioms output_store_address_closed



theorem output_store_address_nat (p : Params) (initial : InitialMemory)
    (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat)
    (pre : Pre p initial a b) (thread : ThreadCoord (geometry p))
    (active : tileInactive p thread p.m p.n=false) (i : Fin 4) :
    (outputStoreAddress p thread i).toNat=p.c.toNat+4*outputElementIndex p thread i ∧
    p.c.toNat+4*outputElementIndex p thread i+4≤2^64 := by
  have indexBound:=output_element_in_bounds p initial a b pre thread active i
  have noWrap:=pre.noWrap .c
  change p.c.toNat+4*(p.m.toNat*p.n.toNat)≤2^64 at noWrap
  have endBound : p.c.toNat+4*outputElementIndex p thread i+4≤2^64:=by omega
  have addressSmall : p.c.toNat+4*outputElementIndex p thread i<2^64:=by omega
  have offsetSmall : 4*outputElementIndex p thread i<2^64:=by omega
  refine ⟨?_,endBound⟩
  rw [output_store_address_closed p thread pre.fullWarps.2 i,BitVec.toNat_add,
    BitVec.toNat_ofNat,Nat.mod_eq_of_lt offsetSmall,Nat.mod_eq_of_lt addressSmall]

/-- Every byte of each actual computed output pointer resolves to C, under
the original buffer nonaliasing/no-wrap Pre. This excludes the old wrong-C
address escape without assuming an already-enabled memory model. -/
theorem output_store_byte_layout (p : Params) (initial : InitialMemory)
    (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat)
    (pre : Pre p initial a b) (thread : ThreadCoord (geometry p))
    (active : tileInactive p thread p.m p.n=false) (i : Fin 4) (byte : Fin 4) :
    (memory p).layout ⟨.global p.launch.device,outputStoreAddress p thread i+
      BitVec.ofNat 64 byte.val⟩=some ⟨2,4*outputElementIndex p thread i+byte.val⟩ := by
  have indexBound:=output_element_in_bounds p initial a b pre thread active i
  have byteBound:=byte.isLt
  have inside : 4*outputElementIndex p thread i+byte.val<4*(p.m.toNat*p.n.toNat):=by omega
  have address : outputStoreAddress p thread i+BitVec.ofNat 64 byte.val=
      BitVec.ofNat 64 (p.c.toNat+(4*outputElementIndex p thread i+byte.val)):=by
    calc
      _=p.c+(BitVec.ofNat 64 (4*outputElementIndex p thread i)+BitVec.ofNat 64 byte.val):=by
        rw [output_store_address_closed p thread pre.fullWarps.2 i,BitVec.add_assoc]
      _=p.c+BitVec.ofNat 64 (4*outputElementIndex p thread i+byte.val):=by
        rw [←BitVec.ofNat_add]
      _=BitVec.ofNat 64 p.c.toNat+BitVec.ofNat 64 (4*outputElementIndex p thread i+byte.val):=by
        rw [BitVec.ofNat_toNat,BitVec.setWidth_eq]
      _=BitVec.ofNat 64 (p.c.toNat+(4*outputElementIndex p thread i+byte.val)):=by
        exact (BitVec.ofNat_add _ _).symm
  rw [address]
  exact pre_buffer_layout p initial a b pre .c (4*outputElementIndex p thread i+byte.val) inside

#print axioms output_store_address_nat
#print axioms output_store_byte_layout

end AmpereTiledMatmul.Verification
