import Kernels.HopperMatmulParam.Kernel
namespace HopperMatmulParam
open PTX.Model

theorem a_map_valid (p : Params) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b) :
    (aMap p).valid := by
  have hT:=pre.atLeastTwoSlices
  have hK:=pre.coordinateRange
  have aligned:=pre.aligned .a
  change p.a.toNat%16=0 at aligned
  simp only [aMap,tileMap,TensorMap2D.valid,TensorElementType.bytes,
    tensorSwizzleWidth]
  refine ⟨aligned,?_,?_,by decide,by decide,?_,?_,?_,by decide,by decide,
    by decide,by decide,by decide,by decide,by decide,?_⟩
  all_goals first | omega | (unfold inner at *;omega) | decide

theorem b_map_valid (p : Params) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b) :
    (bMap p).valid := by
  have hT:=pre.atLeastTwoSlices
  have hK:=pre.coordinateRange
  have aligned:=pre.aligned .b
  change p.b.toNat%16=0 at aligned
  simp only [bMap,tileMap,TensorMap2D.valid,TensorElementType.bytes,
    tensorSwizzleWidth]
  refine ⟨aligned,?_,?_,by decide,by decide,?_,?_,?_,by decide,by decide,
    by decide,by decide,by decide,by decide,by decide,?_⟩
  all_goals first | omega | (unfold inner at *;omega) | decide

theorem transfer_bytes (p : Params) :
    (aMap p).transferBytes=2048 ∧ (bMap p).transferBytes=256 := by
  simp [aMap,bMap,tileMap,TensorMap2D.transferBytes,TensorMap2D.elements,
    TensorMap2D.rows,TensorElementType.bytes]

theorem combined_transaction_bytes (p : Params) :
    (aMap p).transferBytes+(bMap p).transferBytes=2304 := by
  simp [aMap,bMap,tileMap,TensorMap2D.transferBytes,TensorMap2D.elements,
    TensorMap2D.rows,TensorElementType.bytes]

theorem a_source_element (p : Params) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (slice : Nat) (sliceBound : slice<p.slices.toNat)
    (row : Fin 64) (column : Fin 16) :
    (aMap p).sourceByte (16*slice) 0 column.val row.val =
      some (p.a.toNat+2*(row.val*inner p+(16*slice+column.val))) := by
  have hcol : 16*slice+column.val< inner p := by
    unfold inner
    omega
  unfold aMap tileMap TensorMap2D.sourceByte
  simp only [TensorElementType.bytes]
  have bounds : 0≤(16*(slice:Int)+(column.val:Int)) ∧
      (16*(slice:Int)+(column.val:Int))<(inner p:Int) ∧
      0≤(row.val:Int) ∧ (row.val:Int)<((64:Nat):Int) := by omega
  simp only [Int.zero_add,Int.natCast_zero,Int.natCast_one,Int.mul_one]
  rw [if_pos bounds]
  have hx : (16*(slice:Int)+(column.val:Int)).toNat=16*slice+column.val := by omega
  rw [hx]
  simp only [Int.toNat_natCast]
  congr 1
  simp [Nat.mul_add,Nat.add_mul,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm,
    Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]

theorem b_source_element (p : Params) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (slice : Nat) (sliceBound : slice<p.slices.toNat)
    (column : Fin 8) (k : Fin 16) :
    (bMap p).sourceByte (16*slice) 0 k.val column.val =
      some (p.b.toNat+2*(column.val*inner p+(16*slice+k.val))) := by
  have hk : 16*slice+k.val< inner p := by unfold inner;omega
  unfold bMap tileMap TensorMap2D.sourceByte
  simp only [TensorElementType.bytes]
  have bounds : 0≤(16*(slice:Int)+(k.val:Int)) ∧
      (16*(slice:Int)+(k.val:Int))<(inner p:Int) ∧
      0≤(column.val:Int) ∧ (column.val:Int)<((8:Nat):Int) := by omega
  simp only [Int.zero_add,Int.natCast_zero,Int.natCast_one,Int.mul_one]
  rw [if_pos bounds]
  have hx : (16*(slice:Int)+(k.val:Int)).toNat=16*slice+k.val := by omega
  rw [hx]
  simp only [Int.toNat_natCast]
  congr 1
  simp [Nat.mul_add,Nat.add_mul,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm,
    Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]

#print axioms a_map_valid
#print axioms b_map_valid
#print axioms transfer_bytes
#print axioms combined_transaction_bytes
#print axioms a_source_element
#print axioms b_source_element
end HopperMatmulParam
