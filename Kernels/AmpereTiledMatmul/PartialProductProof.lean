import Kernels.AmpereTiledMatmul.AccumulationLinkProductProof
import Common.Proof.Values.FiniteRealSumRules

namespace AmpereTiledMatmul.Verification
open PTX.Model
open scoped BigOperators
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

def outputRow (p : Params) (initial : InitialMemory)
    (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat)
    (pre : Pre p initial a b) (thread : ThreadCoord (geometry p))
    (active : tileInactive p thread p.m p.n=false) (element : Fin 4) : Fin p.m.toNat :=
  ⟨outputRowIndex p thread element,(output_coordinates_in_bounds p initial a b pre thread active element).1⟩

def outputColumn (p : Params) (initial : InitialMemory)
    (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat)
    (pre : Pre p initial a b) (thread : ThreadCoord (geometry p))
    (active : tileInactive p thread p.m p.n=false) (element : Fin 4) : Fin p.n.toNat :=
  ⟨outputColumnIndex p thread element,(output_coordinates_in_bounds p initial a b pre thread active element).2⟩

/-- A mathematical summand, total outside K only for the finite-sum notation.
The executed slices below are proved inside K by the unchanged original Pre. -/
noncomputable def inputProductTerm (p : Params) (initial : InitialMemory)
    (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat)
    (pre : Pre p initial a b) (thread : ThreadCoord (geometry p))
    (active : tileInactive p thread p.m p.n=false) (element : Fin 4) (k : Nat) : ℝ :=
  if within : k<p.k.toNat then
    a (outputRow p initial a b pre thread active element) ⟨k,within⟩*
      b ⟨k,within⟩ (outputColumn p initial a b pre thread active element)
  else 0

noncomputable def partialProduct (p : Params) (initial : InitialMemory)
    (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat)
    (pre : Pre p initial a b) (thread : ThreadCoord (geometry p))
    (active : tileInactive p thread p.m p.n=false) (count : Nat) (element : Fin 4) : ℝ :=
  ∑ k∈Finset.range (16*count),inputProductTerm p initial a b pre thread active element k

theorem slice_product_eq_range (p : Params) (initial : InitialMemory)
    (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat)
    (pre : Pre p initial a b) (thread : ThreadCoord (geometry p))
    (active : tileInactive p thread p.m p.n=false) (slice : Nat) (before : slice<p.k.toNat/16) (element : Fin 4) :
    sliceProduct p initial a b pre thread active slice before element=
      ∑ k∈Finset.range 16,inputProductTerm p initial a b pre thread active element (16*slice+k) := by
  unfold sliceProduct
  calc
    _=realFinSum 16 (fun k=>inputProductTerm p initial a b pre thread active element (16*slice+k.val)):=by
      apply congrArg (realFinSum 16)
      funext k
      have bound:=input_slice_coordinate_bound p initial a b pre slice before k
      simp only [inputProductTerm,dif_pos bound,aInputTile,bInputTile,outputRow,outputColumn,
        outputRowIndex,outputColumnIndex]
    _=_:=realFinSum_eq_sum_range 16 (fun k=>inputProductTerm p initial a b pre thread active element (16*slice+k))

theorem partial_product_zero (p : Params) (initial : InitialMemory)
    (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat)
    (pre : Pre p initial a b) (thread : ThreadCoord (geometry p))
    (active : tileInactive p thread p.m p.n=false) (element : Fin 4) :
    partialProduct p initial a b pre thread active 0 element=0 := by
  simp [partialProduct]

theorem partial_product_step (p : Params) (initial : InitialMemory)
    (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat)
    (pre : Pre p initial a b) (thread : ThreadCoord (geometry p))
    (active : tileInactive p thread p.m p.n=false) (slice : Nat) (before : slice<p.k.toNat/16) (element : Fin 4) :
    partialProduct p initial a b pre thread active (slice+1) element=
      sliceProduct p initial a b pre thread active slice before element+
      partialProduct p initial a b pre thread active slice element := by
  have size : 16*(slice+1)=16*slice+16:=by omega
  unfold partialProduct
  rw [size,Finset.sum_range_add,slice_product_eq_range]
  ring

theorem partial_product_final (p : Params) (initial : InitialMemory)
    (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat)
    (pre : Pre p initial a b) (thread : ThreadCoord (geometry p))
    (active : tileInactive p thread p.m p.n=false) (element : Fin 4) :
    partialProduct p initial a b pre thread active (p.k.toNat/16) element=
      product p a b (outputRow p initial a b pre thread active element) (outputColumn p initial a b pre thread active element) := by
  have exactInner : 16*(p.k.toNat/16)=p.k.toNat:=by
    have remainder:=Nat.mod_eq_zero_of_dvd pre.innerDivisible
    have division:=Nat.mod_add_div p.k.toNat 16
    omega
  unfold partialProduct
  rw [exactInner,←Fin.sum_univ_eq_sum_range (inputProductTerm p initial a b pre thread active element) p.k.toNat]
  unfold product
  apply Finset.sum_congr rfl
  intro k _
  rw [inputProductTerm,dif_pos k.isLt]

#print axioms partial_product_step
#print axioms partial_product_final
end AmpereTiledMatmul.Verification
