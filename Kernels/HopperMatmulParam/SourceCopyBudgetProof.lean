import Kernels.HopperMatmulParam.SourceBulkCompletionCoverageProof
namespace HopperMatmulParam
open PTX.Model
set_option maxHeartbeats 4000000

/-- Exactly two source copies per generation of one physical stage.
The first component retains the original tile number. -/
def stageCopyKeys (stage : Fin 2) (phases : Nat) : Finset (Nat×Fin 2) :=
  ((Finset.range phases).image (fun phase=>2*phase+stage.val)) ×ˢ Finset.univ

theorem stage_copy_key_mem (stage : Fin 2) (phases tile : Nat) (role : Fin 2) :
    (tile,role)∈stageCopyKeys stage phases ↔
      ∃ phase,phase<phases ∧ tile=2*phase+stage.val := by
  simp only [stageCopyKeys,Finset.mem_product,Finset.mem_image,Finset.mem_range,
    Finset.mem_univ,and_true]
  constructor
  · rintro ⟨phase,inside,equal⟩
    exact ⟨phase,inside,equal.symm⟩
  · rintro ⟨phase,inside,equal⟩
    exact ⟨phase,inside,equal.symm⟩

theorem stage_copy_budget (stage : Fin 2) (phases : Nat) :
    (∑ site∈stageCopyKeys stage phases,roleTransferBytes site.2)=2304*phases := by
  have roles : (∑ role : Fin 2,roleTransferBytes role)=2304 := by decide
  have injective : Function.Injective (fun phase : Nat=>2*phase+stage.val) := by
    intro first second equal
    change 2*first+stage.val=2*second+stage.val at equal
    omega
  rw [stageCopyKeys,Finset.sum_product]
  simp only [Prod.snd,roles,Finset.sum_const]
  rw [Finset.card_image_of_injective _ injective,Finset.card_range]
  simp [nsmul_eq_mul,Nat.mul_comm]

#print axioms stage_copy_key_mem
#print axioms stage_copy_budget
end HopperMatmulParam
