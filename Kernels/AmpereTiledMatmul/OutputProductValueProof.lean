import Kernels.AmpereTiledMatmul.AccumulationProductProof

namespace AmpereTiledMatmul.Verification
open PTX.Model
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

noncomputable def outputProducts (p : Params) (initial : InitialMemory)
    (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat)
    (pre : Pre p initial a b) (thread : ThreadCoord (geometry p))
    (active : tileInactive p thread p.m p.n=false) : Fin 4 → ℝ :=
  fun element=>product p a b (outputRow p initial a b pre thread active element)
    (outputColumn p initial a b pre thread active element)

/-- The four actual source stores encode the original matrix product.
This is a derived fact about an arbitrary complete accepted execution. -/
theorem consistent_actual_output_products (p : Params) (profile : MachineProfile)
    (initial : InitialMemory) (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat)
    (pre : Pre p initial a b) (e : ObservedExecution (kernel p profile initial))
    (consistent : Consistent e) (complete : e.execution.Complete)
    (w : ConsistencyWitness) (constraints : CandidateConstraints e w)
    (thread : ThreadCoord (geometry p)) (active : tileInactive p thread p.m p.n=false) :
    ∀ i : Fin 4,OutputStoreData p thread (outputProducts p initial a b pre thread active) i
      (runState p profile thread (e.execution.oracle thread) (91+15*(p.k.toNat/16)+i.val))
      (runState p profile thread (e.execution.oracle thread) (91+15*(p.k.toNat/16)+i.val+1)) := by
  obtain ⟨last,_,_,stores,history⟩:=consistent_active_complete_output_trace p profile initial a b pre e consistent complete w constraints thread active
  have values:=accumulation_history_full_product p profile initial a b pre e consistent complete w constraints thread active last history
  have exactProduct : last=outputProducts p initial a b pre thread active:=funext values
  simpa only [exactProduct] using stores

#print axioms consistent_actual_output_products
end AmpereTiledMatmul.Verification
