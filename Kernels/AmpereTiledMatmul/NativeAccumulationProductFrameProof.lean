import Kernels.AmpereTiledMatmul.NativeAccumulationLinkProductFrameProof
import Kernels.AmpereTiledMatmul.PartialProductProof

namespace AmpereTiledMatmul.NativeFrame
open PTX.Model Verification
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

/-- Induction follows the actual history links. Each link's operand and
result facts came from the unified graph, rather than a chosen value oracle. -/
theorem accumulation_history_partial_product (p : Params) (profile : MachineProfile)
    (initial : InitialMemory) (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat)
    (pre : Pre p initial a b) (larger : MemoryEnvironment) (extension : Source.NativeMemoryExtends (memory p) larger)
    (e : ObservedExecution (extendedKernel p profile initial larger))
    (complete : e.execution.Complete)
    (w : ConsistencyWitness) (constraints : CandidateConstraints e w)
    (thread : ThreadCoord (geometry p)) (active : tileInactive p thread p.m p.n=false) :
    ∀ count,count≤p.k.toNat/16 → ∀ last,
      AccumulationHistory p profile initial larger extension e w thread 75 (fun _=>0) count last →
      ∀ element,last element=partialProduct p initial a b pre thread active count element := by
  intro count
  induction count with
  | zero=>
    intro _ last history element
    change last=(fun _=>0) at history
    rw [history]
    exact (partial_product_zero p initial a b pre thread active element).symm
  | succ count ih=>
    intro bound last history element
    obtain ⟨previous,previousHistory,link⟩:=history
    have single:=mma_link_step_original_tile p profile initial a b pre larger extension e complete w constraints
      thread active count (by omega) previous last link element
    rw [ih (by omega) previous previousHistory element] at single
    exact single.trans (partial_product_step p initial a b pre thread active count (by omega) element).symm

theorem accumulation_history_full_product (p : Params) (profile : MachineProfile)
    (initial : InitialMemory) (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat)
    (pre : Pre p initial a b) (larger : MemoryEnvironment) (extension : Source.NativeMemoryExtends (memory p) larger)
    (e : ObservedExecution (extendedKernel p profile initial larger))
    (complete : e.execution.Complete)
    (w : ConsistencyWitness) (constraints : CandidateConstraints e w)
    (thread : ThreadCoord (geometry p)) (active : tileInactive p thread p.m p.n=false)
    (last : Fin 4 → ℝ)
    (history : AccumulationHistory p profile initial larger extension e w thread 75 (fun _=>0) (p.k.toNat/16) last) :
    ∀ element,last element=
      product p a b (outputRow p initial a b pre thread active element) (outputColumn p initial a b pre thread active element) := by
  intro element
  exact (accumulation_history_partial_product p profile initial a b pre larger extension e complete w constraints
    thread active (p.k.toNat/16) (Nat.le_refl _) last history element).trans
    (partial_product_final p initial a b pre thread active element)

#print axioms accumulation_history_full_product
end AmpereTiledMatmul.NativeFrame
