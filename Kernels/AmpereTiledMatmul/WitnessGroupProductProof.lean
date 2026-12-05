import Kernels.AmpereTiledMatmul.WitnessGroupFragmentProof

namespace AmpereTiledMatmul.Witness
open PTX.Model
open Verification
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

theorem warp_peer_self (p : Params) (thread : ThreadCoord (geometry p)) :
    warpPeer p thread ((geometry p).threadId thread).lane=thread := by
  apply (geometry p).threadId_injective
  exact thread_id_equal_from_fields _ _
    (warp_peer_cta p thread ((geometry p).threadId thread).lane)
    (warp_peer_warp p thread ((geometry p).threadId thread).lane)
    (warp_peer_lane p thread ((geometry p).threadId thread).lane)

theorem source_group_accumulator_self (p : Params) (profile : MachineProfile)
    (c : ActiveInput p) (slice : Fin (p.k.toNat/16)) (element : Fin 4) :
    ((sourceMmaGroup p profile c slice).record ((geometry p).threadId c.thread).lane).accumulator element=
      partialProduct p c.initial c.a c.b c.pre c.thread c.active slice.val element := by
  simp only [sourceMmaGroup,sourceMmaRecord,MachineState.MmaData.record,sliceMmaData,
    peerInput,warp_peer_self]

/-- The chosen results satisfy the ORIGINAL generic matrix-product formula
for the constructed actual 32-lane group. Universal protocol quantification
over arbitrary graph records/groups is still a separate obligation. -/
theorem source_group_result (p : Params) (profile : MachineProfile)
    (c : ActiveInput p) (slice : Fin (p.k.toNat/16)) (element : Fin 4) :
    (sourceMmaRecord p profile c slice).result element=
      mma16816Expected (sourceMmaGroup p profile c slice).record
        ((geometry p).threadId c.thread).lane element := by
  change partialProduct p c.initial c.a c.b c.pre c.thread c.active (slice.val+1) element=_
  rw [partial_product_step p c.initial c.a c.b c.pre c.thread c.active slice.val slice.isLt element]
  simp only [mma16816Expected,
    mma16816AValue_of_fragments (sourceMmaGroup p profile c slice).record
      (aInputTile p c.initial c.a c.b c.pre c.thread c.active slice.val slice.isLt)
      (fun lane fragment=>source_group_a_fragment p profile c slice lane fragment),
    mma16816BValue_of_fragments (sourceMmaGroup p profile c slice).record
      (bInputTile p c.initial c.a c.b c.pre c.thread c.active slice.val slice.isLt)
      (fun lane fragment=>source_group_b_fragment p profile c slice lane fragment),
    source_group_accumulator_self p profile c slice element]
  rfl

#print axioms warp_peer_self
#print axioms source_group_accumulator_self
#print axioms source_group_result
end AmpereTiledMatmul.Witness
