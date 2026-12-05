import Kernels.AmpereTiledMatmul.WitnessSharedAccessProof

namespace AmpereTiledMatmul.Witness
open PTX.Model
open Verification
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

theorem a_destination_bounds (p : Params) (c : ActiveInput p) :
    ((sharedACopy p c.thread).setWidth 64).toNat%16=0 ∧
    ((sharedACopy p c.thread).setWidth 64).toNat+16≤768*p.warps := by
  rw [BitVec.toNat_setWidth_of_le (by decide),shared_a_copy_value p c.thread c.pre.fullWarps.2]
  have rankBound:=warp_rank_lt p c.thread
  have laneBound:=((geometry p).threadId c.thread).lane.isLt
  constructor <;> omega

theorem b_destination_bounds (p : Params) (c : ActiveInput p) :
    ((sharedBCopy p c.thread).setWidth 64).toNat%8=0 ∧
    ((sharedBCopy p c.thread).setWidth 64).toNat+8≤768*p.warps := by
  rw [BitVec.toNat_setWidth_of_le (by decide),shared_b_copy_value p c.thread c.pre.fullWarps.2]
  have rankBound:=warp_rank_lt p c.thread
  have laneBound:=((geometry p).threadId c.thread).lane.isLt
  constructor <;> omega

theorem a_write_access_exists (p : Params) (c : ActiveInput p) (slice : Fin (p.k.toNat/16)) :
    ∃ access : MemoryAccess SymbolicByte,
      MachineState.makeMemoryAccess (memory p) ((geometry p).threadId c.thread)
        .sharedCTA ((sharedACopy p c.thread).setWidth 64) (aPayload p c slice) 16=.ok access ∧
      access.footprint.space=.shared ((geometry p).threadId c.thread).cta ∧
      access.footprint.base=(sharedACopy p c.thread).setWidth 64 ∧
      access.footprint.size=16 ∧ HEq access.payload (aPayload p c slice).bytes :=
  shared_access_exists p c.thread c.pre.fullWarps.2 _ _
    (a_destination_bounds p c).1 (a_destination_bounds p c).2

theorem b_write_access_exists (p : Params) (c : ActiveInput p) (slice : Fin (p.k.toNat/16)) :
    ∃ access : MemoryAccess SymbolicByte,
      MachineState.makeMemoryAccess (memory p) ((geometry p).threadId c.thread)
        .sharedCTA ((sharedBCopy p c.thread).setWidth 64) (bPayload p c slice) 8=.ok access ∧
      access.footprint.space=.shared ((geometry p).threadId c.thread).cta ∧
      access.footprint.base=(sharedBCopy p c.thread).setWidth 64 ∧
      access.footprint.size=8 ∧ HEq access.payload (bPayload p c slice).bytes :=
  shared_access_exists p c.thread c.pre.fullWarps.2 _ _
    (b_destination_bounds p c).1 (b_destination_bounds p c).2

#print axioms a_destination_bounds
#print axioms b_destination_bounds
#print axioms a_write_access_exists
#print axioms b_write_access_exists
end AmpereTiledMatmul.Witness
