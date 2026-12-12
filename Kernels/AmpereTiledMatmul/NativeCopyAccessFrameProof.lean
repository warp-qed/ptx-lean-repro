import Kernels.AmpereTiledMatmul.NativeActualMatrixReverseFrameProof
import Kernels.AmpereTiledMatmul.WitnessDestinationProof

namespace AmpereTiledMatmul.NativeFrame
open PTX.Model Verification
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

/- Reuse the original Pre's pointer/allocation arithmetic with ARBITRARY
actual copy payloads. ActiveInput here packages only Pre/thread/activation;
no chosen Oracle or initial-memory equality of the payload is used. -/

theorem a_copy_source_access (p : Params) (c : Witness.ActiveInput p)
    (slice : Fin (p.k.toNat/16)) (payload : EncodedScalar) (size : payload.size=16) :
    ∃ access,MachineState.makeMemoryAccess (memory p) ((geometry p).threadId c.thread) .global
      (pointerAt (aCopySource p c.thread p.n p.k p.a) slice.val) payload 16=.ok access := by
  obtain ⟨count,positive,bytes⟩:=payload
  change count=16 at size
  subst count
  obtain ⟨access,made,_⟩:=Witness.global_access_exists p c.thread
    (pointerAt (aCopySource p c.thread p.n p.k p.a) slice.val) ⟨16,positive,bytes⟩
    (Witness.a_source_aligned p c slice) (by
      rw [(Witness.a_source_nat_bound p c slice).1]
      exact (Witness.a_source_nat_bound p c slice).2) (by
      intro byte
      rw [a_copy_byte_layout p c.initial c.a c.b c.pre c.thread c.active slice.val slice.isLt byte]
      rfl)
  exact ⟨access,made⟩

theorem a_copy_destination_access (p : Params) (c : Witness.ActiveInput p)
    (payload : EncodedScalar) (size : payload.size=16) :
    ∃ access,MachineState.makeMemoryAccess (memory p) ((geometry p).threadId c.thread) .sharedCTA
      ((sharedACopy p c.thread).setWidth 64) payload 16=.ok access := by
  obtain ⟨count,positive,bytes⟩:=payload
  change count=16 at size
  subst count
  obtain ⟨access,made,_⟩:=Witness.shared_access_exists p c.thread c.pre.fullWarps.2
    ((sharedACopy p c.thread).setWidth 64) ⟨16,positive,bytes⟩
    (Witness.a_destination_bounds p c).1 (Witness.a_destination_bounds p c).2
  exact ⟨access,made⟩

theorem b_copy_source_access (p : Params) (c : Witness.ActiveInput p)
    (slice : Fin (p.k.toNat/16)) (payload : EncodedScalar) (size : payload.size=8) :
    ∃ access,MachineState.makeMemoryAccess (memory p) ((geometry p).threadId c.thread) .global
      (pointerAt (bCopySource p c.thread p.n p.k p.b) slice.val) payload 8=.ok access := by
  obtain ⟨count,positive,bytes⟩:=payload
  change count=8 at size
  subst count
  obtain ⟨access,made,_⟩:=Witness.global_access_exists p c.thread
    (pointerAt (bCopySource p c.thread p.n p.k p.b) slice.val) ⟨8,positive,bytes⟩
    (Witness.b_source_aligned p c slice) (by
      rw [(Witness.b_source_nat_bound p c slice).1]
      exact (Witness.b_source_nat_bound p c slice).2) (by
      intro byte
      rw [b_copy_byte_layout p c.initial c.a c.b c.pre c.thread c.active slice.val slice.isLt byte]
      rfl)
  exact ⟨access,made⟩

theorem b_copy_destination_access (p : Params) (c : Witness.ActiveInput p)
    (payload : EncodedScalar) (size : payload.size=8) :
    ∃ access,MachineState.makeMemoryAccess (memory p) ((geometry p).threadId c.thread) .sharedCTA
      ((sharedBCopy p c.thread).setWidth 64) payload 8=.ok access := by
  obtain ⟨count,positive,bytes⟩:=payload
  change count=8 at size
  subst count
  obtain ⟨access,made,_⟩:=Witness.shared_access_exists p c.thread c.pre.fullWarps.2
    ((sharedBCopy p c.thread).setWidth 64) ⟨8,positive,bytes⟩
    (Witness.b_destination_bounds p c).1 (Witness.b_destination_bounds p c).2
  exact ⟨access,made⟩

#print axioms a_copy_source_access
#print axioms b_copy_source_access
#print axioms a_copy_destination_access
#print axioms b_copy_destination_access
end AmpereTiledMatmul.NativeFrame
