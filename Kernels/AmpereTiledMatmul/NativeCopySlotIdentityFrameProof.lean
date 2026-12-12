import Kernels.AmpereTiledMatmul.NativeSharedCopyUniformityFrameProof
import Kernels.AmpereTiledMatmul.CopySlotIdentityProof

namespace AmpereTiledMatmul.NativeFrame
open PTX.Model Verification
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

/-- Actual overlapping same-slice producers are the same real asynchronous
event by original layout ownership and unchanged asyncSlots uniqueness. -/
theorem same_slice_overlapping_copy_ids_equal (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (larger : MemoryEnvironment) (e : ObservedExecution (extendedKernel p profile initial larger)) (w : ConsistencyWitness)
    (constraints : CandidateConstraints e w)
    (first second : ThreadCoord (geometry p)) (hw : p.warps≤32) (isB : Bool)
    (instruction firstId secondId : Nat) (firstEvent secondEvent : Event SymbolicByte)
    (firstAccess secondAccess : MemoryAccess SymbolicByte)
    (firstHere : (w.graph e).event? firstId=some firstEvent)
    (secondHere : (w.graph e).event? secondId=some secondEvent)
    (firstClass : SharedCopyWriteAt p first isB instruction firstEvent firstAccess)
    (secondClass : SharedCopyWriteAt p second isB instruction secondEvent secondAccess)
    (overlap : firstAccess.footprint.overlap secondAccess.footprint) : firstId=secondId := by
  have sameThread:=same_kind_copy_overlap_same_thread p first second hw isB instruction instruction
    firstEvent secondEvent firstAccess secondAccess firstClass secondClass overlap
  subst second
  exact (w.graph e).async_origin_identity_is_unique constraints.asyncSlots firstId secondId firstEvent secondEvent
    ((geometry p).threadId first) instruction 0 1 firstHere secondHere firstClass.1 secondClass.1

#print axioms same_slice_overlapping_copy_ids_equal
end AmpereTiledMatmul.NativeFrame
