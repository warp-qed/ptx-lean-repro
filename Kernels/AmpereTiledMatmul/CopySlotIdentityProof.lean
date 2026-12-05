import Kernels.AmpereTiledMatmul.SharedCopyUniformityProof

namespace AmpereTiledMatmul.Verification
open PTX.Model
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

/-- Same-kind overlapping copy destinations identify one producer lane and
warp. Shared CTA identity follows from the actual virtual overlap. -/
theorem same_kind_copy_overlap_same_thread (p : Params)
    (first second : ThreadCoord (geometry p)) (hw : p.warps≤32) (isB : Bool)
    (firstInstruction secondInstruction : Nat) (firstEvent secondEvent : Event SymbolicByte)
    (firstAccess secondAccess : MemoryAccess SymbolicByte)
    (firstClass : SharedCopyWriteAt p first isB firstInstruction firstEvent firstAccess)
    (secondClass : SharedCopyWriteAt p second isB secondInstruction secondEvent secondAccess)
    (overlap : firstAccess.footprint.overlap secondAccess.footprint) : first=second := by
  have intervals:=Footprint.aligned_overlap_complete firstAccess.footprint secondAccess.footprint
    (firstClass.2.2.2.1.trans secondClass.2.2.2.1.symm)
    (classified_copy_aligned p first hw isB firstInstruction firstEvent firstAccess firstClass)
    (classified_copy_aligned p second hw isB secondInstruction secondEvent secondAccess secondClass)
    overlap
  have ctaEqual : ((geometry p).threadId first).cta=((geometry p).threadId second).cta:=
    MemorySpace.shared.inj (firstClass.2.2.1.symm.trans (intervals.1.trans secondClass.2.2.1))
  have bases:=congrArg BitVec.toNat intervals.2.1
  rw [classified_copy_base_toNat p first hw isB firstInstruction firstEvent firstAccess firstClass,
    classified_copy_base_toNat p second hw isB secondInstruction secondEvent secondAccess secondClass] at bases
  have firstLane:=((geometry p).threadId first).lane.isLt
  have secondLane:=((geometry p).threadId second).lane.isLt
  have coordinates : warpRank p first=warpRank p second ∧
      ((geometry p).threadId first).lane.val=((geometry p).threadId second).lane.val:=by
    cases isB <;> simp only [Bool.false_eq_true,reduceIte] at bases <;> (constructor <;> omega)
  have warpEqual : ((geometry p).threadId first).warp=((geometry p).threadId second).warp:=
    (thread_id_warp p first).trans (coordinates.1.trans (thread_id_warp p second).symm)
  have laneEqual : ((geometry p).threadId first).lane=((geometry p).threadId second).lane:=Fin.ext coordinates.2
  have idEqual : (geometry p).threadId first=(geometry p).threadId second:=by
    calc
      (geometry p).threadId first=
          ⟨((geometry p).threadId first).cta,((geometry p).threadId first).warp,((geometry p).threadId first).lane⟩:=rfl
      _=⟨((geometry p).threadId second).cta,((geometry p).threadId second).warp,((geometry p).threadId second).lane⟩:=by
        rw [ctaEqual,warpEqual,laneEqual]
      _=(geometry p).threadId second:=rfl
  exact (geometry p).threadId_injective idEqual

theorem same_slice_overlapping_copy_ids_equal (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (e : ObservedExecution (kernel p profile initial)) (w : ConsistencyWitness)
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

#print axioms same_kind_copy_overlap_same_thread
#print axioms same_slice_overlapping_copy_ids_equal
end AmpereTiledMatmul.Verification
