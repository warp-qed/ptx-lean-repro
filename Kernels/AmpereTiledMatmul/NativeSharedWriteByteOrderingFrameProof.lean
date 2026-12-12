import Kernels.AmpereTiledMatmul.NativeCopySlotIdentityFrameProof
import Kernels.AmpereTiledMatmul.NativeSharedWriteOrderingFrameProof
import Kernels.AmpereTiledMatmul.NativeSharedPhysicalFrameProof
import Kernels.AmpereTiledMatmul.SharedWriteByteOrderingProof

namespace AmpereTiledMatmul.NativeFrame
open PTX.Model Verification
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

/-- Same-slice overlapping writes are identical;different-slice writes have
actual byte/proxy cause after their real completion/publication protocol. -/
theorem classified_copy_overlap_footprints (p : Params) (g : ExecutionGraph SymbolicByte)
    (first second : ThreadCoord (geometry p)) (firstB secondB : Bool)
    (firstInstruction secondInstruction firstId secondId : Nat)
    (firstEvent secondEvent : Event SymbolicByte) (firstAccess secondAccess : MemoryAccess SymbolicByte)
    (firstHere : g.event? firstId=some firstEvent)
    (secondHere : g.event? secondId=some secondEvent)
    (firstClass : SharedCopyWriteAt p first firstB firstInstruction firstEvent firstAccess)
    (secondClass : SharedCopyWriteAt p second secondB secondInstruction secondEvent secondAccess)
    (overlap : g.toByteGraph.virtualOverlap firstId secondId) :
    firstAccess.footprint.overlap secondAccess.footprint := by
  obtain ⟨firstOperation,secondOperation,left,right,firstMemory,secondMemory,leftSelected,rightSelected,overlap⟩:=overlap
  have firstActual:=classified_copy_memory p g first firstB firstInstruction firstId firstEvent firstAccess firstHere firstClass
  have secondActual:=classified_copy_memory p g second secondB secondInstruction secondId secondEvent secondAccess secondHere secondClass
  have firstEq:=Option.some.inj (firstMemory.symm.trans firstActual)
  have secondEq:=Option.some.inj (secondMemory.symm.trans secondActual)
  rw [firstEq] at leftSelected
  rw [secondEq] at rightSelected
  have leftEq:=store_selected_access_unique ((geometry p).threadId first) firstAccess left leftSelected
  have rightEq:=store_selected_access_unique ((geometry p).threadId second) secondAccess right rightSelected
  simpa only [leftEq,rightEq] using overlap

/-- Same-slice copies of the same byte are one event. Different-slice copies
of that byte are ordered by actual completion, publication and later issue. -/
theorem classified_same_kind_writes_equal_or_cause (p : Params) (profile : MachineProfile)
    (initial : InitialMemory) (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat)
    (pre : Pre p initial a b)
    (larger : MemoryEnvironment) (extension : Source.NativeMemoryExtends (memory p) larger)
    (e : ObservedExecution (extendedKernel p profile initial larger)) (complete : e.execution.Complete)
    (w : ConsistencyWitness) (constraints : CandidateConstraints e w)
    (first second : ThreadCoord (geometry p))
    (firstActive : tileInactive p first p.m p.n=false) (secondActive : tileInactive p second p.m p.n=false)
    (firstSlice secondSlice : Nat) (firstBefore : firstSlice<p.k.toNat/16) (secondBefore : secondSlice<p.k.toNat/16)
    (isB : Bool) (firstId secondId : Nat) (firstEvent secondEvent : Event SymbolicByte)
    (firstAccess secondAccess : MemoryAccess SymbolicByte)
    (firstHere : (w.graph e).event? firstId=some firstEvent)
    (secondHere : (w.graph e).event? secondId=some secondEvent)
    (firstClass : SharedCopyWriteAt p first isB (75+15*firstSlice+(if isB then 4 else 3)) firstEvent firstAccess)
    (secondClass : SharedCopyWriteAt p second isB (75+15*secondSlice+(if isB then 4 else 3)) secondEvent secondAccess)
    (overlap : (w.graph e).toByteGraph.virtualOverlap firstId secondId)
    (byte : PhysicalByte) (firstValue secondValue : SymbolicByte)
    (firstPhysical : firstAccess.atPhysical larger.layout byte firstValue)
    (secondPhysical : secondAccess.atPhysical larger.layout byte secondValue) :
    firstId=secondId ∨ w.cause e byte firstId secondId ∨ w.cause e byte secondId firstId := by
  have footprints:=classified_copy_overlap_footprints p (w.graph e) first second isB isB _ _ firstId secondId
    firstEvent secondEvent firstAccess secondAccess firstHere secondHere firstClass secondClass overlap
  have sameThread:=same_kind_copy_overlap_same_thread p first second pre.fullWarps.2 isB _ _
    firstEvent secondEvent firstAccess secondAccess firstClass secondClass footprints
  have sameCTA:=congrArg (fun t : ThreadCoord (geometry p)=>((geometry p).threadId t).cta) sameThread
  by_cases sameSlice : firstSlice=secondSlice
  · subst secondSlice
    exact Or.inl (same_slice_overlapping_copy_ids_equal p profile initial larger e w constraints first second pre.fullWarps.2
      isB _ firstId secondId firstEvent secondEvent firstAccess secondAccess firstHere secondHere firstClass secondClass footprints)
  · have ordered : w.base e firstId secondId ∨ w.base e secondId firstId:=by
      rcases Nat.lt_or_gt_of_ne sameSlice with before | after
      · exact Or.inl (classified_shared_writes_different_slices_base p profile initial a b pre larger extension e complete w constraints
          first second firstActive secondActive sameCTA firstSlice secondSlice firstBefore secondBefore before
          isB isB firstId secondId firstEvent secondEvent firstAccess secondAccess firstHere secondHere firstClass secondClass)
      · exact Or.inr (classified_shared_writes_different_slices_base p profile initial a b pre larger extension e complete w constraints
          second first secondActive firstActive sameCTA.symm secondSlice firstSlice secondBefore firstBefore after
          isB isB secondId firstId secondEvent firstEvent secondAccess firstAccess secondHere firstHere secondClass firstClass)
    have firstMemory:=classified_copy_memory p (w.graph e) first isB _ firstId firstEvent firstAccess firstHere firstClass
    have secondMemory:=classified_copy_memory p (w.graph e) second isB _ secondId secondEvent secondAccess secondHere secondClass
    have secondSpace : secondAccess.footprint.space=.shared ((geometry p).threadId first).cta:=
      secondClass.2.2.1.trans (congrArg MemorySpace.shared sameCTA.symm)
    exact Or.inr (shared_byte_cause_of_ordered_accesses p profile initial a b pre larger extension e complete w constraints firstId secondId _ _
      firstAccess secondAccess ((geometry p).threadId first).cta byte firstValue secondValue
      firstMemory secondMemory (Or.inr rfl) (Or.inr rfl) firstClass.2.2.1 secondSpace
      firstPhysical secondPhysical rfl rfl ordered)

#print axioms classified_same_kind_writes_equal_or_cause
end AmpereTiledMatmul.NativeFrame
