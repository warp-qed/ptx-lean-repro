import Kernels.AmpereTiledMatmul.NativeMmaGenerationAlignmentFrameProof

namespace AmpereTiledMatmul.NativeFrame
open PTX.Model Verification
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

theorem consistent_same_slice_mma_generations (p : Params) (profile : MachineProfile)
    (initial : InitialMemory) (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat)
    (pre : Pre p initial a b) (larger : MemoryEnvironment) (extension : Source.NativeMemoryExtends (memory p) larger)
    (e : ObservedExecution (extendedKernel p profile initial larger))
    (complete : e.execution.Complete)
    (w : ConsistencyWitness) (constraints : CandidateConstraints e w)
    (first second : ThreadCoord (geometry p))
    (firstActive : tileInactive p first p.m p.n=false) (secondActive : tileInactive p second p.m p.n=false)
    (sameCTA : ((geometry p).threadId first).cta=((geometry p).threadId second).cta)
    (sameWarp : ((geometry p).threadId first).warp=((geometry p).threadId second).warp)
    (slice : Nat) (before : slice<p.k.toNat/16) :
    mmaPointGeneration (w.graph e) w.mma ⟨(geometry p).threadId first,85+15*slice,0,0⟩=
      mmaPointGeneration (w.graph e) w.mma ⟨(geometry p).threadId second,85+15*slice,0,0⟩ := by
  have lists:=consistent_source_mma_generation_lists_equal p profile initial a b pre larger extension e complete w constraints
    first second firstActive secondActive sameCTA sameWarp
  have nth:=congrArg (fun values : List Nat=>values[slice]?) lists
  simpa [sourceMmaGenerationList,before] using nth

/-- Matching labels of two actual warp members identify the SAME source K
slice, by strict sequence order and complete finite event inventories. -/
theorem matched_mma_slices_equal (p : Params) (profile : MachineProfile)
    (initial : InitialMemory) (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat)
    (pre : Pre p initial a b) (larger : MemoryEnvironment) (extension : Source.NativeMemoryExtends (memory p) larger)
    (e : ObservedExecution (extendedKernel p profile initial larger))
    (complete : e.execution.Complete)
    (w : ConsistencyWitness) (constraints : CandidateConstraints e w)
    (first second : ThreadCoord (geometry p))
    (firstActive : tileInactive p first p.m p.n=false) (secondActive : tileInactive p second p.m p.n=false)
    (sameCTA : ((geometry p).threadId first).cta=((geometry p).threadId second).cta)
    (sameWarp : ((geometry p).threadId first).warp=((geometry p).threadId second).warp)
    (firstSlice secondSlice : Nat) (firstBound : firstSlice<p.k.toNat/16) (secondBound : secondSlice<p.k.toNat/16)
    (firstId secondId : Nat) (firstRecord secondRecord : Mma16816Record)
    (firstHere : (w.graph e).mma16816? firstId=some
      (⟨(geometry p).threadId first,85+15*firstSlice,0,0⟩,firstRecord))
    (secondHere : (w.graph e).mma16816? secondId=some
      (⟨(geometry p).threadId second,85+15*secondSlice,0,0⟩,secondRecord))
    (sameGeneration : w.mma.generation firstId=w.mma.generation secondId) : firstSlice=secondSlice := by
  have firstLabel:=mma_generation_of_actual (w.graph e) w.mma constraints.programPoints firstId _ _ firstHere
  have secondLabel:=mma_generation_of_actual (w.graph e) w.mma constraints.programPoints secondId _ _ secondHere
  have sameAtSecond:=consistent_same_slice_mma_generations p profile initial a b pre larger extension e complete w constraints
    first second firstActive secondActive sameCTA sameWarp secondSlice secondBound
  have labels:=firstLabel.trans (sameGeneration.trans (secondLabel.symm.trans sameAtSecond.symm))
  rcases Nat.lt_trichotomy firstSlice secondSlice with earlier | same | later
  · have ordered:=consistent_source_mma_generation_lt p profile initial a b pre larger extension e complete w constraints
      first firstActive firstSlice secondSlice firstBound secondBound earlier
    exact False.elim (Nat.ne_of_lt ordered labels)
  · exact same
  · have ordered:=consistent_source_mma_generation_lt p profile initial a b pre larger extension e complete w constraints
      first firstActive secondSlice firstSlice secondBound firstBound later
    exact False.elim (Nat.ne_of_lt ordered labels.symm)

#print axioms consistent_same_slice_mma_generations
#print axioms matched_mma_slices_equal
end AmpereTiledMatmul.NativeFrame
