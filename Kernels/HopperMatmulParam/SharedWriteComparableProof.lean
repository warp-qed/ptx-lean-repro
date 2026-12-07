import Kernels.HopperMatmulParam.SharedCopyOverlapProof
import Kernels.HopperMatmulParam.SharedCopyAddressEndpointProof
namespace HopperMatmulParam
open PTX.Model
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768

theorem source_copy_data_order
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (e : ObservedExecution (kernel p profile initial)) (w : ConsistencyWitness)
    (site : SourceCopySite) (issue effect : Nat)
    (issueHere : (w.graph e).event? issue=some (site.event p (coord p 0)))
    (effectOf : (w.graph e).asyncEffectOf issue effect)
    (hasMemory : ((w.graph e).memory? effect).isSome) :
    (w.graph e).asyncIssueOrder issue effect := by
  refine ⟨effectOf,hasMemory,
    ⟨(geometry p).threadId (coord p 0),site.2.2,0,0⟩,
      ⟨⟨(geometry p).threadId (coord p 0),site.2.2,0⟩,
        .mbarrier (objectAddress p (coord p 0) (generationStage site.1))
          (roleTransferBytes site.2.1)⟩,?_,by simp⟩
  simp only [ExecutionGraph.asyncIssue?,issueHere,SourceCopySite.event,sourceCopyIssueAt]

/-- Every pair of actual writes sharing a physical pipeline byte is either
the same event or causally ordered by their real source generations. -/
theorem graph_shared_writes_comparable
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (e : ObservedExecution (kernel p profile initial)) (w : ConsistencyWitness)
    (constraints : CandidateConstraints e w)
    (admitted : KernelAdmitted (kernel p profile initial)) (complete : e.execution.Complete)
    (snapshot : RawExecutionSnapshot p initial profile (coord p 0)
      (e.execution.oracle (coord p 0)) (e.execution.steps (coord p 0)))
    (inventory : SourceCopyInventory p profile initial e w)
    (first last : Nat) (firstOp lastOp : MemoryOperation SymbolicByte)
    (firstAccess lastAccess : MemoryAccess SymbolicByte)
    (firstFound : (w.graph e).memory? first=some firstOp)
    (lastFound : (w.graph e).memory? last=some lastOp)
    (firstWritten : firstOp.write=some firstAccess) (lastWritten : lastOp.write=some lastAccess)
    (firstShared : SharedWriteSpace firstAccess.footprint.space)
    (lastShared : SharedWriteSpace lastAccess.footprint.space)
    (byte : PhysicalByte) (firstValue lastValue : SymbolicByte)
    (firstPhysical : firstAccess.atPhysical (memory p initial).layout byte firstValue)
    (lastPhysical : lastAccess.atPhysical (memory p initial).layout byte lastValue)
    (allocation : byte.allocation=6) :
    first=last ∨ w.cause e byte first last ∨ w.cause e byte last first := by
  obtain ⟨firstSite,firstIssue,firstElement,firstPayload,firstMember,firstIssueHere,firstEffect,
    firstInside,firstTwo,firstSize,firstMade,firstHere⟩:=graph_shared_write_actual_constructor
      p profile initial a b pre e w constraints admitted complete snapshot inventory first
        firstOp firstAccess firstFound firstWritten firstShared byte firstValue firstPhysical allocation
  obtain ⟨lastSite,lastIssue,lastElement,lastPayload,lastMember,lastIssueHere,lastEffect,
    lastInside,lastTwo,lastSize,lastMade,lastHere⟩:=graph_shared_write_actual_constructor
      p profile initial a b pre e w constraints admitted complete snapshot inventory last
        lastOp lastAccess lastFound lastWritten lastShared byte lastValue lastPhysical allocation
  have firstRange:=source_copy_access_physical_range p initial (generationStage firstSite.1) firstSite.2.1
    firstElement firstInside firstPayload firstTwo firstAccess firstMade byte firstValue firstPhysical
  have lastRange:=source_copy_access_physical_range p initial (generationStage lastSite.1) lastSite.2.1
    lastElement lastInside lastPayload lastTwo lastAccess lastMade byte lastValue lastPhysical
  obtain ⟨sameStage,sameRole⟩:=tile_buffer_overlap_equal (generationStage firstSite.1) firstSite.2.1
    (generationStage lastSite.1) lastSite.2.1 byte.offset
      firstRange.2.1 firstRange.2.2.1 lastRange.2.1 lastRange.2.2.1
  by_cases tileEq : firstSite.1=lastSite.1
  · have sameSite:=source_copy_site_eq_of_key p (coord p 0) p.slices inventory.log
      inventory.trace pre.atLeastTwoSlices (pre_slice_bound p initial a b pre)
        firstSite lastSite firstMember lastMember (Prod.ext tileEq sameRole)
    subst lastSite
    exact Or.inl (same_copy_shared_writes_identical p profile initial e w constraints firstSite
      first last firstElement lastElement firstPayload lastPayload firstAccess lastAccess
      firstTwo lastTwo firstInside lastInside firstMade lastMade firstHere lastHere
        byte firstValue lastValue firstPhysical lastPhysical)
  · have firstEndpoint:=shared_access_canonical_endpoint p initial (coord p 0) _ firstPayload
      firstAccess firstMade byte firstValue firstPhysical
    have lastEndpoint:=shared_access_canonical_endpoint p initial (coord p 0) _ lastPayload
      lastAccess lastMade byte lastValue lastPhysical
    have firstFacet : (w.graph e).accessesAddress first (sharedPhysicalAddress p byte) byte :=
      ⟨firstEndpoint.1,firstOp,firstAccess,firstFound,Or.inr firstWritten,firstEndpoint.2⟩
    have lastFacet : (w.graph e).accessesAddress last (sharedPhysicalAddress p byte) byte :=
      ⟨lastEndpoint.1,lastOp,lastAccess,lastFound,Or.inr lastWritten,lastEndpoint.2⟩
    have firstMemory : (w.graph e).memory? first=some
        ⟨.gpuThread ((geometry p).threadId (coord p 0)),.store,⟨.weak,none,.async⟩,none,some firstAccess⟩ := by
      simp [ExecutionGraph.memory?,firstHere,Event.memory?]
    have lastMemory : (w.graph e).memory? last=some
        ⟨.gpuThread ((geometry p).threadId (coord p 0)),.store,⟨.weak,none,.async⟩,none,some lastAccess⟩ := by
      simp [ExecutionGraph.memory?,lastHere,Event.memory?]
    have firstProxy : (w.graph e).memoryProxy first .async:=⟨_,firstMemory,rfl⟩
    have lastProxy : (w.graph e).memoryProxy last .async:=⟨_,lastMemory,rfl⟩
    have firstHas : ((w.graph e).memory? first).isSome := by rw [firstFound];rfl
    have lastHas : ((w.graph e).memory? last).isSome := by rw [lastFound];rfl
    have firstData:=source_copy_data_order p profile initial e w firstSite firstIssue first firstIssueHere firstEffect firstHas
    have lastData:=source_copy_data_order p profile initial e w lastSite lastIssue last lastIssueHere lastEffect lastHas
    have sameCTA : (w.graph e).sameCTA first last :=
      ⟨_,_,(geometry p).threadId (coord p 0),(geometry p).threadId (coord p 0),
        firstHere,lastHere,rfl,rfl,rfl⟩
    have reverseCTA : (w.graph e).sameCTA last first :=
      ⟨_,_,(geometry p).threadId (coord p 0),(geometry p).threadId (coord p 0),
        lastHere,firstHere,rfl,rfl,rfl⟩
    rcases Nat.lt_or_gt_of_ne tileEq with earlier | later
    · exact Or.inr (Or.inl (source_ordered_copy_effects_cause p profile initial a b pre e w
        constraints admitted complete snapshot inventory firstSite lastSite firstMember lastMember
          sameStage earlier firstIssue lastIssue first last firstIssueHere lastIssueHere firstEffect
            firstHas lastData byte (sharedPhysicalAddress p byte) firstFacet lastFacet firstProxy lastProxy sameCTA))
    · exact Or.inr (Or.inr (source_ordered_copy_effects_cause p profile initial a b pre e w
        constraints admitted complete snapshot inventory lastSite firstSite lastMember firstMember
          sameStage.symm later lastIssue firstIssue last first lastIssueHere firstIssueHere lastEffect
            lastHas firstData byte (sharedPhysicalAddress p byte) lastFacet firstFacet lastProxy firstProxy reverseCTA))

#print axioms graph_shared_writes_comparable
end HopperMatmulParam
