import Kernels.HopperMatmulParam.SourceCopyKeyCoverageProof
import Kernels.HopperMatmulParam.SharedWriteRaceProof
namespace HopperMatmulParam
open PTX.Model
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768

/-- Proof metadata for one actual shared writer of one actual physical byte.
Every field is recovered from the same source execution, never a new guard. -/
structure TaggedSharedWrite
    {p : Params} {profile : MachineProfile} {initial : InitialMemory}
    {e : ObservedExecution (kernel p profile initial)} {w : ConsistencyWitness}
    (copies : SourceCopyInventory p profile initial e w) (id : Nat)
    (byte : PhysicalByte) (value : SymbolicByte) where
  site : SourceCopySite
  issue : Nat
  element : Nat
  payload : EncodedScalar
  access : MemoryAccess SymbolicByte
  operation : MemoryOperation SymbolicByte
  member : site∈generationCopySiteLog p (coord p 0) p.slices copies.log
  issueHere : (w.graph e).event? issue=some (site.event p (coord p 0))
  effect : (w.graph e).asyncEffectOf issue id
  inside : 2*(element+1) ≤ roleTransferBytes site.2.1
  payloadTwo : payload.size=2
  accessTwo : access.footprint.size=2
  found : (w.graph e).memory? id=some operation
  selected : operation.write=some access
  physical : access.atPhysical (memory p initial).layout byte value
  made : MachineState.makeMemoryAccess (memory p initial) ((geometry p).threadId (coord p 0))
    .sharedCTA ((inputMap p site.2.1).sharedByte
      (BitVec.ofNat 64 (tileOffset (generationStage site.1) site.2.1)) element)
      payload payload.size=.ok access
  here : (w.graph e).event? id=some
    ⟨.asynchronous ((geometry p).threadId (coord p 0)) site.2.2 0 (2*element+2),
      .memory ⟨.gpuThread ((geometry p).threadId (coord p 0)),.store,⟨.weak,none,.async⟩,none,some access⟩⟩

theorem graph_tagged_shared_write
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (e : ObservedExecution (kernel p profile initial)) (w : ConsistencyWitness)
    (constraints : CandidateConstraints e w)
    (admitted : KernelAdmitted (kernel p profile initial)) (complete : e.execution.Complete)
    (snapshot : RawExecutionSnapshot p initial profile (coord p 0)
      (e.execution.oracle (coord p 0)) (e.execution.steps (coord p 0)))
    (copies : SourceCopyInventory p profile initial e w)
    (id : Nat) (byte : PhysicalByte) (value : SymbolicByte)
    (written : (w.graph e).toByteGraph.writes id byte value)
    (allocation : byte.allocation=6) : Nonempty (TaggedSharedWrite copies id byte value) := by
  obtain ⟨operation,found,access,selected,physical⟩:=written
  obtain ⟨owner,space⟩:=graph_write_shared_space_of_byte p profile initial a b pre e w complete
    id operation access found selected byte value physical allocation
  have shared : SharedWriteSpace access.footprint.space := by rw [space];trivial
  obtain ⟨site,issue,element,payload,member,issueHere,effect,inside,two,size,made,here⟩:=
    graph_shared_write_actual_constructor p profile initial a b pre e w constraints admitted
      complete snapshot copies id operation access found selected shared byte value physical allocation
  exact ⟨⟨site,issue,element,payload,access,operation,member,issueHere,effect,inside,two,size,
    found,selected,physical,made,here⟩⟩

section
variable {p : Params} {profile : MachineProfile} {initial : InitialMemory}
  {e : ObservedExecution (kernel p profile initial)} {w : ConsistencyWitness}
  {copies : SourceCopyInventory p profile initial e w}
  {first last : Nat} {byte : PhysicalByte} {firstValue lastValue : SymbolicByte}

theorem TaggedSharedWrite.physical_range (tag : TaggedSharedWrite copies first byte firstValue) :
    byte.allocation=6 ∧ tileOffset (generationStage tag.site.1) tag.site.2.1 ≤ byte.offset ∧
      byte.offset < tileOffset (generationStage tag.site.1) tag.site.2.1+roleTransferBytes tag.site.2.1 := by
  have range:=source_copy_access_physical_range p initial (generationStage tag.site.1) tag.site.2.1
    tag.element tag.inside tag.payload tag.payloadTwo tag.access tag.made byte firstValue tag.physical
  exact ⟨range.1,range.2.1,range.2.2.1⟩

theorem TaggedSharedWrite.endpoint (tag : TaggedSharedWrite copies first byte firstValue) :
    (w.graph e).accessesAddress first (sharedPhysicalAddress p byte) byte := by
  have endpoint:=shared_access_canonical_endpoint p initial (coord p 0) _ tag.payload tag.access
    tag.made byte firstValue tag.physical
  exact ⟨endpoint.1,tag.operation,tag.access,tag.found,Or.inr tag.selected,endpoint.2⟩

theorem TaggedSharedWrite.proxy (tag : TaggedSharedWrite copies first byte firstValue) :
    (w.graph e).memoryProxy first .async := by
  refine ⟨⟨.gpuThread ((geometry p).threadId (coord p 0)),.store,⟨.weak,none,.async⟩,none,some tag.access⟩,?_,rfl⟩
  simp [ExecutionGraph.memory?,tag.here,Event.memory?]

theorem TaggedSharedWrite.data_order (tag : TaggedSharedWrite copies first byte firstValue) :
    (w.graph e).asyncIssueOrder tag.issue first := by
  apply source_copy_data_order p profile initial e w tag.site tag.issue first tag.issueHere tag.effect
  rw [tag.found]
  rfl

theorem TaggedSharedWrite.eq_of_same_tile
    (left : TaggedSharedWrite copies first byte firstValue)
    (right : TaggedSharedWrite copies last byte lastValue)
    (pre : Pre p initial a b) (constraints : CandidateConstraints e w)
    (sameTile : left.site.1=right.site.1) : first=last := by
  have l:=left.physical_range
  have r:=right.physical_range
  obtain ⟨sameStage,sameRole⟩:=tile_buffer_overlap_equal (generationStage left.site.1) left.site.2.1
    (generationStage right.site.1) right.site.2.1 byte.offset l.2.1 l.2.2 r.2.1 r.2.2
  have sameSite:=source_copy_site_eq_of_key p (coord p 0) p.slices copies.log copies.trace
    pre.atLeastTwoSlices (pre_slice_bound p initial a b pre) left.site right.site left.member right.member
      (Prod.ext sameTile sameRole)
  have rightMade:=right.made
  have rightHere:=right.here
  have rightInside:=right.inside
  rw [←sameSite] at rightMade rightHere rightInside
  exact same_copy_shared_writes_identical p profile initial e w constraints left.site first last
    left.element right.element left.payload right.payload left.access right.access left.payloadTwo
      right.payloadTwo left.inside rightInside left.made rightMade left.here rightHere
        byte firstValue lastValue left.physical right.physical

theorem TaggedSharedWrite.before
    (left : TaggedSharedWrite copies first byte firstValue)
    (right : TaggedSharedWrite copies last byte lastValue)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (constraints : CandidateConstraints e w)
    (admitted : KernelAdmitted (kernel p profile initial)) (complete : e.execution.Complete)
    (snapshot : RawExecutionSnapshot p initial profile (coord p 0)
      (e.execution.oracle (coord p 0)) (e.execution.steps (coord p 0)))
    (ordered : left.site.1 < right.site.1) : w.cause e byte first last := by
  have l:=left.physical_range
  have r:=right.physical_range
  obtain ⟨sameStage,sameRole⟩:=tile_buffer_overlap_equal (generationStage left.site.1) left.site.2.1
    (generationStage right.site.1) right.site.2.1 byte.offset l.2.1 l.2.2 r.2.1 r.2.2
  have memory : ((w.graph e).memory? first).isSome := by rw [left.found];rfl
  have sameCTA : (w.graph e).sameCTA first last :=
    ⟨_,_,(geometry p).threadId (coord p 0),(geometry p).threadId (coord p 0),
      left.here,right.here,rfl,rfl,rfl⟩
  exact source_ordered_copy_effects_cause p profile initial a b pre e w constraints admitted complete
    snapshot copies left.site right.site left.member right.member sameStage ordered left.issue right.issue
      first last left.issueHere right.issueHere left.effect memory right.data_order byte
        (sharedPhysicalAddress p byte) left.endpoint right.endpoint left.proxy right.proxy sameCTA
end

#print axioms graph_tagged_shared_write
#print axioms TaggedSharedWrite.eq_of_same_tile
#print axioms TaggedSharedWrite.before
end HopperMatmulParam
