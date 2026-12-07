import Kernels.HopperMatmulParam.SourceCopyElementAccessConstructorProof
import Kernels.HopperMatmulParam.TaggedSharedWriteProof
namespace HopperMatmulParam
open PTX.Model
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768
theorem same_copy_shared_accesses_identical
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (e : ObservedExecution (kernel p profile initial)) (w : ConsistencyWitness)
    (slots : (w.graph e).uniqueAsyncOrigins)
    (site : SourceCopySite) (first last firstElement lastElement : Nat)
    (firstPayload lastPayload : EncodedScalar)
    (firstAccess lastAccess : MemoryAccess SymbolicByte)
    (firstTwo : firstPayload.size=2) (lastTwo : lastPayload.size=2)
    (firstInside : 2*(firstElement+1) ≤ roleTransferBytes site.2.1)
    (lastInside : 2*(lastElement+1) ≤ roleTransferBytes site.2.1)
    (firstMade : MachineState.makeMemoryAccess (memory p initial) ((geometry p).threadId (coord p 0))
      .sharedCTA ((inputMap p site.2.1).sharedByte
        (BitVec.ofNat 64 (tileOffset (generationStage site.1) site.2.1)) firstElement)
      firstPayload firstPayload.size=.ok firstAccess)
    (lastMade : MachineState.makeMemoryAccess (memory p initial) ((geometry p).threadId (coord p 0))
      .sharedCTA ((inputMap p site.2.1).sharedByte
        (BitVec.ofNat 64 (tileOffset (generationStage site.1) site.2.1)) lastElement)
      lastPayload lastPayload.size=.ok lastAccess)
    (firstHere : (w.graph e).event? first=some
      ⟨.asynchronous ((geometry p).threadId (coord p 0)) site.2.2 0 (2*firstElement+2),
        .memory ⟨.gpuThread ((geometry p).threadId (coord p 0)),.store,⟨.weak,none,.async⟩,none,some firstAccess⟩⟩)
    (lastHere : (w.graph e).event? last=some
      ⟨.asynchronous ((geometry p).threadId (coord p 0)) site.2.2 0 (2*lastElement+2),
        .memory ⟨.gpuThread ((geometry p).threadId (coord p 0)),.store,⟨.weak,none,.async⟩,none,some lastAccess⟩⟩)
    (byte : PhysicalByte) (firstValue lastValue : SymbolicByte)
    (firstPhysical : firstAccess.atPhysical (memory p initial).layout byte firstValue)
    (lastPhysical : lastAccess.atPhysical (memory p initial).layout byte lastValue) : first=last := by
  have firstRange:=source_copy_access_physical_range p initial (generationStage site.1) site.2.1
    firstElement firstInside firstPayload firstTwo firstAccess firstMade byte firstValue firstPhysical
  have lastRange:=source_copy_access_physical_range p initial (generationStage site.1) site.2.1
    lastElement lastInside lastPayload lastTwo lastAccess lastMade byte lastValue lastPhysical
  have firstRaw:=source_copy_raw_address_range p (generationStage site.1) site.2.1 firstElement firstInside
  have lastRaw:=source_copy_raw_address_range p (generationStage site.1) site.2.1 lastElement lastInside
  have rawEq : (inputMap p site.2.1).sharedByte
      (BitVec.ofNat 64 (tileOffset (generationStage site.1) site.2.1)) firstElement=
      (inputMap p site.2.1).sharedByte
        (BitVec.ofNat 64 (tileOffset (generationStage site.1) site.2.1)) lastElement := by
    apply BitVec.eq_of_toNat_eq
    have firstBounds:=firstRange.2.2.2
    have lastBounds:=lastRange.2.2.2
    omega
  have elements:=source_copy_raw_address_injective p (generationStage site.1) site.2.1
    firstElement lastElement firstInside lastInside rawEq
  subst lastElement
  exact slots first last _ _ ((geometry p).threadId (coord p 0))
    site.2.2 0 (2*firstElement+2) firstHere lastHere rfl rfl

theorem graph_tagged_shared_access
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (e : ObservedExecution (kernel p profile initial)) (w : ConsistencyWitness)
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
    graph_shared_write_access_constructor p profile initial a b pre e w admitted
      complete snapshot copies id operation access found selected shared byte value physical allocation
  exact ⟨⟨site,issue,element,payload,access,operation,member,issueHere,effect,inside,two,size,
    found,selected,physical,made,here⟩⟩
#print axioms same_copy_shared_accesses_identical
#print axioms graph_tagged_shared_access
end HopperMatmulParam
