import Kernels.HopperMatmulParam.SharedCopyAddressProof
import Kernels.HopperMatmulParam.SourceCopyWriteOrderProof
namespace HopperMatmulParam
open PTX.Model
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768

theorem tile_buffer_overlap_equal
    (firstStage firstRole lastStage lastRole : Fin 2) (offset : Nat)
    (firstLower : tileOffset firstStage firstRole ≤ offset)
    (firstUpper : offset < tileOffset firstStage firstRole+roleTransferBytes firstRole)
    (lastLower : tileOffset lastStage lastRole ≤ offset)
    (lastUpper : offset < tileOffset lastStage lastRole+roleTransferBytes lastRole) :
    firstStage=lastStage ∧ firstRole=lastRole := by
  fin_cases firstStage <;> fin_cases firstRole <;> fin_cases lastStage <;> fin_cases lastRole <;>
    simp_all [tileOffset,roleTransferBytes] <;> omega

theorem source_copy_raw_address_injective
    (p : Params) (stage role : Fin 2) (first last : Nat)
    (firstInside : 2*(first+1) ≤ roleTransferBytes role)
    (lastInside : 2*(last+1) ≤ roleTransferBytes role)
    (equal : (inputMap p role).sharedByte (BitVec.ofNat 64 (tileOffset stage role)) first=
      (inputMap p role).sharedByte (BitVec.ofNat 64 (tileOffset stage role)) last) : first=last := by
  have form (element : Nat) :
      (inputMap p role).sharedByte (BitVec.ofNat 64 (tileOffset stage role)) element=
        swizzle16 .b32 (BitVec.ofNat 64 (tileOffset stage role)+BitVec.ofNat 64 (element*2)) := by
    fin_cases role <;> rfl
  rw [form first,form last] at equal
  have beforeEq:=swizzle16_injective .b32 _ _ equal
  have cancel (offset : BitVec 64) :
      BitVec.ofNat 64 (tileOffset stage role)+offset-BitVec.ofNat 64 (tileOffset stage role)=offset := by
    rw [BitVec.add_comm,BitVec.add_sub_cancel]
  have offsetsEq:=congrArg (fun value : BitVec 64=>value-BitVec.ofNat 64 (tileOffset stage role)) beforeEq
  rw [cancel,cancel] at offsetsEq
  have numbers:=congrArg BitVec.toNat offsetsEq
  have range:=tile_buffer_ranges stage role
  have firstSmall : first*2 < 2^64 := by omega
  have lastSmall : last*2 < 2^64 := by omega
  change (first*2)%(2^64)=(last*2)%(2^64) at numbers
  rw [Nat.mod_eq_of_lt firstSmall,Nat.mod_eq_of_lt lastSmall] at numbers
  omega

/-- Two real writes of the same source copy cannot race at one physical
byte: equal-width alignment identifies the element, and the existing async
slot uniqueness identifies the actual event. -/
theorem same_copy_shared_writes_identical
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (e : ObservedExecution (kernel p profile initial)) (w : ConsistencyWitness)
    (constraints : CandidateConstraints e w)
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
  exact constraints.asyncSlots first last _ _ ((geometry p).threadId (coord p 0))
    site.2.2 0 (2*firstElement+2) firstHere lastHere rfl rfl

#print axioms tile_buffer_overlap_equal
#print axioms source_copy_raw_address_injective
#print axioms same_copy_shared_writes_identical
end HopperMatmulParam
