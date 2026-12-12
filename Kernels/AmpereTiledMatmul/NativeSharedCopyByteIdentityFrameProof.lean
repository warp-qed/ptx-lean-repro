import Kernels.AmpereTiledMatmul.NativeDirectionalSharedOrderingFrameProof
import Kernels.AmpereTiledMatmul.SharedCopyByteIdentityProof

namespace AmpereTiledMatmul.NativeFrame
open PTX.Model Verification
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

/-- Original covered-byte identities identify real same-slice copy events
in the actual enlarged graph,with the original async uniqueness constraint. -/
theorem shared_common_byte_virtual_overlap (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (larger : MemoryEnvironment) (e : ObservedExecution (extendedKernel p profile initial larger)) (w : ConsistencyWitness)
    (first second : Nat) (firstOperation secondOperation : MemoryOperation SymbolicByte)
    (firstAccess secondAccess : MemoryAccess SymbolicByte) (firstCTA secondCTA : CTAId)
    (byte : PhysicalByte) (firstValue secondValue : SymbolicByte)
    (firstHere : (w.graph e).memory? first=some firstOperation)
    (secondHere : (w.graph e).memory? second=some secondOperation)
    (firstSelected : firstOperation.read=some firstAccess ∨ firstOperation.write=some firstAccess)
    (secondSelected : secondOperation.read=some secondAccess ∨ secondOperation.write=some secondAccess)
    (firstSpace : firstAccess.footprint.space=.shared firstCTA)
    (secondSpace : secondAccess.footprint.space=.shared secondCTA)
    (firstPhysical : firstAccess.atPhysical (memory p).layout byte firstValue)
    (secondPhysical : secondAccess.atPhysical (memory p).layout byte secondValue) :
    (w.graph e).toByteGraph.virtualOverlap first second := by
  have sameCTA:=shared_access_physical_namespace_unique p firstAccess secondAccess firstCTA secondCTA byte
    firstValue secondValue firstSpace secondSpace firstPhysical secondPhysical
  have sameSecond : secondAccess.footprint.space=.shared firstCTA:=by rw [sameCTA];exact secondSpace
  obtain ⟨i,firstMapped,_⟩:=(MemoryAccess.atPhysical_iff_index _ _ _ _).mp firstPhysical
  obtain ⟨j,secondMapped,_⟩:=(MemoryAccess.atPhysical_iff_index _ _ _ _).mp secondPhysical
  have sameAddress:=shared_physical_same_address p firstCTA
    (firstAccess.footprint.byteAt i) (secondAccess.footprint.byteAt j) byte
    firstSpace sameSecond firstMapped secondMapped
  refine ⟨firstOperation,secondOperation,firstAccess,secondAccess,firstHere,secondHere,firstSelected,secondSelected,
    firstAccess.footprint.byteAt i,firstAccess.footprint.at_mem i,?_⟩
  rw [sameAddress]
  exact secondAccess.footprint.at_mem j

/-- At one K slice, any two actual copies writing one physical byte have
the same event ID. Different copy kinds have disjoint actual regions. -/
theorem same_slice_copy_common_byte_id (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (larger : MemoryEnvironment) (e : ObservedExecution (extendedKernel p profile initial larger)) (w : ConsistencyWitness)
    (constraints : CandidateConstraints e w) (hw : p.warps≤32)
    (first second : ThreadCoord (geometry p)) (isB firstB : Bool) (slice firstId secondId : Nat)
    (firstEvent secondEvent : Event SymbolicByte) (firstAccess secondAccess : MemoryAccess SymbolicByte)
    (firstHere : (w.graph e).event? firstId=some firstEvent)
    (secondHere : (w.graph e).event? secondId=some secondEvent)
    (firstClass : SharedCopyWriteAt p first firstB (75+15*slice+(if firstB then 4 else 3)) firstEvent firstAccess)
    (secondClass : SharedCopyWriteAt p second isB (75+15*slice+(if isB then 4 else 3)) secondEvent secondAccess)
    (byte : PhysicalByte) (firstValue secondValue : SymbolicByte)
    (firstPhysical : firstAccess.atPhysical (memory p).layout byte firstValue)
    (secondPhysical : secondAccess.atPhysical (memory p).layout byte secondValue) :
    firstId=secondId := by
  have firstMemory:=classified_copy_memory p (w.graph e) first firstB _ firstId firstEvent firstAccess firstHere firstClass
  have secondMemory:=classified_copy_memory p (w.graph e) second isB _ secondId secondEvent secondAccess secondHere secondClass
  have overlap:=shared_common_byte_virtual_overlap p profile initial larger e w firstId secondId _ _ firstAccess secondAccess
    ((geometry p).threadId first).cta ((geometry p).threadId second).cta byte firstValue secondValue
    firstMemory secondMemory (Or.inr rfl) (Or.inr rfl) firstClass.2.2.1 secondClass.2.2.1 firstPhysical secondPhysical
  have footprints:=classified_copy_overlap_footprints p (w.graph e) first second firstB isB _ _ firstId secondId
    firstEvent secondEvent firstAccess secondAccess firstHere secondHere firstClass secondClass overlap
  cases firstB <;> cases isB
  · exact same_slice_overlapping_copy_ids_equal p profile initial larger e w constraints first second hw false _
      firstId secondId firstEvent secondEvent firstAccess secondAccess firstHere secondHere firstClass secondClass footprints
  · exact False.elim (classified_A_B_copy_no_overlap p first second hw _ _ firstEvent secondEvent
      firstAccess secondAccess firstClass secondClass footprints)
  · exact False.elim (classified_A_B_copy_no_overlap p second first hw _ _ secondEvent firstEvent
      secondAccess firstAccess secondClass firstClass (Footprint.overlap_symm footprints))
  · exact same_slice_overlapping_copy_ids_equal p profile initial larger e w constraints first second hw true _
      firstId secondId firstEvent secondEvent firstAccess secondAccess firstHere secondHere firstClass secondClass footprints

#print axioms shared_common_byte_virtual_overlap
#print axioms same_slice_copy_common_byte_id
end AmpereTiledMatmul.NativeFrame
