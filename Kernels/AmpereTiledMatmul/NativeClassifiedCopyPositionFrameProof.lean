import Kernels.AmpereTiledMatmul.NativeSharedCopyByteIdentityFrameProof
import Kernels.AmpereTiledMatmul.ClassifiedCopyPositionProof

namespace AmpereTiledMatmul.NativeFrame
open PTX.Model Verification
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

/-- Every actual writer of the read byte is the current-slice copy,earlier
than that copy,or later than the read. Original covered-byte premises are
transported to actual physical/proxy endpoints without projecting the graph. -/
theorem classified_copy_position_for_read (p : Params) (profile : MachineProfile)
    (initial : InitialMemory) (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat)
    (pre : Pre p initial a b)
    (larger : MemoryEnvironment) (extension : Source.NativeMemoryExtends (memory p) larger)
    (e : ObservedExecution (extendedKernel p profile initial larger)) (complete : e.execution.Complete)
    (w : ConsistencyWitness) (constraints : CandidateConstraints e w)
    (current other reader : ThreadCoord (geometry p))
    (currentActive : tileInactive p current p.m p.n=false)
    (otherActive : tileInactive p other p.m p.n=false)
    (readerActive : tileInactive p reader p.m p.n=false)
    (slice otherSlice : Nat) (sliceBound : slice<p.k.toNat/16) (otherBound : otherSlice<p.k.toNat/16)
    (currentB otherB readB : Bool) (currentId otherId readId : Nat)
    (currentEvent otherEvent readEvent : Event SymbolicByte)
    (currentAccess otherAccess readAccess : MemoryAccess SymbolicByte)
    (currentHere : (w.graph e).event? currentId=some currentEvent)
    (otherHere : (w.graph e).event? otherId=some otherEvent)
    (readHere : (w.graph e).event? readId=some readEvent)
    (currentClass : SharedCopyWriteAt p current currentB (75+15*slice+(if currentB then 4 else 3)) currentEvent currentAccess)
    (otherClass : SharedCopyWriteAt p other otherB (75+15*otherSlice+(if otherB then 4 else 3)) otherEvent otherAccess)
    (readClass : SharedReadAt p reader (75+15*slice+(if readB then 9 else 8)) readEvent readAccess)
    (readSpace : readAccess.footprint.space=.shared ((geometry p).threadId reader).cta)
    (byte : PhysicalByte) (currentValue otherValue readValue : SymbolicByte)
    (currentPhysical : currentAccess.atPhysical (memory p).layout byte currentValue)
    (otherPhysical : otherAccess.atPhysical (memory p).layout byte otherValue)
    (readPhysical : readAccess.atPhysical (memory p).layout byte readValue) :
    otherId=currentId ∨ w.cause e byte otherId currentId ∨ w.cause e byte readId otherId := by
  have sameWriteCTA:=shared_access_physical_namespace_unique p otherAccess currentAccess
    ((geometry p).threadId other).cta ((geometry p).threadId current).cta byte otherValue currentValue
    otherClass.2.2.1 currentClass.2.2.1 otherPhysical currentPhysical
  have sameReadCTA:=shared_access_physical_namespace_unique p otherAccess readAccess
    ((geometry p).threadId other).cta ((geometry p).threadId reader).cta byte otherValue readValue
    otherClass.2.2.1 readSpace otherPhysical readPhysical
  have currentMemory:=classified_copy_memory p (w.graph e) current currentB _ currentId currentEvent currentAccess currentHere currentClass
  have otherMemory:=classified_copy_memory p (w.graph e) other otherB _ otherId otherEvent otherAccess otherHere otherClass
  have readMemory:=classified_matrix_read_memory p (w.graph e) reader _ readId readEvent readAccess readHere readClass
  rcases Nat.lt_trichotomy otherSlice slice with earlier | same | later
  · have base:=classified_shared_writes_different_slices_base p profile initial a b pre larger extension e complete w constraints
      other current otherActive currentActive sameWriteCTA otherSlice slice otherBound sliceBound earlier
      otherB currentB otherId currentId otherEvent currentEvent otherAccess currentAccess otherHere currentHere otherClass currentClass
    have currentSpace : currentAccess.footprint.space=.shared ((geometry p).threadId other).cta:=by
      rw [sameWriteCTA];exact currentClass.2.2.1
    exact Or.inr (Or.inl (shared_byte_cause_of_base p profile initial a b pre larger extension e complete w constraints otherId currentId _ _
      otherAccess currentAccess ((geometry p).threadId other).cta byte otherValue currentValue otherMemory currentMemory
      (Or.inr rfl) (Or.inr rfl) otherClass.2.2.1 currentSpace otherPhysical currentPhysical rfl rfl base))
  · subst otherSlice
    exact Or.inl (same_slice_copy_common_byte_id p profile initial larger e w constraints pre.fullWarps.2 other current
      currentB otherB slice otherId currentId otherEvent currentEvent otherAccess currentAccess otherHere currentHere
      otherClass currentClass byte otherValue currentValue otherPhysical currentPhysical)
  · have base:=(classified_shared_write_read_base_directed p profile initial a b pre larger extension e complete w constraints
      other reader otherActive readerActive sameReadCTA otherSlice slice otherBound sliceBound otherB readB
      otherId readId otherEvent readEvent otherAccess readAccess otherHere readHere otherClass readClass).2 later
    have otherSpace : otherAccess.footprint.space=.shared ((geometry p).threadId reader).cta:=by
      exact otherClass.2.2.1.trans (congrArg MemorySpace.shared sameReadCTA)
    exact Or.inr (Or.inr (shared_byte_cause_of_base p profile initial a b pre larger extension e complete w constraints readId otherId _ _
      readAccess otherAccess ((geometry p).threadId reader).cta byte readValue otherValue readMemory otherMemory
      (Or.inl rfl) (Or.inr rfl) readSpace otherSpace readPhysical otherPhysical rfl rfl base))

#print axioms classified_copy_position_for_read
end AmpereTiledMatmul.NativeFrame
