import Kernels.AmpereTiledMatmul.NativeClassifiedCopyPositionFrameProof
import Kernels.AmpereTiledMatmul.GraphCopyPositionProof

namespace AmpereTiledMatmul.NativeFrame
open PTX.Model Verification
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

/-- The full actual graph writer inventory,not a selected producer list,
supplies the latest-write bounds for each real read byte. -/
theorem graph_copy_position_for_read (p : Params) (profile : MachineProfile)
    (initial : InitialMemory) (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat)
    (pre : Pre p initial a b)
    (larger : MemoryEnvironment) (extension : Source.NativeMemoryExtends (memory p) larger)
    (e : ObservedExecution (extendedKernel p profile initial larger)) (complete : e.execution.Complete)
    (w : ConsistencyWitness) (constraints : CandidateConstraints e w)
    (current reader : ThreadCoord (geometry p))
    (currentActive : tileInactive p current p.m p.n=false)
    (readerActive : tileInactive p reader p.m p.n=false)
    (slice : Nat) (sliceBound : slice<p.k.toNat/16)
    (currentB readB : Bool) (currentId readId : Nat)
    (currentEvent readEvent : Event SymbolicByte)
    (currentAccess readAccess : MemoryAccess SymbolicByte)
    (currentHere : (w.graph e).event? currentId=some currentEvent)
    (readHere : (w.graph e).event? readId=some readEvent)
    (currentClass : SharedCopyWriteAt p current currentB (75+15*slice+(if currentB then 4 else 3)) currentEvent currentAccess)
    (readClass : SharedReadAt p reader (75+15*slice+(if readB then 9 else 8)) readEvent readAccess)
    (readSpace : readAccess.footprint.space=.shared ((geometry p).threadId reader).cta)
    (byte : PhysicalByte) (currentValue readValue : SymbolicByte)
    (currentPhysical : currentAccess.atPhysical (memory p).layout byte currentValue)
    (readPhysical : readAccess.atPhysical (memory p).layout byte readValue) :
    ∀ otherId otherValue,(w.graph e).toByteGraph.writes otherId byte otherValue →
      otherId=currentId ∨ w.cause e byte otherId currentId ∨ w.cause e byte readId otherId := by
  intro otherId otherValue written
  have allocation:=shared_physical_allocation_ge_four p readAccess
    ((geometry p).threadId reader).cta readSpace byte readValue readPhysical
  obtain ⟨operation,otherAccess,cta,actual,selected,shared⟩:=
    graph_write_at_shared_allocation p profile initial a b pre larger extension e complete w constraints
      otherId byte otherValue allocation written
  obtain ⟨other,otherEvent,otherSlice,otherCTA,otherActive,otherBound,otherHere,otherClass⟩:=
    graph_shared_write_source p profile initial a b pre larger extension e complete w constraints
      otherId operation otherAccess cta actual selected shared
  rcases otherClass with otherClass | otherClass
  · have canonical:=classified_copy_memory p (w.graph e) other false _ otherId otherEvent otherAccess otherHere otherClass
    have newOtherPhysical : otherAccess.atPhysical larger.layout byte otherValue:=
      weak_store_byte_physical (w.graph e) otherId _ otherAccess canonical byte otherValue written
    have otherPhysical:=selected_shared_original_physical p profile initial a b pre larger extension e complete w constraints
      otherId _ otherAccess cta canonical (Or.inr rfl) shared byte otherValue newOtherPhysical
    exact classified_copy_position_for_read p profile initial a b pre larger extension e complete w constraints
      current other reader currentActive otherActive readerActive slice otherSlice sliceBound otherBound
      currentB false readB currentId otherId readId currentEvent otherEvent readEvent
      currentAccess otherAccess readAccess currentHere otherHere readHere currentClass otherClass readClass
      readSpace byte currentValue otherValue readValue currentPhysical otherPhysical readPhysical
  · have canonical:=classified_copy_memory p (w.graph e) other true _ otherId otherEvent otherAccess otherHere otherClass
    have newOtherPhysical : otherAccess.atPhysical larger.layout byte otherValue:=
      weak_store_byte_physical (w.graph e) otherId _ otherAccess canonical byte otherValue written
    have otherPhysical:=selected_shared_original_physical p profile initial a b pre larger extension e complete w constraints
      otherId _ otherAccess cta canonical (Or.inr rfl) shared byte otherValue newOtherPhysical
    exact classified_copy_position_for_read p profile initial a b pre larger extension e complete w constraints
      current other reader currentActive otherActive readerActive slice otherSlice sliceBound otherBound
      currentB true readB currentId otherId readId currentEvent otherEvent readEvent
      currentAccess otherAccess readAccess currentHere otherHere readHere currentClass otherClass readClass
      readSpace byte currentValue otherValue readValue currentPhysical otherPhysical readPhysical

#print axioms graph_copy_position_for_read
end AmpereTiledMatmul.NativeFrame
