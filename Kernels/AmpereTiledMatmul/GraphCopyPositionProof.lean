import Kernels.AmpereTiledMatmul.ClassifiedCopyPositionProof

namespace AmpereTiledMatmul.Verification
open PTX.Model
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

theorem graph_copy_position_for_read (p : Params) (profile : MachineProfile)
    (initial : InitialMemory) (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat)
    (pre : Pre p initial a b) (e : ObservedExecution (kernel p profile initial))
    (consistent : Consistent e) (complete : e.execution.Complete)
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
    graph_write_at_shared_allocation p profile initial a b pre e consistent complete w constraints
      otherId byte otherValue allocation written
  obtain ⟨other,otherEvent,otherSlice,otherCTA,otherActive,otherBound,otherHere,otherClass⟩:=
    graph_shared_write_classification p profile initial a b pre e consistent complete w constraints
      otherId operation otherAccess cta actual selected shared
  rcases otherClass with otherClass | otherClass
  · have canonical:=classified_copy_memory p profile initial e w other false _ otherId otherEvent otherAccess otherHere otherClass
    have otherPhysical : otherAccess.atPhysical (memory p).layout byte otherValue:=
      weak_store_byte_physical (w.graph e) otherId _ otherAccess canonical byte otherValue written
    exact classified_copy_position_for_read p profile initial a b pre e consistent complete w constraints
      current other reader currentActive otherActive readerActive slice otherSlice sliceBound otherBound
      currentB false readB currentId otherId readId currentEvent otherEvent readEvent
      currentAccess otherAccess readAccess currentHere otherHere readHere currentClass otherClass readClass
      readSpace byte currentValue otherValue readValue currentPhysical otherPhysical readPhysical
  · have canonical:=classified_copy_memory p profile initial e w other true _ otherId otherEvent otherAccess otherHere otherClass
    have otherPhysical : otherAccess.atPhysical (memory p).layout byte otherValue:=
      weak_store_byte_physical (w.graph e) otherId _ otherAccess canonical byte otherValue written
    exact classified_copy_position_for_read p profile initial a b pre e consistent complete w constraints
      current other reader currentActive otherActive readerActive slice otherSlice sliceBound otherBound
      currentB true readB currentId otherId readId currentEvent otherEvent readEvent
      currentAccess otherAccess readAccess currentHere otherHere readHere currentClass otherClass readClass
      readSpace byte currentValue otherValue readValue currentPhysical otherPhysical readPhysical

theorem shared_access_byte_value_unique (p : Params) (access : MemoryAccess SymbolicByte)
    (cta : CTAId) (space : access.footprint.space=.shared cta)
    (byte : PhysicalByte) (first second : SymbolicByte)
    (firstPhysical : access.atPhysical (memory p).layout byte first)
    (secondPhysical : access.atPhysical (memory p).layout byte second) : first=second := by
  obtain ⟨i,firstMapped,firstValue⟩:=(MemoryAccess.atPhysical_iff_index _ _ _ _).mp firstPhysical
  obtain ⟨j,secondMapped,secondValue⟩:=(MemoryAccess.atPhysical_iff_index _ _ _ _).mp secondPhysical
  have firstOffset:=shared_layout_physical_offset p cta (access.footprint.byteAt i) byte space firstMapped
  have secondOffset:=shared_layout_physical_offset p cta (access.footprint.byteAt j) byte space secondMapped
  rw [Footprint.at_toNat] at firstOffset secondOffset
  have same : i=j:=Fin.ext (by omega)
  subst j
  exact firstValue.symm.trans secondValue

#print axioms graph_copy_position_for_read
#print axioms shared_access_byte_value_unique
end AmpereTiledMatmul.Verification
