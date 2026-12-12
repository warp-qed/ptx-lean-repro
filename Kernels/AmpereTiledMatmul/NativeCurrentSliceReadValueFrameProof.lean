import Kernels.AmpereTiledMatmul.NativeGraphCopyPositionFrameProof
import Kernels.AmpereTiledMatmul.NativeClassifiedCopyValueFrameProof
import Kernels.AmpereTiledMatmul.CurrentSliceReadValueProof

namespace AmpereTiledMatmul.NativeFrame
open PTX.Model Verification
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

/-- A real current-slice copy and real ldmatrix read of the same covered
shared byte have equal actual values,from the original full guard,memory
laws,actual taint exclusion and bounds on EVERY real graph writer. -/
theorem current_slice_shared_read_value (p : Params) (profile : MachineProfile)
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
    (readPhysical : readAccess.atPhysical (memory p).layout byte readValue) : readValue=currentValue := by
  have currentMemory:=classified_copy_memory p (w.graph e) current currentB _ currentId currentEvent currentAccess currentHere currentClass
  have readMemory:=classified_matrix_read_memory p (w.graph e) reader _ readId readEvent readAccess readHere readClass
  have sameCTA:=shared_access_physical_namespace_unique p currentAccess readAccess
    ((geometry p).threadId current).cta ((geometry p).threadId reader).cta byte currentValue readValue
    currentClass.2.2.1 readSpace currentPhysical readPhysical
  have base:=(classified_shared_write_read_base_directed p profile initial a b pre larger extension e complete w constraints
    current reader currentActive readerActive sameCTA slice slice sliceBound sliceBound currentB readB
    currentId readId currentEvent readEvent currentAccess readAccess currentHere readHere currentClass readClass).1 (Nat.le_refl slice)
  have readAtCurrent : readAccess.footprint.space=.shared ((geometry p).threadId current).cta:=by
    rw [sameCTA];exact readSpace
  have visible:=shared_byte_cause_of_base p profile initial a b pre larger extension e complete w constraints currentId readId _ _
    currentAccess readAccess ((geometry p).threadId current).cta byte currentValue readValue
    currentMemory readMemory (Or.inr rfl) (Or.inl rfl) currentClass.2.2.1 readAtCurrent
    currentPhysical readPhysical rfl rfl base
  have reading : (w.graph e).toByteGraph.reads readId byte readValue:=
    ⟨_,readMemory,readAccess,rfl,extension.physical_forward readAccess byte readValue readPhysical⟩
  have writing : (w.graph e).toByteGraph.writes currentId byte currentValue:=
    ⟨_,currentMemory,currentAccess,rfl,extension.physical_forward currentAccess byte currentValue currentPhysical⟩
  have untainted:=actual_shared_byte_untainted p profile initial a b pre larger extension e complete w constraints
    readId _ readAccess ((geometry p).threadId reader).cta readMemory rfl readSpace byte readValue
    (extension.physical_forward readAccess byte readValue readPhysical)
  have laws:=original_pre_memory_laws p profile initial a b pre larger extension e complete w constraints
  have uniqueValue : ∀ value,(w.graph e).toByteGraph.writes currentId byte value → value=currentValue:=by
    intro value written
    have actual : currentAccess.atPhysical larger.layout byte value:=
      weak_store_byte_physical (w.graph e) currentId _ currentAccess currentMemory byte value written
    have oldActual:=selected_shared_original_physical p profile initial a b pre larger extension e complete w constraints
      currentId _ currentAccess ((geometry p).threadId current).cta currentMemory (Or.inr rfl)
      currentClass.2.2.1 byte value actual
    exact shared_access_byte_value_unique p currentAccess ((geometry p).threadId current).cta currentClass.2.2.1
      byte value currentValue oldActual currentPhysical
  exact ByteGraph.read_value_between_writes (w.graph e).toByteGraph (w.graph e).po (w.cause e) laws
    readId currentId byte readValue currentValue reading untainted writing uniqueValue visible
    (graph_copy_position_for_read p profile initial a b pre larger extension e complete w constraints
      current reader currentActive readerActive slice sliceBound currentB readB currentId readId currentEvent readEvent
      currentAccess readAccess currentHere readHere currentClass readClass readSpace byte currentValue readValue currentPhysical readPhysical)

#print axioms current_slice_shared_read_value
end AmpereTiledMatmul.NativeFrame
