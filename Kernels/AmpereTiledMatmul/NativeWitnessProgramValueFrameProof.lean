import Kernels.AmpereTiledMatmul.NativeWitnessProgramRfFrameProof

namespace AmpereTiledMatmul.NativeWitness
open PTX.Model NativeFrame Witness
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

/-- Every actual read in the fixed program prefix agrees with the
constructed original source at the same ID, then with that same physical
source in the full enlarged graph. No taint or new Consistent is assumed. -/
theorem ranked_program_read_value (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat) (pre : Pre p initial a b)
    (larger : MemoryEnvironment) (extension : Source.NativeMemoryExtends (memory p) larger)
    (domain : GlobalObservationDomain larger.layout) (bytes : PhysicalByte → SymbolicByte)
    (read : Nat) (bound : read<(coreEvents p profile initial a b pre larger).length)
    (byte : PhysicalByte) (value : SymbolicByte) (source : WriteSource)
    (reading : (rankedGraph p (observed p profile initial a b pre larger domain bytes)).toByteGraph.reads read byte value)
    (selected : (rankedGraph p (observed p profile initial a b pre larger domain bytes)).rf byte source read) :
    (rankedGraph p (observed p profile initial a b pre larger domain bytes)).toByteGraph.sourceValue byte source value := by
  obtain ⟨operation,found,access,accessRead,physical⟩:=reading
  have coreMemory : (programGraph p profile initial a b pre larger).memory? read=some operation := by
    change ((coreEvents p profile initial a b pre larger)[read]?).bind Event.memory?=some operation
    rw [←core_event_lookup p profile initial a b pre larger domain bytes read bound]
    exact found
  obtain ⟨event,member,here,memory⟩:=core_memory_in_program p profile initial a b pre larger read operation coreMemory
  have originalMember : event∈(Witness.execution p profile initial a b pre).events:=by
    rw [←program_events_eq p profile initial a b pre larger extension]
    exact member
  obtain ⟨thread,inThread⟩:=((Witness.execution p profile initial a b pre).event_mem event).mp originalMember
  have originalHere : (rankedGraph p (Witness.observed p profile initial a b pre)).event? read=some event := by
    change (Witness.observed p profile initial a b pre).events[read]?=some event
    rw [original_core_event_lookup p profile initial a b pre larger extension read bound]
    exact here
  have originalMemory : (witnessBaseGraph (Witness.observed p profile initial a b pre)).memory? read=some operation:=
    (core_memory_original_eq p profile initial a b pre larger extension read bound).symm.trans coreMemory
  have oldPhysical:=(program_access_physical_iff p profile initial a b pre larger extension event operation access
    member memory (Or.inl accessRead) byte value).mpr physical
  have originalSource:=selected.1.trans
    (program_selected_source_eq p profile initial a b pre larger extension domain bytes byte read bound)
  have originalRf : (rankedGraph p (Witness.observed p profile initial a b pre)).rf byte source read:=
    ⟨originalSource,value,operation,originalMemory,access,accessRead,oldPhysical⟩
  have oldValue:=Witness.ranked_native_read_value p profile initial a b pre thread read event operation access
    inThread originalHere memory accessRead byte value source oldPhysical originalRf
  cases source with
  | initial=>exact oldValue
  | event write=>
    exact (observed_writes_original_iff p profile initial a b pre larger extension domain bytes write byte value).mpr oldValue

#print axioms ranked_program_read_value
end AmpereTiledMatmul.NativeWitness
