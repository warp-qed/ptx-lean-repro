import Kernels.AmpereTiledMatmul.NativeWitnessObserverRankFrameProof

namespace AmpereTiledMatmul.NativeWitness
open PTX.Model NativeFrame Witness
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

section
variable (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat) (pre : Pre p initial a b)
    (larger : MemoryEnvironment) (extension : Source.NativeMemoryExtends (memory p) larger)

theorem core_memory_in_program (id : Nat) (operation : MemoryOperation SymbolicByte)
    (found : (programGraph p profile initial a b pre larger).memory? id=some operation) :
    ∃ event,event∈(execution p profile initial a b pre larger).events ∧
      (programGraph p profile initial a b pre larger).event? id=some event ∧ event.memory?=some operation := by
  cases here : (programGraph p profile initial a b pre larger).event? id with
  | none=>simp [ExecutionGraph.memory?,here] at found
  | some event=>
    have memory : event.memory?=some operation:=by simpa only [ExecutionGraph.memory?,here,Option.bind_some] using found
    have member : event∈coreEvents p profile initial a b pre larger:=List.mem_of_getElem? here
    simp only [coreEvents,List.mem_append,List.mem_singleton] at member
    rcases member with (start | program) | finish
    · subst event;cases memory
    · exact ⟨event,program,rfl,memory⟩
    · subst event;cases memory

include extension in
theorem core_memory_original_eq (id : Nat)
    (bound : id<(coreEvents p profile initial a b pre larger).length) :
    (programGraph p profile initial a b pre larger).memory? id=
      (witnessBaseGraph (Witness.observed p profile initial a b pre)).memory? id := by
  change ((coreEvents p profile initial a b pre larger)[id]?).bind Event.memory?=
    ((Witness.observed p profile initial a b pre).events[id]?).bind Event.memory?
  rw [original_core_event_lookup p profile initial a b pre larger extension id bound]

include extension in
/-- Exact actual program write byte/value correspondence, not merely
allocation-number or footprint-width equality. -/
theorem core_writes_original_iff (id : Nat)
    (bound : id<(coreEvents p profile initial a b pre larger).length) (byte : PhysicalByte) (value : SymbolicByte) :
    (programGraph p profile initial a b pre larger).toByteGraph.writes id byte value ↔
      (witnessBaseGraph (Witness.observed p profile initial a b pre)).toByteGraph.writes id byte value := by
  constructor
  · rintro ⟨operation,found,access,writing,physical⟩
    change (programGraph p profile initial a b pre larger).memory? id=some operation at found
    obtain ⟨event,member,_,memory⟩:=core_memory_in_program p profile initial a b pre larger id operation found
    have originalMemory:=(core_memory_original_eq p profile initial a b pre larger extension id bound).symm.trans found
    have oldPhysical:=(program_access_physical_iff p profile initial a b pre larger extension event operation access
      member memory (Or.inr writing) byte value).mpr physical
    exact ⟨operation,originalMemory,access,writing,oldPhysical⟩
  · rintro ⟨operation,found,access,writing,physical⟩
    change (witnessBaseGraph (Witness.observed p profile initial a b pre)).memory? id=some operation at found
    have currentMemory:=(core_memory_original_eq p profile initial a b pre larger extension id bound).trans found
    change access.atPhysical (memory p).layout byte value at physical
    exact ⟨operation,currentMemory,access,writing,extension.physical_forward access byte value physical⟩

include extension in
theorem original_and_current_core_eq :
    coreEvents p profile initial a b pre larger=coreEvents p profile initial a b pre (memory p) :=
  congrArg (fun events=>[⟨.boundary p.launch,.boundary .kernelStart⟩]++events++
    [⟨.boundary p.launch,.boundary .kernelEnd⟩])
    (program_events_eq p profile initial a b pre larger extension)

include extension in
/-- Observers never add writes, so ALL actual full-graph write byte/value
relations agree with the constructed original candidate at the same IDs. -/
theorem observed_writes_original_iff (domain : GlobalObservationDomain larger.layout)
    (bytes : PhysicalByte → SymbolicByte) (id : Nat) (byte : PhysicalByte) (value : SymbolicByte) :
    (witnessBaseGraph (observed p profile initial a b pre larger domain bytes)).toByteGraph.writes id byte value ↔
      (witnessBaseGraph (Witness.observed p profile initial a b pre)).toByteGraph.writes id byte value := by
  constructor
  · intro written
    obtain ⟨bound,actual⟩:=observed_write_in_core p profile initial a b pre larger domain bytes id byte value written
    exact (core_writes_original_iff p profile initial a b pre larger extension id bound byte value).mp actual
  · intro written
    have oldInventory:=observed_write_in_core p profile initial a b pre (memory p)
      (observationDomain p initial a b pre) (Witness.finalByte p initial a b) id byte value written
    have bound : id<(coreEvents p profile initial a b pre larger).length:=by
      rw [original_and_current_core_eq p profile initial a b pre larger extension]
      exact oldInventory.1
    exact (core_written_iff p profile initial a b pre larger domain bytes id bound byte value).mp
      ((core_writes_original_iff p profile initial a b pre larger extension id bound byte value).mpr written)

end
#print axioms core_writes_original_iff
#print axioms observed_writes_original_iff
end AmpereTiledMatmul.NativeWitness
