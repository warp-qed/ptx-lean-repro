import Kernels.AmpereTiledMatmul.NativeWitnessObservedFrameProof
import Kernels.AmpereTiledMatmul.WitnessMemoryOrderProof

namespace AmpereTiledMatmul.NativeWitness
open PTX.Model NativeFrame Witness
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

/-- Lookup prefix of actual events, including real API boundaries. This is
a proof-side write inventory; it does not replace the full observation graph. -/
noncomputable def coreEvents (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat) (pre : Pre p initial a b)
    (larger : MemoryEnvironment) : List (Event SymbolicByte) :=
  [⟨.boundary p.launch,.boundary .kernelStart⟩]++(execution p profile initial a b pre larger).events++
    [⟨.boundary p.launch,.boundary .kernelEnd⟩]

noncomputable def programGraph (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat) (pre : Pre p initial a b)
    (larger : MemoryEnvironment) : ExecutionGraph SymbolicByte :=
  {events:=coreEvents p profile initial a b pre larger,layout:=larger.layout,initial:=initial,
   rf:=fun _ _ _=>False,co:=fun _ _ _=>False,sc:=fun _ _=>False}

section
variable (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat) (pre : Pre p initial a b)
    (larger : MemoryEnvironment) (extension : Source.NativeMemoryExtends (memory p) larger)
    (domain : GlobalObservationDomain larger.layout) (bytes : PhysicalByte → SymbolicByte)

theorem observed_events_eq :
    (observed p profile initial a b pre larger domain bytes).events=
      coreEvents p profile initial a b pre larger++
        (observed p profile initial a b pre larger domain bytes).observerEvents := rfl

theorem core_event_lookup (id : Nat)
    (inside : id<(coreEvents p profile initial a b pre larger).length) :
    (observed p profile initial a b pre larger domain bytes).events[id]?=
      (coreEvents p profile initial a b pre larger)[id]? := by
  rw [observed_events_eq]
  exact List.getElem?_append_left inside

theorem core_written_iff (id : Nat) (inside : id<(coreEvents p profile initial a b pre larger).length)
    (byte : PhysicalByte) (value : SymbolicByte) :
    (programGraph p profile initial a b pre larger).toByteGraph.writes id byte value ↔
      (witnessBaseGraph (observed p profile initial a b pre larger domain bytes)).toByteGraph.writes id byte value := by
  change (∃ op,((coreEvents p profile initial a b pre larger)[id]?).bind Event.memory?=some op ∧
      op.writes larger.layout byte value) ↔
    (∃ op,((observed p profile initial a b pre larger domain bytes).events[id]?).bind Event.memory?=some op ∧
      op.writes larger.layout byte value)
  rw [core_event_lookup p profile initial a b pre larger domain bytes id inside]

/-- Every full-graph write is in the unchanged actual program/API prefix.
All additional Observer events remain present and are proved to have no write. -/
theorem observed_write_in_core (id : Nat) (byte : PhysicalByte) (value : SymbolicByte)
    (written : (witnessBaseGraph (observed p profile initial a b pre larger domain bytes)).toByteGraph.writes id byte value) :
    id<(coreEvents p profile initial a b pre larger).length ∧
      (programGraph p profile initial a b pre larger).toByteGraph.writes id byte value := by
  let e:=observed p profile initial a b pre larger domain bytes
  have bound : id<(coreEvents p profile initial a b pre larger).length := by
    by_contra outside
    obtain ⟨operation,found,access,writing,physical⟩:=written
    change (e.events[id]?).bind Event.memory?=some operation at found
    cases here : e.events[id]? with
    | none=>simp [here] at found
    | some event=>
      have memory : event.memory?=some operation:=by simpa only [here,Option.bind_some] using found
      have tailLookup : e.observerEvents[id-(coreEvents p profile initial a b pre larger).length]?=some event:=by
        have all:=here
        change (observed p profile initial a b pre larger domain bytes).events[id]?=some event at all
        rw [observed_events_eq,List.getElem?_append_right (by omega)] at all
        exact all
      have member : event∈e.observerEvents:=List.mem_of_getElem? tailLookup
      obtain ⟨site,_,same⟩:=List.mem_map.mp member
      subst event
      simp only [observerEvent,Event.memory?,Option.some.injEq] at memory
      subst operation
      cases writing
  exact ⟨bound,(core_written_iff p profile initial a b pre larger domain bytes id bound byte value).mpr written⟩

include extension in
/-- Actual source footprints remain fully mapped in the original layout.
This uses positive run preservation, without assuming new consistency. -/
theorem program_access_physical_iff (event : Event SymbolicByte)
    (operation : MemoryOperation SymbolicByte) (access : MemoryAccess SymbolicByte)
    (member : event∈(execution p profile initial a b pre larger).events)
    (selected : event.memory?=some operation) (facet : operation.read=some access ∨ operation.write=some access)
    (byte : PhysicalByte) (value : SymbolicByte) :
    access.atPhysical (memory p).layout byte value ↔ access.atPhysical larger.layout byte value := by
  have original : event∈(Witness.execution p profile initial a b pre).events:=by
    rw [←program_events_eq p profile initial a b pre larger extension]
    exact member
  have ready:=(Witness.execution p profile initial a b pre).events_memory_ready event operation original selected
  exact extension.allocated_access_physical_iff access (ready.2 access facet) byte value

end
#print axioms observed_events_eq
#print axioms core_written_iff
#print axioms observed_write_in_core
#print axioms program_access_physical_iff
end AmpereTiledMatmul.NativeWitness
