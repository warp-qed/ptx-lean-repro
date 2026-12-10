import Common.Proof.Witness.IndependentWriterWitnessRules

namespace PTX.Model.IndependentWriterWitness
set_option autoImplicit false
variable {kernel : KernelLaunch}

/-- The actual synthetic Observer is covered by the same payload evidence
as every other read. This exposes an actual store or the actual local W0;
it neither assumes a Post nor picks an expected observed byte. -/
theorem observed_payload (e : ObservedExecution kernel) (facts : Evidence e)
    (site : GlobalObservationSite) (member : site∈e.domain.sites) :
    (e.observed site.physical=kernel.initial site.physical ∧
      ∀ write written,¬(baseGraph e).toByteGraph.writes write site.physical written) ∨
    ∃ write,(baseGraph e).toByteGraph.writes write site.physical (e.observed site.physical) := by
  let event:=observerEvent kernel.geometry.launch site (e.observed site.physical)
  have observerMember : event∈e.observerEvents:=List.mem_map.mpr ⟨site,member,rfl⟩
  have actualMember : event∈e.events:=List.mem_append_right _ observerMember
  obtain ⟨id,found⟩:=List.mem_iff_getElem?.mp actualMember
  obtain ⟨operation,access,memory,selected,physical⟩:=e.observer_reads_site site member
  have reading : (baseGraph e).toByteGraph.reads id site.physical (e.observed site.physical) := by
    refine ⟨operation,?_,access,selected,physical⟩
    change (e.events[id]?).bind Event.memory?=some operation
    rw [found]
    exact memory
  exact facts.payload id site.physical (e.observed site.physical) reading

/-- Every allocated virtual global byte has an actual site in the output
domain,so its exported value has the same independently proved source split. -/
theorem allocated_observed_payload (e : ObservedExecution kernel) (facts : Evidence e)
    (device : Nat) (offset : BitVec 64) (byte : PhysicalByte)
    (mapped : kernel.memory.layout ⟨.global device,offset⟩=some byte) :
    (e.observed byte=kernel.initial byte ∧
      ∀ write written,¬(baseGraph e).toByteGraph.writes write byte written) ∨
    ∃ write,(baseGraph e).toByteGraph.writes write byte (e.observed byte) := by
  obtain ⟨site,member,same⟩:=List.mem_map.mp (e.domain.covers device offset byte mapped)
  have actual:=observed_payload e facts site member
  simpa only [same] using actual

#print axioms observed_payload
#print axioms allocated_observed_payload
end PTX.Model.IndependentWriterWitness
