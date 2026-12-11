import Common.PTX.Observation.Observation
import Mathlib.Data.List.Nodup

namespace PTX.Model
set_option autoImplicit false

/-- Paper §3.4: allocated global storage is the physical image of global
virtual addresses. Different virtual aliases may denote the same byte. -/
def AllocatedGlobalByte (layout : Layout) (byte : PhysicalByte) : Prop :=
  ∃ device offset, layout ⟨.global device, offset⟩ = some byte

namespace GlobalObservationDomain
variable {layout : Layout} (domain : GlobalObservationDomain layout)

/-- The representation neither omits allocated global bytes nor adds an
unallocated/non-global physical byte. No layout injectivity is assumed. -/
theorem physical_mem_iff_allocated (byte : PhysicalByte) :
    byte ∈ domain.sites.map GlobalObservationSite.physical ↔
      AllocatedGlobalByte layout byte := by
  constructor
  · intro member
    obtain ⟨site, member, same⟩ := List.mem_map.mp member
    obtain ⟨device, global⟩ := domain.global site member
    refine ⟨device, site.address.offset, ?_⟩
    rw [← global]
    exact (domain.resolved site member).trans (congrArg some same)
  · rintro ⟨device, offset, resolved⟩
    exact domain.covers device offset byte resolved

/-- Physical identity selects exactly one actual site, even when several
global virtual addresses resolve to that byte. -/
theorem unique_site (byte : PhysicalByte) (allocated : AllocatedGlobalByte layout byte) :
    ∃! site, site ∈ domain.sites ∧ site.physical = byte := by
  obtain ⟨site, member, same⟩ :=
    List.mem_map.mp ((domain.physical_mem_iff_allocated byte).mpr allocated)
  refine ⟨site, ⟨member, same⟩, ?_⟩
  intro other otherSpec
  have distinct := List.Nodup.of_map GlobalObservationSite.physical domain.unique
  exact (List.nodup_map_iff_inj_on distinct).mp domain.unique other otherSpec.1
    site member (otherSpec.2.trans same.symm)

/-- An actual observer event reads precisely the selected physical byte and
its supplied payload. This describes reads, not consistency or a last writer. -/
theorem observer_reads_iff (site : GlobalObservationSite) (member : site ∈ domain.sites)
    (launch : LaunchId) (payload : SymbolicByte) (byte : PhysicalByte) (value : SymbolicByte) :
    (∃ operation, (observerEvent launch site payload).memory? = some operation ∧
      operation.reads layout byte value) ↔ byte = site.physical ∧ value = payload := by
  constructor
  · rintro ⟨operation, found, access, reading, physical⟩
    have opEq : operation =
        ⟨.observer launch, .load, ⟨.relaxed, some .sys, .generic⟩,
          some ⟨singletonFootprint site.address, fun _ => payload⟩, none⟩ := by
      simpa [observerEvent, Event.memory?] using found.symm
    subst operation
    cases reading
    exact observer_access_physical_unique layout site payload byte value
      (domain.resolved site member) physical
  · rintro ⟨sameByte, sameValue⟩
    subst byte
    subst value
    refine ⟨_, rfl, _, rfl, site.address, ?_, domain.resolved site member⟩
    simpa only [singletonFootprint_byte] using
      (MemoryAccess.atAddress_byteAt
        (MemoryAccess.mk (singletonFootprint site.address) (fun _ => payload))
        ⟨0, by simp [singletonFootprint]⟩)

end GlobalObservationDomain

namespace ObservedExecution
open Classical
variable {kernel : KernelLaunch} (execution : ObservedExecution kernel)

/-- Exactly the physical global image is read by the actual appended observer
events, and each read carries the corresponding candidate payload. -/
theorem observerEvents_reads_iff (byte : PhysicalByte) (value : SymbolicByte) :
    (∃ event ∈ execution.observerEvents, ∃ operation,
      event.memory? = some operation ∧ operation.reads kernel.memory.layout byte value) ↔
      AllocatedGlobalByte kernel.memory.layout byte ∧ value = execution.observed byte := by
  constructor
  · rintro ⟨event, member, operation, found, reading⟩
    obtain ⟨site, siteMember, sameEvent⟩ := List.mem_map.mp member
    subst event
    obtain ⟨sameByte, sameValue⟩ :=
      (execution.domain.observer_reads_iff site siteMember kernel.geometry.launch
        (execution.observed site.physical) byte value).mp ⟨operation, found, reading⟩
    refine ⟨(execution.domain.physical_mem_iff_allocated byte).mp ?_, ?_⟩
    · exact List.mem_map.mpr ⟨site, siteMember, sameByte.symm⟩
    · exact sameValue.trans (congrArg execution.observed sameByte.symm)
  · rintro ⟨allocated, sameValue⟩
    subst value
    obtain ⟨site, ⟨member, sameByte⟩, _⟩ := execution.domain.unique_site byte allocated
    refine ⟨observerEvent kernel.geometry.launch site (execution.observed site.physical),
      List.mem_map.mpr ⟨site, member, rfl⟩, ?_⟩
    exact (execution.domain.observer_reads_iff site member kernel.geometry.launch
      (execution.observed site.physical) byte (execution.observed byte)).mpr
        ⟨sameByte.symm, congrArg execution.observed sameByte.symm⟩

/-- Physical-byte representatives also give distinct actual observer events.
This excludes duplicate synthetic reads, not just duplicate byte names. -/
theorem observerEvents_nodup : execution.observerEvents.Nodup := by
  have siteDistinct := List.Nodup.of_map GlobalObservationSite.physical execution.domain.unique
  apply (List.nodup_map_iff_inj_on siteDistinct).mpr
  intro left leftMember right rightMember sameEvent
  have sameAddress : left.address = right.address := by
    exact (EventOrigin.observer.inj (congrArg Event.origin sameEvent)).2
  have samePhysical : left.physical = right.physical := by
    apply Option.some.inj
    exact (execution.domain.resolved left leftMember).symm.trans
      ((congrArg kernel.memory.layout sameAddress).trans
        (execution.domain.resolved right rightMember))
  exact (List.nodup_map_iff_inj_on siteDistinct).mp execution.domain.unique
    left leftMember right rightMember samePhysical

/-- The output map on every allocated global byte is exactly its actual
observer payload; outside that physical image it is the original byte map. -/
theorem observe_global_specification (byte : PhysicalByte) :
    execution.observe byte =
      if AllocatedGlobalByte kernel.memory.layout byte then execution.observed byte
      else kernel.initial byte := by
  classical
  simp only [observe, execution.domain.physical_mem_iff_allocated]

end ObservedExecution

#print axioms GlobalObservationDomain.physical_mem_iff_allocated
#print axioms GlobalObservationDomain.unique_site
#print axioms GlobalObservationDomain.observer_reads_iff
#print axioms ObservedExecution.observerEvents_reads_iff
#print axioms ObservedExecution.observerEvents_nodup
#print axioms ObservedExecution.observe_global_specification
end PTX.Model
