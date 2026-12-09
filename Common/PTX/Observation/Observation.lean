import Common.PTX.Execution.Execution
import Common.PTX.MemoryModel.Relations.ProxyOrdering

namespace PTX.Model

structure GlobalObservationSite where
  address : ByteAddress
  physical : PhysicalByte
  deriving DecidableEq

/-- One virtual representative per allocated global physical byte. Aliases
are covered by physical identity rather than duplicate synthetic reads. -/
structure GlobalObservationDomain (layout : Layout) where
  sites : List GlobalObservationSite
  global : ∀ site ∈ sites, ∃ device, site.address.space = .global device
  resolved : ∀ site ∈ sites, layout site.address = some site.physical
  unique : (sites.map GlobalObservationSite.physical).Nodup
  covers : ∀ device offset physical,
    layout ⟨.global device, offset⟩ = some physical →
    physical ∈ sites.map GlobalObservationSite.physical

def singletonFootprint (address : ByteAddress) : Footprint :=
  { space := address.space
    base := address.offset
    size := 1
    positive := by decide
    noWrap := by have h := address.offset.isLt; omega }

theorem singletonFootprint_byte (address : ByteAddress) :
    (singletonFootprint address).byteAt ⟨0, by simp [singletonFootprint]⟩ = address := by
  cases address
  simp [singletonFootprint, Footprint.byteAt]

/-- A synthetic byte read after synchronized kernel completion. These are
logical observations, not claims that a PTX ld.b8 decodes real fragments. -/
def observerEvent (launch : LaunchId) (site : GlobalObservationSite)
    (value : SymbolicByte) : Event SymbolicByte :=
  { origin := .observer launch site.address
    kind := .memory
      { issuer := .observer launch
        kind := .load
        attributes := ⟨.relaxed, some .sys, .generic⟩
        read := some ⟨singletonFootprint site.address, fun _ => value⟩
        write := none } }

structure ObservedExecution (kernel : KernelLaunch) where
  execution : ExecutionCandidate kernel
  domain : GlobalObservationDomain kernel.memory.layout
  observed : PhysicalByte → SymbolicByte

namespace ObservedExecution
variable {kernel : KernelLaunch}

def observerEvents (e : ObservedExecution kernel) : List (Event SymbolicByte) :=
  e.domain.sites.map (fun site =>
    observerEvent kernel.geometry.launch site (e.observed site.physical))

/-- Boundaries and observations are appended as logical events. Their position
in this list adds no ordering; completionSW supplies the actual API edges. -/
noncomputable def events (e : ObservedExecution kernel) : List (Event SymbolicByte) :=
  [{ origin := .boundary kernel.geometry.launch, kind := .boundary .kernelStart }] ++
  e.execution.events ++
  [{ origin := .boundary kernel.geometry.launch, kind := .boundary .kernelEnd }] ++
  e.observerEvents

noncomputable def toGraph (e : ObservedExecution kernel)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop)
    (sc : Rel Nat) : ExecutionGraph SymbolicByte :=
  { events := e.events
    layout := kernel.memory.layout
    initial := kernel.initial
    rf := rf
    co := co
    sc := sc }

/-- The final global byte map comes from synthetic read payloads. Bytes outside
allocated global storage are framed by the initial map for sequential reuse.
No postcondition or last-writer rule is assumed by this definition. -/
noncomputable def observe (e : ObservedExecution kernel) : InitialMemory := by
  classical
  exact fun physical =>
    if physical ∈ e.domain.sites.map GlobalObservationSite.physical
    then e.observed physical else kernel.initial physical

theorem observe_allocated (e : ObservedExecution kernel)
    (device : Nat) (offset : BitVec 64) (physical : PhysicalByte)
    (h : kernel.memory.layout ⟨.global device, offset⟩ = some physical) :
    e.observe physical = e.observed physical := by
  classical
  simp only [observe, ite_eq_left (e.domain.covers device offset physical h)]

theorem observe_outside_global (e : ObservedExecution kernel)
    (physical : PhysicalByte)
    (h : physical ∉ e.domain.sites.map GlobalObservationSite.physical) :
    e.observe physical = kernel.initial physical := by
  classical
  simp only [observe, ite_eq_right h]

theorem observer_reads_site (e : ObservedExecution kernel)
    (site : GlobalObservationSite) (hsite : site ∈ e.domain.sites) :
    let event := observerEvent kernel.geometry.launch site (e.observed site.physical)
    ∃ operation access,
      event.memory? = some operation ∧ operation.read = some access ∧
      access.atPhysical kernel.memory.layout site.physical (e.observed site.physical) := by
  dsimp
  refine ⟨_, _, rfl, rfl, ?_⟩
  refine ⟨site.address, ?_, e.domain.resolved site hsite⟩
  have h := MemoryAccess.atAddress_byteAt
    (MemoryAccess.mk (singletonFootprint site.address) (fun _ => e.observed site.physical))
    ⟨0, by simp [singletonFootprint]⟩
  simpa only [singletonFootprint_byte] using h

end ObservedExecution
end PTX.Model

namespace PTX.Model

theorem observer_access_physical_unique (layout : Layout) (site : GlobalObservationSite)
    (value : SymbolicByte) (byte : PhysicalByte) (readValue : SymbolicByte)
    (resolved : layout site.address=some site.physical)
    (h : (MemoryAccess.mk (singletonFootprint site.address) (fun _ => value)).atPhysical layout byte readValue) :
    byte=site.physical ∧ readValue=value := by
  obtain ⟨address,hv,hl⟩ := h
  have hc : (singletonFootprint site.address).contains address := by
    by_contra hn
    simp [MemoryAccess.atAddress,hn] at hv
  have ha : address=site.address := by
    have hb := hc.2
    change site.address.offset.toNat ≤ address.offset.toNat ∧
      address.offset.toNat<site.address.offset.toNat+1 at hb
    have hoff : address.offset=site.address.offset := BitVec.eq_of_toNat_eq (by omega)
    have hs : address.space=site.address.space := hc.1
    cases address
    cases hs
    cases hoff
    rfl
  subst address
  refine ⟨Option.some.inj (hl.symm.trans resolved),?_⟩
  have hcanonical := MemoryAccess.atAddress_byteAt
    (MemoryAccess.mk (singletonFootprint site.address) (fun _ => value))
    ⟨0,by simp [singletonFootprint]⟩
  rw [singletonFootprint_byte] at hcanonical
  exact Option.some.inj (hv.symm.trans hcanonical)

#print axioms observer_access_physical_unique
end PTX.Model
