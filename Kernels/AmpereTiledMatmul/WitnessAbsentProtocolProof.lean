import Kernels.AmpereTiledMatmul.WitnessEventFormFinalProof

namespace AmpereTiledMatmul.Witness
open PTX.Model
open ExecutionGraph
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

/-- Derived source inventory, NOT a replacement for any consistency field. -/
def SourceGraphForms (g : ExecutionGraph SymbolicByte) : Prop:=
  ∀ id event,g.event? id=some event → SourceEventForm event

variable (g : ExecutionGraph SymbolicByte) (forms : SourceGraphForms g)
include forms

theorem SourceGraphForms.no_mbarrier (id : Nat) : g.mbarrier? id=none := by
  cases he : g.event? id with
  | none => simp [mbarrier?,he]
  | some event =>
    have hp:=forms id event he
    rcases event with ⟨origin,kind⟩
    cases origin <;> cases kind <;> simp_all [SourceEventForm,sourceEventKind,sourceAsyncMemoryForm,mbarrier?]

theorem SourceGraphForms.no_shuffle (id : Nat) : g.shuffle? id=none := by
  cases he : g.event? id with
  | none => simp [shuffle?,he]
  | some event =>
    have hp:=forms id event he
    rcases event with ⟨origin,kind⟩
    cases origin <;> cases kind <;> simp_all [SourceEventForm,sourceEventKind,sourceAsyncMemoryForm,shuffle?,Event.shuffle?]

theorem SourceGraphForms.no_wgmmaIssue (id : Nat) : g.wgmmaIssue? id=none := by
  cases he : g.event? id with
  | none => simp [wgmmaIssue?,he]
  | some event =>
    have hp:=forms id event he
    rcases event with ⟨origin,kind⟩
    cases origin <;> cases kind <;> simp_all [SourceEventForm,sourceEventKind,sourceAsyncMemoryForm,wgmmaIssue?]

theorem SourceGraphForms.no_wgmmaControl (id : Nat) : g.wgmmaControl? id=none := by
  cases he : g.event? id with
  | none => simp [wgmmaControl?,he]
  | some event =>
    have hp:=forms id event he
    rcases event with ⟨origin,kind⟩
    cases origin <;> cases kind <;> simp_all [SourceEventForm,sourceEventKind,sourceAsyncMemoryForm,wgmmaControl?]

theorem SourceGraphForms.no_proxyFence (id : Nat) : g.proxyFence? id=none := by
  cases he : g.event? id with
  | none => simp [proxyFence?,he]
  | some event =>
    have hp:=forms id event he
    rcases event with ⟨origin,kind⟩
    cases origin <;> cases kind <;> simp_all [SourceEventForm,sourceEventKind,sourceAsyncMemoryForm,proxyFence?]

theorem SourceGraphForms.no_placementRead (id : Nat) : g.placementRead? id=none := by
  cases he : g.event? id with
  | none => simp [placementRead?,he]
  | some event =>
    have hp:=forms id event he
    rcases event with ⟨origin,kind⟩
    cases origin <;> cases kind <;> simp_all [SourceEventForm,sourceEventKind,sourceAsyncMemoryForm,placementRead?]


theorem SourceGraphForms.no_mbarrier_kind (id : Nat) (event : Event SymbolicByte)
    (record : MBarrierRecord) (he : g.event? id=some event) : event.kind≠.mbarrier record := by
  intro h
  have hp:=forms id event he
  simp [SourceEventForm,sourceEventKind,sourceAsyncMemoryForm,h] at hp

theorem SourceGraphForms.no_proxy_kind (id : Nat) (event : Event SymbolicByte)
    (fence : ProxyFence) (he : g.event? id=some event) : event.kind≠.proxyFence fence := by
  intro h
  have hp:=forms id event he
  simp [SourceEventForm,sourceEventKind,sourceAsyncMemoryForm,h] at hp

theorem SourceGraphForms.no_complete_tx (issue complete : Nat) : ¬g.bulkCompleteTxOf issue complete := by
  rintro ⟨point,record,address,bytes,control,_,_,_,hm,_⟩
  rw [SourceGraphForms.no_mbarrier g forms] at hm
  cases hm

theorem SourceGraphForms.no_copy_arrival (issue arrival : Nat) : ¬g.copyMBarrierArrivalOf issue arrival := by
  rintro ⟨_,_,_,_,control,_,_,_,hm,_⟩
  rw [SourceGraphForms.no_mbarrier g forms] at hm
  cases hm

theorem SourceGraphForms.no_copy_reserve (issue reserve : Nat) : ¬g.copyMBarrierReserveOf issue reserve := by
  rintro ⟨_,_,_,event,_,control,_,_,he,_,_,_,hk,_⟩
  exact SourceGraphForms.no_mbarrier_kind g forms reserve event control he hk

theorem SourceGraphForms.mbarriers : g.MBarrierProtocol ExecutionGraph.emptyMBarrierMatching := by
  constructor
  · intro object;simp [ExecutionGraph.emptyMBarrierMatching]
  · intro id record hm
    rw [SourceGraphForms.no_mbarrier g forms] at hm
    cases hm
  · intros;simp_all [mbarrierPosition,ExecutionGraph.emptyMBarrierMatching]
  · intro object;rfl
  · intros;simp_all [mbarrierPosition,ExecutionGraph.emptyMBarrierMatching]
  · intros;simp_all [mbarrierPosition,ExecutionGraph.emptyMBarrierMatching]
  · intros;simp_all [mbarrierPosition,ExecutionGraph.emptyMBarrierMatching]
  · intros;simp_all [mbarrierPosition,ExecutionGraph.emptyMBarrierMatching]

theorem SourceGraphForms.shuffles (geometry : LaunchGeometry) (matching : ShuffleMatching) :
    g.ShuffleRules geometry matching := by
  constructor <;> intros <;> simp_all [SourceGraphForms.no_shuffle g forms]

theorem SourceGraphForms.wgmma {kernel : KernelLaunch} (execution : ExecutionCandidate kernel)
    (matching : WgmmaMatching) (controls : WgmmaControlMatching) (cause : PhysicalByte → Rel Nat) :
    g.WgmmaProtocol execution matching controls cause := by
  constructor
  · constructor <;> intros <;> simp_all [SourceGraphForms.no_wgmmaIssue g forms]
  · constructor <;> intros <;> simp_all [SourceGraphForms.no_wgmmaControl g forms]
  · simp [WgmmaResultRule,SourceGraphForms.no_wgmmaIssue g forms]

theorem SourceGraphForms.issue_shape (id : Nat) (point : ProgramPoint) (record : AsyncIssueRecord)
    (found : g.asyncIssue? id=some (point,record)) :
    record.completion=.group .copy ∧ record.identity=⟨point.thread,point.instruction,0⟩ ∧
      point.slot=0 ∧ point.phase=0 := by
  cases he : g.event? id with
  | none=>simp [ExecutionGraph.asyncIssue?,he] at found
  | some event=>
    have hp:=forms id event he
    rcases event with ⟨origin,kind⟩
    cases origin <;> cases kind <;>
      simp_all [SourceEventForm,sourceEventKind,sourceAsyncMemoryForm,ExecutionGraph.asyncIssue?]

theorem SourceGraphForms.bulk_completion : g.BulkCompletionProtocol := by
  constructor
  · intro issue point record address bytes found completion
    have shape:=(SourceGraphForms.issue_shape g forms issue point record found).1
    rw [shape] at completion
    cases completion
  · intro issue first second firstHere _
    exact False.elim (SourceGraphForms.no_complete_tx g forms issue first firstHere)
  · intro id event record count found _ kind _
    exact False.elim (SourceGraphForms.no_mbarrier_kind g forms id event record found kind)

theorem SourceGraphForms.copy_mbarrier_completion :
    g.CopyMBarrierProtocol ExecutionGraph.emptyMBarrierMatching := by
  constructor
  · intro issue point record address increment found completion
    have shape:=(SourceGraphForms.issue_shape g forms issue point record found).1
    rw [shape] at completion
    cases completion
  · intro issue first second firstHere _
    exact False.elim (SourceGraphForms.no_copy_arrival g forms issue first firstHere)
  · intro issue point record address found completion
    have shape:=(SourceGraphForms.issue_shape g forms issue point record found).1
    rw [shape] at completion
    cases completion
  · intro issue first second firstHere _
    exact False.elim (SourceGraphForms.no_copy_reserve g forms issue first firstHere)
  · intro issue reserve arrival _ here
    exact False.elim (SourceGraphForms.no_copy_arrival g forms issue arrival here)
  · intro id event control count drop tx noComplete token found _ kind _
    exact False.elim (SourceGraphForms.no_mbarrier_kind g forms id event control found kind)
  · intro id control count found _
    rw [SourceGraphForms.no_mbarrier g forms] at found
    cases found


theorem SourceGraphForms.memory_shape (id : Nat) (operation : MemoryOperation SymbolicByte)
    (found : g.memory? id=some operation) :
    operation.attributes.proxy=.generic ∧
      ((operation.kind=.load ∧ operation.write=none) ∨
       (operation.kind=.store ∧ operation.read=none)) := by
  cases he : g.event? id with
  | none=>simp [ExecutionGraph.memory?,he] at found
  | some event=>
    have hp:=forms id event he
    rcases event with ⟨origin,kind⟩
    cases kind <;> simp_all [SourceEventForm,sourceEventKind,sourceAsyncMemoryForm,ExecutionGraph.memory?,Event.memory?]



theorem SourceGraphForms.async_memory_shape (id : Nat) (event : Event SymbolicByte)
    (operation : MemoryOperation SymbolicByte) (issuer : ThreadId) (clock agent slot : Nat)
    (found : g.event? id=some event) (memory : event.memory?=some operation)
    (origin : event.origin=.asynchronous issuer clock agent slot) :
    agent=0 ∧ ((operation.kind=.load ∧ operation.write=none ∧ slot=0) ∨
      (operation.kind=.store ∧ operation.read=none ∧ slot=1)) := by
  have kind : event.kind=.memory operation:=by
    cases actual : event.kind <;> simp_all [Event.memory?]
  have shape:=(forms id event found).2.2
  simp only [sourceEventKind,kind,sourceAsyncMemoryForm,origin] at shape
  rcases shape with ⟨_,facets,agentZero,roles⟩
  rcases facets with ⟨load,noWrite⟩|⟨store,noRead⟩ <;>
    rcases roles with ⟨readKind,readSlot⟩|⟨writeKind,writeSlot⟩ <;> simp_all


theorem SourceGraphForms.no_release (id : Nat) (event : Event SymbolicByte)
    (found : g.event? id=some event) : event.hasRelease=false := (forms id event found).2.1

theorem SourceGraphForms.no_sc (id : Nat) : ¬g.isSC id := by
  rintro ⟨event,found,scope,kind⟩
  have hp:=(forms id event found).2.2
  simp [sourceEventKind,sourceAsyncMemoryForm,kind] at hp

theorem SourceGraphForms.placement (geometry : LaunchGeometry) :
    g.PlacementRules geometry.threads HardwarePlacementWitness.empty :=
  ExecutionGraph.placement_rules_of_no_reads g geometry.threads HardwarePlacementWitness.empty
    (SourceGraphForms.no_placementRead g forms)

omit forms in
theorem observed_graph_forms (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat) (pre : Pre p initial a b)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat) :
    SourceGraphForms ((observed p profile initial a b pre).toGraph rf co sc) :=
  observed_event_form p profile initial a b pre rf co sc

#print axioms SourceGraphForms.issue_shape
#print axioms SourceGraphForms.mbarriers
#print axioms SourceGraphForms.bulk_completion
#print axioms SourceGraphForms.copy_mbarrier_completion
#print axioms SourceGraphForms.shuffles
#print axioms SourceGraphForms.wgmma
#print axioms SourceGraphForms.placement
end AmpereTiledMatmul.Witness
