import Common.Proof.Correspondence.RaceSpecification
import Common.Proof.Execution.State.ByteGraphFacetRules
import Common.Proof.Relations.CauseEndpointRules
import Common.Proof.Relations.CausalityAbsenceRules

namespace PTX.Model.ExecutionGraph
variable {Byte : Type}

/-- With actual proxy-fence events absent, explicit/API preservation cannot
create an order outside base. Ordinary barriers,release/acquire and SC remain
in that same supplied base; no global-transitive final cause is assumed. -/
theorem proxyPreservedBaseFor_into_base_without_switches
    (graph : ExecutionGraph Byte) (base : Rel Nat)
    (transitive : Rel.Transitive base) (completion : Rel.Subset graph.completionSW base)
    (noProxy : ∀ id event fence,graph.event? id=some event → event.kind≠.proxyFence fence)
    (byte : PhysicalByte) (x y : Nat)
    (preserved : graph.proxyPreservedBaseFor base byte x y) : base x y := by
  rcases preserved with (bidirectional | directional) | api
  · obtain ⟨ax,ay,px,py,_,_,_,_,path⟩:=bidirectional
    rcases path with generic | block | source | destination | both
    · exact generic.2.2.2
    · exact block.2.2.2
    · obtain ⟨_,fence,bridge,_⟩:=source
      obtain ⟨event,record,source,here,kind,_⟩:=bridge
      exact False.elim (noProxy fence event record here kind)
    · obtain ⟨_,fence,bridge,_⟩:=destination
      obtain ⟨event,record,destination,here,kind,_⟩:=bridge
      exact False.elim (noProxy fence event record here kind)
    · obtain ⟨fence,last,source,_⟩:=both
      obtain ⟨event,record,origin,here,kind,_⟩:=source
      exact False.elim (noProxy fence event record here kind)
  · obtain ⟨ax,ay,release,acquire,_,_,_,_,fences,_⟩:=directional
    obtain ⟨rp,ap,releaseFence,acquireFence,found,_⟩:=fences
    unfold proxyFence? at found
    cases here : graph.event? release with
    | none=>simp [here] at found
    | some event=>
      have impossible:=noProxy release event releaseFence here
      cases origin : event.origin <;> cases kind : event.kind <;>
        simp_all
  · obtain ⟨ax,ay,px,py,first,last,_,_,_,_,_,before,sync,after⟩:=api
    have middle:=completion sync
    have left : base x last := by
      rcases before with same | before
      · subst first;exact middle
      · exact transitive before middle
    rcases after with same | after
    · subst last;exact left
    · exact transitive left after

/-- A normal form for the ACTUAL integrated cause, under actual event absence.
The result has no physical-byte index; completion visibility is not discarded
by a new interpreter or moved into base in the general model. -/
theorem wgmmaAwareCause_order_without_switches
    (graph : ExecutionGraph Byte) (barriers : BarrierMatching) (mbarriers : MBarrierMatching)
    (noBarrier : ∀ id,graph.mbarrier? id=none)
    (noWait : ∀ id,graph.asyncWait? id=none)
    (noProxy : ∀ id event fence,graph.event? id=some event → event.kind≠.proxyFence fence)
    (byte : PhysicalByte) (x y : Nat)
    (cause : graph.wgmmaAwareCause barriers mbarriers byte x y) :
    graph.wgmmaAwareBaseCausality barriers mbarriers x y ∨
      ∃ middle,graph.toByteGraph.Observation graph.po x middle ∧
        graph.wgmmaAwareBaseCausality barriers mbarriers middle y := by
  have completion : Rel.Subset graph.completionSW
      (graph.wgmmaAwareBaseCausality barriers mbarriers) := by
    intro first last sync
    exact graph.copy_aware_base_subset_wgmma_base barriers mbarriers
      (graph.ordinary_base_subset_copy_aware_base barriers mbarriers
        (graph.sw_into_ordinary_base barriers (Or.inr (Or.inr (Or.inr sync)))))
  have ordered:=graph.wgmmaAwareCause_iff_without_completions
    barriers mbarriers noBarrier noWait byte x y |>.mp cause
  rcases ordered with preserved | ⟨middle,observation,preserved⟩
  · exact Or.inl (graph.proxyPreservedBaseFor_into_base_without_switches _
      (by intro a b c first last;exact Rel.tc_trans first last) completion noProxy byte x y preserved)
  · exact Or.inr ⟨middle,observation,
      graph.proxyPreservedBaseFor_into_base_without_switches _
        (by intro a b c first last;exact Rel.tc_trans first last)
        completion noProxy byte middle y preserved⟩

/-- Completely overlapping real operation facets let one choose the SAME
virtual address for both accesses at any conflicting physical byte. No
injectivity of the original layout is needed. -/
theorem uniform_conflict_common_address (graph : ExecutionGraph Byte)
    (byte : PhysicalByte) (x y : Nat)
    (uniform : graph.toByteGraph.uniformSize x y)
    (conflict : graph.toByteGraph.conflictAt byte x y)
    (fixed : graph.eventLayouts=none := by first | assumption | rfl) :
    ∃ address,graph.accessesAddress x address byte ∧ graph.accessesAddress y address byte := by
  rcases graph with ⟨events,layout,initial,rf,co,sc,contexts⟩
  cases fixed
  let graph : ExecutionGraph Byte := ⟨events,layout,initial,rf,co,sc,none⟩

  obtain ⟨⟨first,source,value,firstFound,sourceFacet,address,reading,mapped⟩,
    ⟨last,destination,other,lastFound,destinationFacet,_⟩⟩:=
      graph.toByteGraph.conflictAt_access_endpoints byte x y conflict
  have inside : source.footprint.contains address := by
    unfold MemoryAccess.atAddress at reading
    split at reading
    · assumption
    · cases reading
  have interval:=uniform first last source destination
    firstFound lastFound sourceFacet destinationFacet
  exact ⟨address,⟨mapped,first,source,firstFound,sourceFacet,inside⟩,
    mapped,last,destination,lastFound,destinationFacet,
    Footprint.contains_of_complete _ _ ⟨interval.1.symm,interval.2.1.symm,interval.2.2.symm⟩ address inside⟩

/-- Uniform-byte transfer is DERIVED here for generic endpoints when actual
proxy switching and completion events are absent. It is not a Kernel Pre,
not an assumption about the unrestricted ranged-proxy case. -/
theorem wgmmaAwareCause_uniform_transfer_without_switches
    (graph : ExecutionGraph Byte) (barriers : BarrierMatching) (mbarriers : MBarrierMatching)
    (noBarrier : ∀ id,graph.mbarrier? id=none)
    (noWait : ∀ id,graph.asyncWait? id=none)
    (noProxy : ∀ id event fence,graph.event? id=some event → event.kind≠.proxyFence fence)
    (wellFormed : ∀ id operation,graph.memory? id=some operation → operation.wellFormed)
    (x y : Nat) (genericX : graph.memoryProxy x .generic) (genericY : graph.memoryProxy y .generic)
    (uniform : graph.toByteGraph.uniformSize x y)
    (byte : PhysicalByte) (conflict : graph.toByteGraph.conflictAt byte x y)
    (ordered : ByteGraph.ByteUnionCause (graph.wgmmaAwareCause barriers mbarriers) x y)
    (fixed : graph.eventLayouts=none := by first | assumption | rfl) :
    graph.wgmmaAwareCause barriers mbarriers byte x y := by
  rcases graph with ⟨events,layout,initial,rf,co,sc,contexts⟩
  cases fixed
  let graph : ExecutionGraph Byte := ⟨events,layout,initial,rf,co,sc,none⟩

  obtain ⟨oldByte,oldCause⟩:=ordered
  have normal:=graph.wgmmaAwareCause_order_without_switches barriers mbarriers
    noBarrier noWait noProxy oldByte x y oldCause
  obtain ⟨address,source,destination⟩:=graph.uniform_conflict_common_address byte x y uniform conflict
  apply (graph.wgmmaAwareCause_iff_without_completions
    barriers mbarriers noBarrier noWait byte x y).mpr
  rcases normal with base | ⟨middle,observation,base⟩
  · exact graph.generic_cause_for_base _ byte x y address source destination genericX genericY base
  · obtain ⟨first,firstFound⟩:=observation.endpoints.1
    obtain ⟨last,lastFound⟩:=observation.endpoints.2
    obtain ⟨actual,actualFound,actualProxy⟩:=genericX
    have same:=Option.some.inj (actualFound.symm.trans firstFound)
    subst actual
    have middleProxy : graph.memoryProxy middle .generic :=
      ⟨last,lastFound,(observation.same_proxy first last firstFound lastFound).symm.trans actualProxy⟩
    have middleAccess:=(graph.observation_accessesAddress_iff x middle address byte observation
      (fun id operation _ found=>wellFormed id operation found)).mp source
    refine Or.inr ⟨middle,observation,Or.inl (Or.inl
      ⟨address,address,.generic,.generic,middleAccess,destination,middleProxy,genericY,?_⟩)⟩
    exact Or.inl ⟨Or.inl ⟨rfl,base⟩,rfl,rfl,base⟩

theorem uniform_dataRace_iff_operation_race_without_switches
    (graph : ExecutionGraph Byte) (barriers : BarrierMatching) (mbarriers : MBarrierMatching)
    (noBarrier : ∀ id,graph.mbarrier? id=none)
    (noWait : ∀ id,graph.asyncWait? id=none)
    (noProxy : ∀ id event fence,graph.event? id=some event → event.kind≠.proxyFence fence)
    (wellFormed : ∀ id operation,graph.memory? id=some operation → operation.wellFormed)
    (allocated : ∀ id operation access,graph.memory? id=some operation →
      (operation.read=some access ∨ operation.write=some access) → access.footprint.allocated graph.layout)
    (x y : Nat) (genericX : graph.memoryProxy x .generic) (genericY : graph.memoryProxy y .generic)
    (uniform : graph.toByteGraph.uniformSize x y)
    (fixed : graph.eventLayouts=none := by first | assumption | rfl) :
    graph.toByteGraph.dataRace graph.po (graph.wgmmaAwareCause barriers mbarriers) x y ↔
      graph.toByteGraph.OperationRaceSpecification graph.po
        (graph.wgmmaAwareCause barriers mbarriers) x y := by
  rcases graph with ⟨events,layout,initial,rf,co,sc,contexts⟩
  cases fixed
  let graph : ExecutionGraph Byte := ⟨events,layout,initial,rf,co,sc,none⟩

  have reverse : graph.toByteGraph.uniformSize y x := by
    intro last first destination source lastFound firstFound destinationFacet sourceFacet
    have same:=uniform first last source destination firstFound lastFound sourceFacet destinationFacet
    exact ⟨same.1.symm,same.2.1.symm,same.2.2.symm⟩
  apply graph.toByteGraph.dataRace_iff_operation_race_of_uniform_cause (fixed:=rfl) graph.po _
    x y (fun id op _ found=>wellFormed id op found)
    (fun id op access _ found facet=>allocated id op access found facet)
  intro byte conflict
  constructor
  · exact graph.wgmmaAwareCause_uniform_transfer_without_switches barriers mbarriers
      noBarrier noWait noProxy wellFormed x y genericX genericY uniform byte conflict
  · intro ordered
    have swapped : graph.toByteGraph.conflictAt byte y x := by
      obtain ⟨different,overlap,facets⟩:=conflict
      have swappedOverlap : graph.toByteGraph.virtualOverlap y x := by
        obtain ⟨first,last,source,destination,firstFound,lastFound,sourceFacet,destinationFacet,
          address,insideSource,insideDestination⟩:=overlap
        exact ⟨last,first,destination,source,lastFound,firstFound,destinationFacet,sourceFacet,
          address,insideDestination,insideSource⟩
      refine ⟨Ne.symm different,swappedOverlap,?_⟩
      rcases facets with ⟨writing,(reading | otherWrite)⟩ | ⟨reading,writing⟩
      · exact Or.inr ⟨reading,writing⟩
      · exact Or.inl ⟨otherWrite,Or.inr writing⟩
      · exact Or.inl ⟨writing,Or.inl reading⟩
    exact graph.wgmmaAwareCause_uniform_transfer_without_switches barriers mbarriers
      noBarrier noWait noProxy wellFormed y x genericY genericX reverse byte swapped ordered

/-- Both paper taint cases include uniformSize,so the derived uniform
transfer closes the entire taint comparison in this ordinary event regime.
No uniform-cause condition is supplied by a user or inserted into Pre. -/
theorem tainted_iff_operation_taint_without_switches
    (graph : ExecutionGraph Byte) (barriers : BarrierMatching) (mbarriers : MBarrierMatching)
    (noBarrier : ∀ id,graph.mbarrier? id=none)
    (noWait : ∀ id,graph.asyncWait? id=none)
    (noProxy : ∀ id event fence,graph.event? id=some event → event.kind≠.proxyFence fence)
    (wellFormed : ∀ id operation,graph.memory? id=some operation → operation.wellFormed)
    (allocated : ∀ id operation access,graph.memory? id=some operation →
      (operation.read=some access ∨ operation.write=some access) → access.footprint.allocated graph.layout)
    (generic : ∀ id operation,graph.memory? id=some operation → operation.attributes.proxy=.generic)
    (read : Nat) (byte : PhysicalByte)
    (fixed : graph.eventLayouts=none := by first | assumption | rfl) :
    graph.toByteGraph.tainted graph.po (graph.wgmmaAwareCause barriers mbarriers) read byte ↔
      graph.toByteGraph.OperationTaintSpecification graph.po
        (graph.wgmmaAwareCause barriers mbarriers) read byte := by
  rcases graph with ⟨events,layout,initial,rf,co,sc,contexts⟩
  cases fixed
  let graph : ExecutionGraph Byte := ⟨events,layout,initial,rf,co,sc,none⟩

  have race (x y : Nat) (uniform : graph.toByteGraph.uniformSize x y)
      (racing : graph.toByteGraph.dataRace graph.po (graph.wgmmaAwareCause barriers mbarriers) x y) :
      graph.toByteGraph.OperationRaceSpecification graph.po
        (graph.wgmmaAwareCause barriers mbarriers) x y := by
    have original:=racing
    obtain ⟨conflictByte,conflict,_,_,_⟩:=racing
    obtain ⟨⟨first,source,value,firstFound,_⟩,⟨last,destination,other,lastFound,_⟩⟩:=
      graph.toByteGraph.conflictAt_access_endpoints conflictByte x y conflict
    exact (graph.uniform_dataRace_iff_operation_race_without_switches barriers mbarriers
      noBarrier noWait noProxy wellFormed allocated x y
      ⟨first,firstFound,generic x first firstFound⟩
      ⟨last,lastFound,generic y last lastFound⟩ uniform).mp original
  constructor
  · rintro (⟨write,value,writing,racing,uniform⟩ |
      ⟨write,other,value,otherValue,writing,otherWriting,racing,uniform⟩)
    · exact Or.inl ⟨write,value,writing,race read write uniform racing,uniform⟩
    · exact Or.inr ⟨write,other,value,otherValue,writing,otherWriting,
        race write other uniform racing,uniform⟩
  · exact graph.toByteGraph.operation_taint_implies_tainted graph.po _
      wellFormed allocated read byte

#print axioms tainted_iff_operation_taint_without_switches

#print axioms wgmmaAwareCause_order_without_switches
#print axioms wgmmaAwareCause_uniform_transfer_without_switches
#print axioms uniform_dataRace_iff_operation_race_without_switches
end PTX.Model.ExecutionGraph


namespace PTX.Model.ConsistencyWitness
variable {kernel : KernelLaunch}

/-- Actual common execution supplies all legality/mapping obligations.
Remaining hypotheses describe its actual event inventory and proxy tags;
none is added to Consistent or to any Kernel Pre. -/
theorem tainted_iff_operation_taint_without_switches
    (witness : ConsistencyWitness) (execution : ObservedExecution kernel)
    (noBarrier : ∀ id,(witness.graph execution).mbarrier? id=none)
    (noWait : ∀ id,(witness.graph execution).asyncWait? id=none)
    (noProxy : ∀ id event fence,(witness.graph execution).event? id=some event →
      event.kind≠.proxyFence fence)
    (generic : ∀ id operation,(witness.graph execution).memory? id=some operation →
      operation.attributes.proxy=.generic)
    (read : Nat) (byte : PhysicalByte) :
    (witness.graph execution).toByteGraph.tainted (witness.graph execution).po
        (witness.cause execution) read byte ↔
      (witness.graph execution).toByteGraph.OperationTaintSpecification (witness.graph execution).po
        (witness.cause execution) read byte := by
  apply (witness.graph execution).tainted_iff_operation_taint_without_switches
    witness.barriers witness.mbarriers noBarrier noWait noProxy
  · intro id operation found
    exact (execution.graph_memory_ready witness.rf witness.co witness.sc id operation found).1
  · intro id operation access found facet
    exact (execution.graph_memory_ready witness.rf witness.co witness.sc id operation found).2 access facet
  · exact generic

#print axioms tainted_iff_operation_taint_without_switches
end PTX.Model.ConsistencyWitness
