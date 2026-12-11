import Tests.Execution.TensorMapHistory.ReadAddressProof
import Tests.Execution.TensorMapHistory.PublicationProof
namespace PTX.Model.Tests.TensorMapHistory
set_option maxRecDepth 65536
set_option maxHeartbeats 4000000
attribute [local irreducible] history

theorem actual_descriptor_writes (w : ConsistencyWitness) (profile : MachineProfile)
    (first second : BitVec 64) (i : Fin 128) :
    (w.graph (.stream (history profile first second) memoryPlan)).toByteGraph.writes
      5 ⟨0,i.val⟩ (.tensorMapFragment newMap i) := by
  refine ⟨(replacement oldMap).writeOperation (thread 0),?_,descriptorAccess newMap,rfl,?_⟩
  · change (w.graph (.stream (history profile first second) memoryPlan)).memory? 5=_
    simp only [ExecutionGraph.memory?,actual_update_event,updateEvent,Event.memory?,Option.bind_some]
  · change (descriptorAccess newMap).atPhysical
      ((w.graph (.stream (history profile first second) memoryPlan)).layoutAt 5) _ _
    rw [graph_producer_layout w profile first second ⟨5,by decide⟩]
    exact (descriptor_physical_iff profile first second 0 0 newMap _ _).mpr ⟨i,rfl,rfl⟩

def wordAt (first second : BitVec 64) (slot : Fin 2) : BitVec 64 :=
  if slot.val=0 then first else second

theorem actual_shared_writes (w : ConsistencyWitness) (profile : MachineProfile)
    (first second : BitVec 64) (slot : Fin 2) (i : Fin 8) :
    (w.graph (.stream (history profile first second) memoryPlan)).toByteGraph.writes
      (180+2*slot.val) ⟨6,8*slot.val+i.val⟩ (integerBytes 8 (wordAt first second slot) i) := by
  fin_cases slot
  · have found : (w.graph (.stream (history profile first second) memoryPlan)).event? 180=
        some ⟨.asynchronous (thread 1) 6 0 2,
          .memory ⟨.gpuThread (thread 1),.store,⟨.weak,none,.async⟩,none,
            some (sharedAccess ⟨0,by decide⟩ first)⟩⟩:=by
      apply graph_consumer_lookup w profile first second 11
      rw [consumer_observed_events]
      rfl
    refine ⟨⟨.gpuThread (thread 1),.store,⟨.weak,none,.async⟩,none,
      some (sharedAccess ⟨0,by decide⟩ first)⟩,?_,sharedAccess ⟨0,by decide⟩ first,rfl,?_⟩
    · change (w.graph (.stream (history profile first second) memoryPlan)).memory? 180=_
      simp only [ExecutionGraph.memory?,found,Event.memory?,Option.bind_some]
    · have layout:=graph_consumer_layout w profile first second ⟨11,by decide⟩
      change (w.graph (.stream (history profile first second) memoryPlan)).layoutAt 180=_ at layout
      change (sharedAccess ⟨0,by decide⟩ first).atPhysical
        ((w.graph (.stream (history profile first second) memoryPlan)).layoutAt 180) _ _
      rw [layout]
      exact (shared_physical_iff profile first second ⟨0,by decide⟩ first _ _).mpr ⟨i,rfl,rfl⟩
  · have found : (w.graph (.stream (history profile first second) memoryPlan)).event? 182=
        some ⟨.asynchronous (thread 1) 6 0 4,
          .memory ⟨.gpuThread (thread 1),.store,⟨.weak,none,.async⟩,none,
            some (sharedAccess ⟨1,by decide⟩ second)⟩⟩:=by
      apply graph_consumer_lookup w profile first second 13
      rw [consumer_observed_events]
      rfl
    refine ⟨⟨.gpuThread (thread 1),.store,⟨.weak,none,.async⟩,none,
      some (sharedAccess ⟨1,by decide⟩ second)⟩,?_,sharedAccess ⟨1,by decide⟩ second,rfl,?_⟩
    · change (w.graph (.stream (history profile first second) memoryPlan)).memory? 182=_
      simp only [ExecutionGraph.memory?,found,Event.memory?,Option.bind_some]
    · have layout:=graph_consumer_layout w profile first second ⟨13,by decide⟩
      change (w.graph (.stream (history profile first second) memoryPlan)).layoutAt 182=_ at layout
      change (sharedAccess ⟨1,by decide⟩ second).atPhysical
        ((w.graph (.stream (history profile first second) memoryPlan)).layoutAt 182) _ _
      rw [layout]
      exact (shared_physical_iff profile first second ⟨1,by decide⟩ second _ _).mpr ⟨i,rfl,rfl⟩

theorem global_site_preserved (profile : MachineProfile) (first second : BitVec 64)
    (stage grid : Nat) (site : GlobalObservationSite) (member : site∈globalSites) :
    memoryPlan.layout (history profile first second) stage (memory grid).layout site.address=some site.physical := by
  simp only [globalSites,List.mem_append,List.mem_ofFn] at member
  rcases member with (⟨i,rfl⟩ | ⟨i,rfl⟩) | ⟨i,rfl⟩
  · exact descriptor_address_preserved profile first second stage grid i
  · unfold SequentialMemoryPlan.layout
    rw [old_site_resolved]
    exact persistent_resolution profile first second stage _ (by change 1<3;decide)
  · unfold SequentialMemoryPlan.layout
    rw [new_site_resolved]
    exact persistent_resolution profile first second stage _ (by change 2<3;decide)

theorem observer_physical_iff (profile : MachineProfile) (first second : BitVec 64)
    (stage grid : Nat) (site : GlobalObservationSite) (member : site∈globalSites)
    (payload : SymbolicByte) (byte : PhysicalByte) (value : SymbolicByte) :
    (MemoryAccess.mk (singletonFootprint site.address) (fun _=>payload)).atPhysical
      (memoryPlan.layout (history profile first second) stage (memory grid).layout) byte value ↔
      byte=site.physical ∧ value=payload := by
  rw [MemoryAccess.atPhysical_iff_index]
  constructor
  · rintro ⟨i,located,stored⟩
    have zero : i=⟨0,by change 0<1;decide⟩:=Fin.ext (by
      change i.val=0
      have bound:=i.isLt
      change i.val<1 at bound
      omega)
    subst i
    rw [singletonFootprint_byte] at located
    have equal:=(global_site_preserved profile first second stage grid site member).symm.trans located
    exact ⟨(Option.some.inj equal).symm,stored.symm⟩
  · rintro ⟨rfl,rfl⟩
    refine ⟨⟨0,by change 0<1;decide⟩,?_,rfl⟩
    rw [singletonFootprint_byte]
    exact global_site_preserved profile first second stage grid site member

#print axioms actual_descriptor_writes
#print axioms actual_shared_writes
#print axioms observer_physical_iff
end PTX.Model.Tests.TensorMapHistory
