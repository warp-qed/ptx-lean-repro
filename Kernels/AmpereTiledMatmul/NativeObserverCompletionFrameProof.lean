import Kernels.AmpereTiledMatmul.NativeGraphGlobalWriteSourceProof
import Kernels.AmpereTiledMatmul.WriteOriginProof
import Common.PTX.Observation.Completion

namespace AmpereTiledMatmul.NativeFrame
open PTX.Model Verification
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

section
variable (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat) (pre : Pre p initial a b)
    (larger : MemoryEnvironment) (extension : Source.NativeMemoryExtends (memory p) larger)
    (e : ObservedExecution (extendedKernel p profile initial larger)) (complete : e.execution.Complete)
    (w : ConsistencyWitness) (constraints : CandidateConstraints e w)
include pre extension complete constraints

/-- Actual output stores reach the actual enlarged Observer through their
own thread exit and API synchronization. No output value is assumed. -/
theorem global_write_cause_to_observer (read write : Nat) (site : GlobalObservationSite)
    (inside : site∈e.domain.sites)
    (reader : (w.graph e).event? read=some (observerEvent (geometry p).launch site (e.observed site.physical)))
    (operation : MemoryOperation SymbolicByte) (access : MemoryAccess SymbolicByte)
    (found : (w.graph e).memory? write=some operation) (written : operation.write=some access)
    (global : access.footprint.space=.global p.launch.device) (value : SymbolicByte)
    (actual : access.atPhysical larger.layout site.physical value) :
    (w.graph e).wgmmaAwareCause w.barriers w.mbarriers site.physical write read := by
  let g:=w.graph e
  obtain ⟨thread,active,entry,last,j,runEntry,here,sameAccess,final⟩:=
    graph_global_write_source p profile initial a b pre larger extension e complete w constraints
      write operation access found written global
  let c : Witness.ActiveInput p:=⟨initial,a,b,pre,thread,active⟩
  let ret : Event SymbolicByte:=⟨.program ⟨(geometry p).threadId thread,entry.instruction+4,0,0⟩,.threadExit⟩
  have retThread : ret∈e.execution.threadEvents thread:=by
    change ret∈(e.execution.finalState thread).events
    rw [final]
    change ret∈(Witness.stores p c last entry 4).events++[_]
    apply List.mem_append_right
    have clock:=(Witness.stores_frame p c last entry 4 (by decide)).2.2.2.2
    simp only [List.mem_singleton]
    change ret=⟨.program ⟨(geometry p).threadId thread,(Witness.stores p c last entry 4).instruction,0,0⟩,.threadExit⟩
    rw [clock]
  have retFull : ret∈e.events:=by
    simp only [ObservedExecution.events]
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
      ((e.execution.event_mem ret).mpr ⟨thread,retThread⟩)))
  obtain ⟨exit,retHere⟩:=List.mem_iff_getElem?.mp retFull
  change g.event? exit=some ret at retHere
  have finishFull : (⟨.boundary (geometry p).launch,.boundary .kernelEnd⟩ : Event SymbolicByte)∈e.events:=by
    simp [ObservedExecution.events,extendedKernel,kernel]
  obtain ⟨finish,finishHere⟩:=List.mem_iff_getElem?.mp finishFull
  obtain ⟨address,atAddress,mapped⟩:=actual
  have contains : access.footprint.contains address:=by
    by_contra missing
    simp [MemoryAccess.atAddress,missing] at atAddress
  have readMemory : g.memory? read=some
      ⟨.observer (geometry p).launch,.load,⟨.relaxed,some .sys,.generic⟩,
        some ⟨singletonFootprint site.address,fun _=>e.observed site.physical⟩,none⟩:=by
    simp [g,ExecutionGraph.memory?,reader,observerEvent,Event.memory?]
  have writeAddress : g.accessesAddress write address site.physical:=
    ⟨mapped,operation,access,found,Or.inr written,contains⟩
  have readAddress : g.accessesAddress read site.address site.physical:=
    ⟨e.domain.resolved site inside,_,⟨singletonFootprint site.address,fun _=>e.observed site.physical⟩,
      readMemory,Or.inl rfl,by simp [singletonFootprint,Footprint.contains]⟩
  have beforeExit : g.po write exit:=by
    refine ⟨⟨(geometry p).threadId thread,entry.instruction+j.val,0,0⟩,
      ⟨(geometry p).threadId thread,entry.instruction+4,0,0⟩,?_,?_,rfl,Or.inl ?_⟩
    · simp [g,ExecutionGraph.programPoint,here,Event.programPoint,EventOrigin.programPoint]
    · simp only [ExecutionGraph.programPoint,retHere,Option.bind_some,ret,Event.programPoint,EventOrigin.programPoint]
    · change entry.instruction+j.val<entry.instruction+4
      have bound:=j.isLt;omega
  have done : g.completionSW exit finish:=
    Or.inl ⟨_,_,_,(geometry p).launch,retHere,finishHere,rfl,rfl,rfl,rfl,
      LaunchGeometry.threadId_launch (geometry p) thread⟩
  have observed : g.completionSW finish read:=
    Or.inr (Or.inl ⟨_,_,(geometry p).launch,site.address,finishHere,reader,rfl,rfl,rfl,⟨_,rfl⟩⟩)
  have writeProxy : g.memoryProxy write .generic:=by
    refine ⟨⟨.gpuThread ((geometry p).threadId thread),.store,⟨.weak,none,.generic⟩,
      none,some (Witness.outputAccess p c last j)⟩,?_,rfl⟩
    simp [g,ExecutionGraph.memory?,here,Event.memory?,c]
  have cause:=g.completion_cause_from_exit w.barriers site.physical write exit finish read address site.address
    .generic .generic writeAddress readAddress writeProxy ⟨_,readMemory,rfl⟩ (by decide) beforeExit done observed
  exact g.copy_aware_cause_subset_wgmma_cause w.barriers w.mbarriers site.physical
    (g.ordinary_cause_subset_copy_aware_cause w.barriers w.mbarriers site.physical cause)

/-- Includes the real asynchronous shared writes, even when a newly
allocated global view aliases their physical backing. Observer sites and
all original candidate constraints are kept in the enlarged graph. -/
theorem write_cause_to_observer (read write : Nat) (site : GlobalObservationSite)
    (inside : site∈e.domain.sites)
    (reader : (w.graph e).event? read=some (observerEvent (geometry p).launch site (e.observed site.physical)))
    (value : SymbolicByte) (written : (w.graph e).toByteGraph.writes write site.physical value) :
    (w.graph e).wgmmaAwareCause w.barriers w.mbarriers site.physical write read := by
  let g:=w.graph e
  obtain ⟨thread,event,operation,access,member,here,selected,writes,allocated,physical⟩:=
    graph_write_from_original_access p profile initial a b pre larger extension e complete w constraints
      write site.physical value written
  have source:=run_write_origins p profile thread (e.execution.oracle thread) (e.execution.steps thread)
    event operation access member selected writes
  have actual:= (extension.allocated_access_physical_iff access allocated site.physical value).mp physical
  have found : g.memory? write=some operation:=by
    simp only [g,ExecutionGraph.memory?,here,Option.bind_some]
    exact selected
  rcases source with global | ⟨instruction,origin,shared,proxy⟩
  · exact global_write_cause_to_observer p profile initial a b pre larger extension e complete w constraints
      read write site inside reader operation access found writes global value actual
  · have finishFull : (⟨.boundary (geometry p).launch,.boundary .kernelEnd⟩ : Event SymbolicByte)∈e.events:=by
      simp [ObservedExecution.events,extendedKernel,kernel]
    obtain ⟨finish,finishHere⟩:=List.mem_iff_getElem?.mp finishFull
    obtain ⟨address,atAddress,mapped⟩:=actual
    have contains : access.footprint.contains address:=by
      by_contra missing
      simp [MemoryAccess.atAddress,missing] at atAddress
    have readMemory : g.memory? read=some
        ⟨.observer (geometry p).launch,.load,⟨.relaxed,some .sys,.generic⟩,
          some ⟨singletonFootprint site.address,fun _=>e.observed site.physical⟩,none⟩:=by
      simp [g,ExecutionGraph.memory?,reader,observerEvent,Event.memory?]
    have writeAddress : g.accessesAddress write address site.physical:=
      ⟨mapped,operation,access,found,Or.inr writes,contains⟩
    have readAddress : g.accessesAddress read site.address site.physical:=
      ⟨e.domain.resolved site inside,_,⟨singletonFootprint site.address,fun _=>e.observed site.physical⟩,
        readMemory,Or.inl rfl,by simp [singletonFootprint,Footprint.contains]⟩
    have done:=g.asynchronous_completion_sw write finish event _ ((geometry p).threadId thread)
      instruction 0 1 (geometry p).launch here origin finishHere rfl rfl
      (LaunchGeometry.threadId_launch (geometry p) thread)
    have observed:=g.boundary_observer_completion_sw finish read _ _ (geometry p).launch site.address
      finishHere rfl rfl reader rfl ⟨_,rfl⟩
    exact g.asynchronous_cause_to_observer w.barriers w.mbarriers site.physical write finish read
      address site.address .generic writeAddress readAddress ⟨operation,found,proxy⟩ ⟨_,readMemory,rfl⟩ done observed

/-- All actual Observer reads are race-free against the whole enlarged
graph. This does not delete observations or assume the no-mixed-size guard. -/
theorem observer_no_race (read : Nat) (site : GlobalObservationSite)
    (inside : site∈e.domain.sites)
    (reader : (w.graph e).event? read=some (observerEvent (geometry p).launch site (e.observed site.physical))) :
    ∀ other,¬(w.graph e).toByteGraph.dataRace (w.graph e).po
        ((w.graph e).wgmmaAwareCause w.barriers w.mbarriers) read other ∧
      ¬(w.graph e).toByteGraph.dataRace (w.graph e).po
        ((w.graph e).wgmmaAwareCause w.barriers w.mbarriers) other read := by
  have memory : (w.graph e).memory? read=some
      ⟨.observer (geometry p).launch,.load,⟨.relaxed,some .sys,.generic⟩,
        some ⟨singletonFootprint site.address,fun _=>e.observed site.physical⟩,none⟩:=by
    simp [ExecutionGraph.memory?,reader,observerEvent,Event.memory?]
  apply ByteGraph.readonly_no_race_of_incoming_causes
  · intro byte value written
    obtain ⟨operation,found,access,writes,_⟩:=written
    have same:=Option.some.inj (found.symm.trans memory)
    subst operation
    cases writes
  · intro byte value reads write written writes
    obtain ⟨operation,found,access,reads,physical⟩:=reads
    have same:=Option.some.inj (found.symm.trans memory)
    subst operation
    cases reads
    have sameByte:=observer_access_physical_unique larger.layout site (e.observed site.physical)
      byte value (e.domain.resolved site inside) physical
    rw [sameByte.1] at writes ⊢
    exact write_cause_to_observer p profile initial a b pre larger extension e complete w constraints
      read write site inside reader written writes

end
#print axioms global_write_cause_to_observer
#print axioms write_cause_to_observer
#print axioms observer_no_race
end AmpereTiledMatmul.NativeFrame
