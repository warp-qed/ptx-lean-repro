import Kernels.AmpereTiledMatmul.GlobalWriteUniformityProof

namespace AmpereTiledMatmul.Verification
open PTX.Model
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

/-- Ordering to a final global byte observation follows the actual source
store, actual ret, kernel-end boundary and existing API synchronization. -/
theorem global_store_cause_to_observer (p : Params) (profile : MachineProfile)
    (initial : InitialMemory) (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat)
    (pre : Pre p initial a b) (e : ObservedExecution (kernel p profile initial))
    (consistent : Consistent e) (complete : e.execution.Complete)
    (w : ConsistencyWitness) (constraints : CandidateConstraints e w)
    (write read : Nat) (operation : MemoryOperation SymbolicByte) (access : MemoryAccess SymbolicByte)
    (actual : (w.graph e).memory? write=some operation) (written : operation.write=some access)
    (global : access.footprint.space=.global p.launch.device)
    (site : GlobalObservationSite) (member : site∈e.domain.sites)
    (observed : (w.graph e).event? read=some (observerEvent (geometry p).launch site (e.observed site.physical)))
    (value : SymbolicByte) (physical : access.atPhysical (memory p).layout site.physical value) :
    w.cause e site.physical write read := by
  obtain ⟨thread,event,i,active,writeEvent,classed⟩:=
    graph_global_store_classification p profile initial a b pre e consistent complete w constraints
      write operation access actual written global
  have writeMemory:=classified_global_store_memory p profile initial e w thread i write event access writeEvent classed
  obtain ⟨ret,retHere⟩:=consistent_active_ret_event p profile initial a b pre e consistent complete w constraints thread active
  have endMember : (⟨.boundary (geometry p).launch,.boundary .kernelEnd⟩ : Event SymbolicByte)∈e.events:=by
    simp [ObservedExecution.events,kernel]
  obtain ⟨finish,finishFound⟩:=List.mem_iff_getElem?.mp endMember
  have finishHere : (w.graph e).event? finish=some ⟨.boundary (geometry p).launch,.boundary .kernelEnd⟩:=finishFound
  let writePoint : ProgramPoint:=⟨(geometry p).threadId thread,92+15*(p.k.toNat/16)+i.val,0,0⟩
  let retPoint : ProgramPoint:=⟨(geometry p).threadId thread,96+15*(p.k.toNat/16),0,0⟩
  have writePointHere : (w.graph e).programPoint write=some writePoint:=
    (w.graph e).program_point_of_event write event writePoint writeEvent classed.1
  have retPointHere : (w.graph e).programPoint ret=some retPoint:=
    (w.graph e).program_point_of_event ret _ retPoint retHere rfl
  have beforeRet : (w.graph e).po write ret:=
    (w.graph e).po_of_instruction_lt write ret writePoint retPoint writePointHere retPointHere rfl (by
      dsimp only [writePoint,retPoint]
      have bound:=i.isLt
      omega)
  have done : (w.graph e).completionSW ret finish:=
    Or.inl ⟨_,_,retPoint,(geometry p).launch,retHere,finishHere,rfl,rfl,rfl,rfl,
      LaunchGeometry.threadId_launch (geometry p) thread⟩
  have observe : (w.graph e).completionSW finish read:=
    Or.inr (Or.inl ⟨_,_,(geometry p).launch,site.address,finishHere,observed,rfl,rfl,rfl,⟨_,rfl⟩⟩)
  obtain ⟨address,valueAt,layout⟩:=physical
  have contains : access.footprint.contains address:=by
    by_contra outside
    simp [MemoryAccess.atAddress,outside] at valueAt
  have writeEndpoint : (w.graph e).accessesAddress write address site.physical:=
    ⟨layout,_,access,writeMemory,Or.inr rfl,contains⟩
  have readMemory : (w.graph e).memory? read=some
      ⟨.observer (geometry p).launch,.load,⟨.relaxed,some .sys,.generic⟩,
        some ⟨singletonFootprint site.address,fun _=>e.observed site.physical⟩,none⟩:=by
    simp [ExecutionGraph.memory?,observed,observerEvent,Event.memory?]
  have readEndpoint : (w.graph e).accessesAddress read site.address site.physical:=
    ⟨e.domain.resolved site member,_,⟨singletonFootprint site.address,fun _=>e.observed site.physical⟩,
      readMemory,Or.inl rfl,by simp [singletonFootprint,Footprint.contains]⟩
  have ordinary:=(w.graph e).completion_cause_from_exit w.barriers site.physical write ret finish read address site.address
    .generic .generic writeEndpoint readEndpoint ⟨_,writeMemory,rfl⟩ ⟨_,readMemory,rfl⟩ (by decide) beforeRet done observe
  exact (w.graph e).copy_aware_cause_subset_wgmma_cause w.barriers w.mbarriers site.physical
    ((w.graph e).ordinary_cause_subset_copy_aware_cause w.barriers w.mbarriers site.physical ordinary)

#print axioms global_store_cause_to_observer
end AmpereTiledMatmul.Verification
