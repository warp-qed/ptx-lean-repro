import Kernels.HopperMatmulParam.GraphMemoryRegimeProof
import Common.Proof.Execution.Collectives.AsyncProgramPointRules
namespace HopperMatmulParam
open PTX.Model
set_option maxHeartbeats 6000000
set_option maxRecDepth 32768

/-- Needed by the whole-execution mixed-size guard: final one-byte global
observations are API-ordered after the real four-byte output stores. This
proves ordering only, not numerical Observer correctness or termination. -/
theorem global_store_cause_to_observer (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (e : ObservedExecution (kernel p profile initial)) (complete : e.execution.Complete)
    (w : ConsistencyWitness) (write read : Nat) (operation : MemoryOperation SymbolicByte)
    (access : MemoryAccess SymbolicByte) (actual : (w.graph e).memory? write=some operation)
    (written : operation.write=some access) (global : access.footprint.space=.global p.launch.device)
    (site : GlobalObservationSite) (member : site∈e.domain.sites)
    (observed : (w.graph e).event? read=some (observerEvent (geometry p).launch site (e.observed site.physical)))
    (value : SymbolicByte) (physical : access.atPhysical (memory p initial).layout site.physical value) :
    w.cause e site.physical write read:=by
  rcases graph_memory_cases p profile initial e w write operation actual with
    ⟨thread,event,inThread,eventHere,memoryHere⟩ | ⟨other,inDomain,rfl,eventHere⟩
  · obtain ⟨snapshot,_⟩:=complete_raw_execution p initial profile a b pre thread (e.execution.oracle thread)
      (e.execution.steps thread) (complete thread)
    have inFinal : event∈snapshot.output.final.events:=by
      change event∈(runState p profile initial thread (e.execution.oracle thread) (e.execution.steps thread)).events at inThread
      simpa only [snapshot.completedRun] using inThread
    obtain ⟨element,made,eventEq⟩:=snapshot.global_write_source a b pre event operation access
      inFinal memoryHere written ⟨p.launch.device,global⟩
    have writeMemory : (w.graph e).memory? write=some
        ⟨.gpuThread ((geometry p).threadId thread),.store,⟨.weak,none,.generic⟩,none,some access⟩:=by
      simp [ExecutionGraph.memory?,eventHere,eventEq,Event.memory?]
    let writePoint : ProgramPoint:=⟨(geometry p).threadId thread,
      (outputPrefix (threadWord p thread) snapshot.entry.output snapshot.loopFinal 9).instruction+element.val,0,0⟩
    let retPoint : ProgramPoint:=⟨(geometry p).threadId thread,snapshot.output.written.instruction,0,0⟩
    let retEvent : Event SymbolicByte:=⟨.program retPoint,.threadExit⟩
    have retInThread : retEvent∈e.execution.threadEvents thread:=by
      change retEvent∈(runState p profile initial thread (e.execution.oracle thread) (e.execution.steps thread)).events
      rw [snapshot.completedRun]
      simp [OutputSnapshot.final,exitState,retEvent,retPoint]
    have retInObserved : retEvent∈e.events:=by
      simp only [ObservedExecution.events]
      exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
        ((e.execution.event_mem retEvent).mpr ⟨thread,retInThread⟩)))
    obtain ⟨ret,retHere⟩:=List.mem_iff_getElem?.mp retInObserved
    have retHere : (w.graph e).event? ret=some retEvent:=retHere
    have endMember : (⟨.boundary (geometry p).launch,.boundary .kernelEnd⟩:Event SymbolicByte)∈e.events:=by
      simp [ObservedExecution.events,kernel]
    obtain ⟨finish,finishHere⟩:=List.mem_iff_getElem?.mp endMember
    have finishHere : (w.graph e).event? finish=some ⟨.boundary (geometry p).launch,.boundary .kernelEnd⟩:=finishHere
    have writePointHere : (w.graph e).programPoint write=some writePoint:=
      (w.graph e).program_point_of_event write event writePoint eventHere (by rw [eventEq])
    have retPointHere : (w.graph e).programPoint ret=some retPoint:=
      (w.graph e).program_point_of_event ret retEvent retPoint retHere rfl
    have beforeRet : (w.graph e).po write ret:=
      (w.graph e).po_of_instruction_lt write ret writePoint retPoint writePointHere retPointHere rfl (by
        dsimp only [writePoint,retPoint]
        have clock:=snapshot.output.trace.frame.2.2.2.1
        have bound:=element.isLt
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
  · cases written

#print axioms global_store_cause_to_observer
end HopperMatmulParam
