import Kernels.HopperMatmulParam.CopyWriteOutputProof
import Kernels.HopperMatmulParam.SourceCopyPhaseAcquireProof
import Kernels.HopperMatmulParam.GraphMemoryRegimeProof
import Common.Proof.Execution.Collectives.BulkIssueMembershipRules
namespace HopperMatmulParam
open PTX.Model
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768

/-- Every actual shared write belongs to a source-tagged producer copy, with
its real element slot, access width, and bounded byte debit. Observer and
output-store events cannot supply shared writes or extra copies. -/
theorem graph_shared_write_source_copy
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (e : ObservedExecution (kernel p profile initial)) (w : ConsistencyWitness)
    (complete : e.execution.Complete)
    (inventory : SourceCopyInventory p profile initial e w)
    (write : Nat) (operation : MemoryOperation SymbolicByte) (access : MemoryAccess SymbolicByte)
    (found : (w.graph e).memory? write=some operation)
    (written : operation.write=some access) (shared : SharedWriteSpace access.footprint.space) :
    ∃ (site : SourceCopySite) (issue element : Nat) (event : Event SymbolicByte),
      site∈generationCopySiteLog p (coord p 0) p.slices inventory.log ∧
      (w.graph e).event? issue=some (site.event p (coord p 0)) ∧
      (w.graph e).asyncEffectOf issue write ∧ (w.graph e).event? write=some event ∧
      event.origin=.asynchronous ((geometry p).threadId (coord p 0)) site.2.2 0 (2*element+2) ∧
      (element+1)*access.footprint.size ≤ roleTransferBytes site.2.1 ∧
      operation.attributes.proxy=.async := by
  rcases graph_memory_cases p profile initial e w write operation found with
    ⟨thread,event,inThread,eventHere,memoryHere⟩ | ⟨observation,inDomain,rfl,observerHere⟩
  · obtain ⟨snapshot,_⟩:=complete_raw_execution p initial profile a b pre thread
      (e.execution.oracle thread) (e.execution.steps thread) (complete thread)
    have member : event∈snapshot.output.final.events := by
      change event∈(runState p profile initial thread (e.execution.oracle thread)
        (e.execution.steps thread)).events at inThread
      simpa only [snapshot.completedRun] using inThread
    obtain ⟨point,record,address,bytes,issueIn,completion,identity,slots⟩:=
      snapshot.shared_copy_writes a b pre event operation access member memoryHere written shared
    have inBulk : (⟨.program point,.asyncIssue record⟩ : Event SymbolicByte)∈
        bulkIssueEvents (e.execution.finalState thread).events := by
      change _∈bulkIssueEvents (runState p profile initial thread (e.execution.oracle thread)
        (e.execution.steps thread)).events
      rw [snapshot.completedRun]
      exact issueIn
    have producer : producerFlag p thread=true := by
      cases flag : producerFlag p thread
      · rw [graph_nonproducer_bulk_issue_inventory_empty p profile initial a b pre e complete thread flag] at inBulk
        cases inBulk
      · rfl
    have sameThread : thread=coord p 0 :=
      (geometry p).threadId_injective (producer_thread_id p thread producer)
    subst thread
    have rawIssue : (⟨.program point,.asyncIssue record⟩ : Event SymbolicByte)∈e.execution.events :=
      (e.execution.event_mem _).mpr ⟨coord p 0,bulkIssueEvents_subset _ inBulk⟩
    have observedIssue : (⟨.program point,.asyncIssue record⟩ : Event SymbolicByte)∈e.events := by
      simp only [ObservedExecution.events,List.mem_append,List.mem_singleton]
      exact Or.inl (Or.inl (Or.inr rawIssue))
    obtain ⟨issue,issueHere⟩:=List.mem_iff_getElem?.mp observedIssue
    have issueGraph : (w.graph e).event? issue=some ⟨.program point,.asyncIssue record⟩:=issueHere
    have issueLookup : (w.graph e).asyncIssue? issue=some (point,record) := by
      simp only [ExecutionGraph.asyncIssue?,issueGraph]
    have effectOf : (w.graph e).asyncEffectOf issue write :=
      ⟨point,record,event,issueLookup,eventHere,identity⟩
    rw [inventory.issues] at inBulk
    obtain ⟨site,siteMember,equal⟩:=List.mem_map.mp inBulk
    have siteHere : (w.graph e).event? issue=some (site.event p (coord p 0)) := by
      rw [equal]
      exact issueGraph
    have sourceHere : (w.graph e).asyncIssue? issue=some
        (⟨(geometry p).threadId (coord p 0),site.2.2,0,0⟩,
          ⟨⟨(geometry p).threadId (coord p 0),site.2.2,0⟩,
            .mbarrier (objectAddress p (coord p 0) (generationStage site.1))
              (roleTransferBytes site.2.1)⟩) := by
      simp only [ExecutionGraph.asyncIssue?,siteHere,SourceCopySite.event,sourceCopyIssueAt]
    have pair:=Option.some.inj (issueLookup.symm.trans sourceHere)
    cases pair
    cases completion
    obtain ⟨proxy,element,origin,budget⟩:=slots operation access memoryHere written
    exact ⟨site,issue,element,event,siteMember,siteHere,effectOf,eventHere,origin,budget,proxy⟩
  · cases written

#print axioms graph_shared_write_source_copy
end HopperMatmulParam
