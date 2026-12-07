import Kernels.HopperMatmulParam.WitnessSourceCompletionClockProof
import Kernels.HopperMatmulParam.WitnessBulkCompletionUniqueProof
import Kernels.HopperMatmulParam.SourceCopyMatrixWritesProof
namespace HopperMatmulParam.Witness
open PTX.Model
set_option maxHeartbeats 8000000
set_option maxRecDepth 32768

theorem source_copy_site_has_completion
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (e : ObservedExecution (kernel p profile initial)) (w : ConsistencyWitness) (complete : e.execution.Complete)
    (entry : EntrySnapshot p initial profile (coord p 0) (e.execution.oracle (coord p 0)))
    (log : List SourceIteration)
    (actual : ∀ iteration ∈ log,SourceMapControlIteration p initial profile (coord p 0)
      (e.execution.oracle (coord p 0)) p.slices true iteration)
    (site : SourceCopySite) (member : site ∈ generationCopySiteLog p (coord p 0) p.slices log) :
    SourceCopyCompletion e w (coord p 0) site.2.2 (generationStage site.1) site.2.1 := by
  by_cases early : site.1 < 2
  · rcases source_copy_site_initial p (coord p 0) p.slices log site member early with
      ⟨tile,clock⟩ | ⟨tile,clock⟩
    · have completed := source_prefill_completion_at_clock p profile initial a b pre e w complete entry 0 site.2.1
      simpa [tile,clock,generationStage] using completed
    · have completed := source_prefill_completion_at_clock p profile initial a b pre e w complete entry 1 site.2.1
      simpa [tile,clock,generationStage] using completed
  · obtain ⟨counter,clock,inLog,enabled,tile,issueClock⟩ :=
      source_copy_site_refill p (coord p 0) p.slices log site member (by omega)
    have completed := source_refill_completion_at_clock p profile initial a b pre e w complete
      (counter,clock) (actual _ inLog) enabled site.2.1
    have stage : generationStage site.1 = stageIndex counter := by
      apply Fin.ext
      change site.1%2 = counter.toNat%2
      rw [tile]
      omega
    simpa only [issueClock,stage] using completed

theorem matrix_bulk_completion_present
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (w : ConsistencyWitness) (issue : Nat) (point : ProgramPoint) (record : AsyncIssueRecord)
    (address : ByteAddress) (bytes : Nat)
    (found : (w.graph (matrixObserved p profile initial a b pre)).asyncIssue? issue = some (point,record))
    (completion : record.completion = .mbarrier address bytes) :
    ∃ complete, (w.graph (matrixObserved p profile initial a b pre)).bulkCompleteTxOf issue complete := by
  let e := matrixObserved p profile initial a b pre
  have finished := matrix_observed_complete p profile initial a b pre
  obtain ⟨snapshot,rest⟩ := complete_raw_execution p initial profile a b pre (coord p 0)
    (e.execution.oracle (coord p 0)) (e.execution.steps (coord p 0)) (finished (coord p 0))
  obtain ⟨log,trace,actual,cta,issues,covers⟩ :=
    graph_all_bulk_issues_in_source_inventory p profile initial a b pre e w finished snapshot
  obtain ⟨site,member,eventHere⟩ := covers issue point record address bytes found completion
  obtain ⟨sourceIssue,complete,sourceHere,completeHere,own⟩ :=
    source_copy_site_has_completion p profile initial a b pre e w finished snapshot.entry log actual site member
  have actualHere : (w.graph e).asyncIssue? issue = some
      (⟨(geometry p).threadId (coord p 0),site.2.2,0,0⟩,
        ⟨⟨(geometry p).threadId (coord p 0),site.2.2,0⟩,
          .mbarrier (objectAddress p (coord p 0) (generationStage site.1)) (roleTransferBytes site.2.1)⟩) := by
    simp only [ExecutionGraph.asyncIssue?,eventHere,SourceCopySite.event,sourceCopyIssueAt]
  have same := (graph_source_async_identity_rules p profile initial a b pre e finished w).unique
    sourceIssue issue _ _ _ _ sourceHere actualHere rfl
  exact ⟨complete,by rw [←same]; exact own⟩

#print axioms source_copy_site_has_completion
#print axioms matrix_bulk_completion_present
end HopperMatmulParam.Witness
