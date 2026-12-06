import Kernels.HopperMatmul.DescriptorBootstrapBulkIssueTraceProof
import Kernels.HopperMatmul.SourceAsyncMetadataGraphProof
import Kernels.HopperMatmul.DescriptorBootstrapMBarrierProtocolProof
namespace HopperMatmul.DescriptorBootstrap
open PTX.Model
set_option maxHeartbeats 8000000
set_option maxRecDepth 32768

section Actual
variable (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner params)) (b : Matrix (inner params) 8) (pre : Pre params initial a b)
    (answers : ThreadCoord (geometry params) → Witness.LoopAnswers)
    (two : ∀ thread slice role element,((answers thread).payload slice role element).size=2)
    (tail : ThreadCoord (geometry params) → Oracle)
    (e : ObservedExecution (kernel params profile initial))
    (same : e.execution=execution profile initial answers tail)
include pre two same

/-- Exhaustive source coverage of EVERY actual mbarrier-owned issue, not
merely presence of four selected transfers. -/
theorem investigation_mbarrier_issue_source (w : ConsistencyWitness) (id : Nat)
    (point : ProgramPoint) (record : AsyncIssueRecord) (address : ByteAddress) (bytes : Nat)
    (found : (w.graph e).asyncIssue? id=some (point,record))
    (completion : record.completion=.mbarrier address bytes) :
    ∃ stage role : Fin 2,(w.graph e).event? id=some (diagnosticCopyIssueEvent stage role):=by
  let event : Event SymbolicByte:=⟨.program point,.asyncIssue record⟩
  have here : (w.graph e).event? id=some event:=(w.graph e).event_of_async_issue id point record found
  have observed : event∈e.events:=List.mem_iff_getElem?.mpr ⟨id,here⟩
  have raw:=observed_program_event_in_execution e event point observed rfl
  obtain ⟨thread,member⟩:=(e.execution.event_mem event).mp raw
  have projected : event∈bulkIssueEvents (e.execution.finalState thread).events:=
    List.mem_filterMap.mpr ⟨event,member,by simp [event,Event.bulkIssueOnly?,completion]⟩
  rw [investigation_thread_bulk_issue_events profile initial a b pre answers two tail e same thread] at projected
  change event∈(if producerFlag params thread then diagnosticBulkIssuePrefix thread else []) at projected
  cases flag : producerFlag params thread
  · simp [flag] at projected
  · simp only [flag,reduceIte] at projected
    rw [producer_coord_zero params thread flag] at projected
    simp only [diagnosticBulkIssuePrefix,List.mem_cons,List.not_mem_nil,or_false] at projected
    rcases projected with equal | equal | equal | equal
    · exact ⟨0,0,by simpa only [equal,diagnosticThreadCopyIssueEvent,diagnosticCopyIssueEvent] using here⟩
    · exact ⟨0,1,by simpa only [equal,diagnosticThreadCopyIssueEvent,diagnosticCopyIssueEvent] using here⟩
    · exact ⟨1,0,by simpa only [equal,diagnosticThreadCopyIssueEvent,diagnosticCopyIssueEvent] using here⟩
    · exact ⟨1,1,by simpa only [equal,diagnosticThreadCopyIssueEvent,diagnosticCopyIssueEvent] using here⟩

/-- Every real mbarrier-owned issue has its own retained actual complete-tx.
AsyncIdentityRules identifies the issue ID; list order supplies no edge. -/
theorem investigation_bulk_completion_present (w : ConsistencyWitness) (id : Nat)
    (point : ProgramPoint) (record : AsyncIssueRecord) (address : ByteAddress) (bytes : Nat)
    (found : (w.graph e).asyncIssue? id=some (point,record))
    (completion : record.completion=.mbarrier address bytes) :
    ∃ complete,(w.graph e).bulkCompleteTxOf id complete:=by
  obtain ⟨stage,role,source⟩:=investigation_mbarrier_issue_source profile initial a b pre answers two tail e same
    w id point record address bytes found completion
  obtain ⟨actual,complete,actualSource,completeHere,owned⟩:=
    investigation_owned_prefill_completions profile initial a b pre answers tail e same w stage role
  have actualFound : (w.graph e).asyncIssue? actual=some (point,record):=by
    have sameLookup : (w.graph e).asyncIssue? actual=(w.graph e).asyncIssue? id:=by
      simp only [ExecutionGraph.asyncIssue?,actualSource,source]
    exact sameLookup.trans found
  have completeExecution : e.execution.Complete:=by
    rw [same];exact (investigation_execution_complete profile initial a b pre answers two tail).1
  have equal:=(observed_async_identities params profile initial e completeExecution w).unique
    id actual point point record record found actualFound rfl
  rw [equal]
  exact ⟨complete,owned⟩
end Actual

#print axioms investigation_mbarrier_issue_source
#print axioms investigation_bulk_completion_present
end HopperMatmul.DescriptorBootstrap
