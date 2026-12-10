import Common.PTX.Composition.Sequential
import Common.PTX.Composition.SequentialTraceRules

namespace PTX.Model
namespace SequentialTrace
variable {stages : List SequentialStage} {initial final : InitialMemory}

/-- Per-launch certificates can be carried across unchanged. This is an
explicit bridge property, not the future shared-history consistency rule. -/
def LocalCertificates {stages : List SequentialStage} {initial final : InitialMemory} : SequentialTrace stages initial final → Prop
  | .nil _=>True
  | .cons head tail=>Consistent head ∧ tail.LocalCertificates

noncomputable def toCertifiedHistory {stages : List SequentialStage} {initial final : InitialMemory}
    (trace : SequentialTrace stages initial final)
    (certificates : trace.LocalCertificates) (complete : trace.Complete)
    (handoffs : trace.DirectHandoffs) : SequentialHistory stages initial final := by
  induction trace with
  | nil memory=>exact .nil memory
  | @cons stage rest incoming outgoing head nextIncoming tail ih=>
    rcases handoffs with ⟨same,remaining⟩
    cases same
    exact .cons head certificates.1 complete.1 (ih certificates.2 complete.2 remaining)

end SequentialTrace

noncomputable def SequentialHistory.toTrace {stages : List SequentialStage}
    {initial final : InitialMemory} (history : SequentialHistory stages initial final) :
    SequentialTrace stages initial final :=
  match history with
  | .nil memory=>.nil memory
  | .cons head _ _ tail=>.cons head tail.toTrace

noncomputable def SequentialExecution.trace {stages : List SequentialStage}
    {initial final : InitialMemory} (execution : SequentialExecution stages initial final) :
    SequentialTrace stages initial final := execution.history.toTrace

namespace SequentialTrace
variable {stages : List SequentialStage} {initial final : InitialMemory}

/-- Recovering the fixed-layout contract history additionally requires its
actual direct handoffs;no allocation-normalized source is silently coerced. -/
theorem certified_roundtrip (trace : SequentialTrace stages initial final)
    (certificates : trace.LocalCertificates) (complete : trace.Complete)
    (handoffs : trace.DirectHandoffs) :
    (trace.toCertifiedHistory certificates complete handoffs).toTrace=trace := by
  induction trace with
  | nil memory=>rfl
  | @cons stage rest incoming outgoing head nextIncoming tail ih=>
    rcases handoffs with ⟨same,remaining⟩
    cases same
    simp only [toCertifiedHistory,SequentialHistory.toTrace]
    exact congrArg (SequentialTrace.cons head) (ih certificates.2 complete.2 remaining)

end SequentialTrace

theorem SequentialHistory.toTrace_complete {stages : List SequentialStage}
    {initial final : InitialMemory} (history : SequentialHistory stages initial final) :
    history.toTrace.Complete := by
  induction history with
  | nil memory=>trivial
  | cons head consistent complete tail ih=>exact ⟨complete,ih⟩

theorem SequentialHistory.toTrace_localCertificates {stages : List SequentialStage}
    {initial final : InitialMemory} (history : SequentialHistory stages initial final) :
    history.toTrace.LocalCertificates := by
  induction history with
  | nil memory=>trivial
  | cons head consistent complete tail ih=>exact ⟨consistent,ih⟩

theorem SequentialHistory.toTrace_directHandoffs {stages : List SequentialStage}
    {initial final : InitialMemory} (history : SequentialHistory stages initial final) :
    history.toTrace.DirectHandoffs := by
  induction history with
  | nil memory=>trivial
  | cons head consistent complete tail ih=>exact ⟨rfl,ih⟩

theorem SequentialExecution.trace_complete {stages : List SequentialStage}
    {initial final : InitialMemory} (execution : SequentialExecution stages initial final) :
    execution.trace.Complete := execution.history.toTrace_complete

theorem SequentialExecution.trace_launches_nodup {stages : List SequentialStage}
    {initial final : InitialMemory} (execution : SequentialExecution stages initial final) :
    (execution.trace.snapshots.map (·.launch)).Nodup := by
  rw [SequentialTrace.snapshots_launches]
  exact execution.plan.1

theorem SequentialExecution.trace_one_device {stages : List SequentialStage}
    {initial final : InitialMemory} (execution : SequentialExecution stages initial final)
    (first last : SequentialSnapshot)
    (left : first∈execution.trace.snapshots) (right : last∈execution.trace.snapshots) :
    first.launch.device=last.launch.device := by
  have firstMember : first.launch∈stages.map (fun stage=>stage.geometry.launch) := by
    rw [←SequentialTrace.snapshots_launches execution.trace]
    exact List.mem_map.mpr ⟨first,left,rfl⟩
  have lastMember : last.launch∈stages.map (fun stage=>stage.geometry.launch) := by
    rw [←SequentialTrace.snapshots_launches execution.trace]
    exact List.mem_map.mpr ⟨last,right,rfl⟩
  obtain ⟨firstStage,firstHere,firstLaunch⟩:=List.mem_map.mp firstMember
  obtain ⟨lastStage,lastHere,lastLaunch⟩:=List.mem_map.mp lastMember
  rw [←firstLaunch,←lastLaunch]
  exact (execution.plan.2.2 firstStage firstHere lastStage lastHere).1


#print axioms SequentialTrace.certified_roundtrip
#print axioms SequentialExecution.trace_complete
end PTX.Model
