import Common.Proof.Execution.Collectives.WgmmaDataRules
namespace PTX.Model.MachineState

/-- The issue record is read back from its exact slot in the actual next
state. This does not assume that any input or output has its expected value. -/
theorem WgmmaData.issue_event_at {spec : WgmmaInstruction} (data : WgmmaData spec)
    (s next : MachineState) (geometry : LaunchGeometry) (thread : ThreadCoord geometry)
    (environment : MemoryEnvironment) (oracle : Oracle)
    (valid : data.Valid s next geometry thread environment oracle) :
    next.events[s.events.length]?=some (data.operation s geometry thread) := by
  rw [valid.nextState,data.emitted_events]
  simp

/-- Two successful evaluator provenance records for the same actual states
have the same emitted issue record, independently of the decomposition proof. -/
theorem WgmmaData.record_unique {spec : WgmmaInstruction} (first second : WgmmaData spec)
    (s next : MachineState) (geometry : LaunchGeometry) (thread : ThreadCoord geometry)
    (environment : MemoryEnvironment) (oracle : Oracle)
    (firstValid : first.Valid s next geometry thread environment oracle)
    (secondValid : second.Valid s next geometry thread environment oracle) :
    first.record s=second.record s := by
  have a:=first.issue_event_at s next geometry thread environment oracle firstValid
  have b:=second.issue_event_at s next geometry thread environment oracle secondValid
  have eventEq:=Option.some.inj (a.symm.trans b)
  have recordEq:=congrArg Event.kind eventEq
  simpa only [WgmmaData.operation,EventKind.wgmmaIssue.injEq,heq_eq_eq,true_and] using recordEq

#print axioms WgmmaData.issue_event_at
#print axioms WgmmaData.record_unique
end PTX.Model.MachineState
