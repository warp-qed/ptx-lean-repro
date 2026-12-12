import Common.Proof.Correspondence.AsyncGroupOrderingCorrespondence
import Common.PTX.MemoryModel.Protocols.WgmmaRegisters

namespace PTX.Model.WgmmaRegisterSpecification

/-- Direct ordinary-prefix condition. The metadata comes from the existing
unified run/tick, not a separately supplied trace or safe-register flag. -/
def Untouched {kernel : KernelLaunch} (execution : ExecutionCandidate kernel)
    (thread : ThreadId) (first last : Nat) (register : Register) : Prop :=
  ∀ coord index use,kernel.geometry.threadId coord=thread →
    execution.registerUseAt coord index=some use →
    first<use.dynamicInstruction → use.dynamicInstruction<last →
    register∉use.ordinaryFootprint.reads ∧ register∉use.ordinaryFootprint.writes

/-- Destination registers are protected even when scale-d is false; register
A fragments also need protection. Descriptor and scale-d inputs are ordinary
parameter accesses, not asynchronous A/accumulator fragments. -/
def Protected {n : WgmmaN} (record : WgmmaIssueRecord n) (register : Register) : Prop :=
  (∃ element,record.destination element=register) ∨
    match record.aStorage with
    | .registers fragments => ∃ element,fragments element=register
    | .shared .. => False

/-- Only same-shape accumulator-to-accumulator uses get default ordering.
A fragment alias does not become an accumulator chain by sharing its name. -/
def AccumulatorChain {n m : WgmmaN} (first : WgmmaIssueRecord n)
    (last : WgmmaIssueRecord m) (register : Register) : Prop :=
  n=m ∧ (∃ element,first.destination element=register) ∧
    (∃ element,last.destination element=register) ∧
    (match first.aStorage with
      | .registers fragments => ∀ element,fragments element≠register
      | .shared .. => True) ∧
    (match last.aStorage with
      | .registers fragments => ∀ element,fragments element≠register
      | .shared .. => True)

/-- Actual first following commit and number of preceding committed groups,
including empty groups. Event enumeration itself supplies no ordering. -/
def GroupCompleted (graph : ExecutionGraph SymbolicByte) (issue waitId : Nat) : Prop :=
  ∃ point record waitPoint waitRecord commit,
    graph.ISAAsyncIssueAt issue point record ∧
    graph.event? waitId=some ⟨.program waitPoint,.asyncWait waitRecord⟩ ∧
    record.completion=.group waitRecord.family ∧
    graph.ISAFirstCommitAfter waitRecord.family issue commit ∧ graph.po commit waitId ∧
    graph.ISACommittedBefore waitRecord.family commit+waitRecord.pending<
      graph.ISACommittedBefore waitRecord.family waitId

def Fenced {kernel : KernelLaunch} (graph : ExecutionGraph SymbolicByte)
    (execution : ExecutionCandidate kernel) {n : WgmmaN} (point : ProgramPoint)
    (record : WgmmaIssueRecord n) (register : Register) : Prop :=
  ∃ fence fencePoint fenceRecord,
    graph.event? fence=some ⟨.program fencePoint,.wgmmaControl fenceRecord⟩ ∧
    fenceRecord.kind=.fence ∧ fencePoint.thread=point.thread ∧
    fencePoint.instruction<point.instruction ∧
    Untouched execution point.thread fencePoint.instruction point.instruction register ∧
    ∀ other p m (prior : WgmmaIssueRecord m),
      graph.wgmmaIssue? other=some (p,⟨m,prior⟩) → p.thread=point.thread →
      fencePoint.instruction<p.instruction → p.instruction<point.instruction →
      Protected prior register → AccumulatorChain prior record register

def WaitProtected {kernel : KernelLaunch} (graph : ExecutionGraph SymbolicByte)
    (execution : ExecutionCandidate kernel) {n : WgmmaN} (operation : Nat)
    (point : ProgramPoint) (record : WgmmaIssueRecord n) (register : Register) : Prop :=
  ∃ issue waitId waitPoint waitRecord,
    graph.wgmmaAsyncIssueOf operation issue ∧ GroupCompleted graph issue waitId ∧
    graph.event? waitId=some ⟨.program waitPoint,.asyncWait waitRecord⟩ ∧
    waitRecord.family=.wgmma ∧ waitRecord.completion=.full ∧
    Untouched execution point.thread point.instruction waitPoint.instruction register ∧
    ∀ other p m (later : WgmmaIssueRecord m),
      graph.wgmmaIssue? other=some (p,⟨m,later⟩) → p.thread=point.thread →
      point.instruction<p.instruction → p.instruction<waitPoint.instruction →
      Protected later register → AccumulatorChain record later register

def RegisterSafe {kernel : KernelLaunch} (graph : ExecutionGraph SymbolicByte)
    (execution : ExecutionCandidate kernel) {n : WgmmaN} (operation : Nat)
    (point : ProgramPoint) (record : WgmmaIssueRecord n) : Prop :=
  ∀ register,Protected record register →
    Fenced graph execution point record register ∧
    WaitProtected graph execution operation point record register

end PTX.Model.WgmmaRegisterSpecification
