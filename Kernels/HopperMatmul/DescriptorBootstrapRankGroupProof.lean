import Kernels.HopperMatmul.DescriptorBootstrapRankProgramProof
import Kernels.HopperMatmul.SourceAsyncMetadataGraphProof
namespace HopperMatmul.DescriptorBootstrap
open PTX.Model
set_option maxHeartbeats 8000000
set_option maxRecDepth 32768

/-- A source commit and its wait have phase one. Their ORIGINAL PO therefore
requires a strictly later wait instruction, even if issue and commit share
an instruction. No execution schedule or new completion edge is assumed. -/
theorem diagnostic_group_completion_rank_strict (p : Params) (profile : MachineProfile)
    (initial : InitialMemory) (e : ObservedExecution (kernel p profile initial))
    (complete : e.execution.Complete) (w : ConsistencyWitness)
    (identities : (w.graph e).AsyncIdentityRules) (first last : Nat)
    (edge : (w.graph e).groupCompletionOrder first last) :
    DiagnosticRankBefore (diagnosticGraphScore (w.graph e) first) (diagnosticGraphScore (w.graph e) last):=by
  obtain ⟨issue,waitPoint,waitRecord,operation,required,effect,waitHere,memoryHere,mode⟩:=edge
  obtain ⟨point,record,actualWait,actualRecord,commit,issueHere,actualWaitHere,family,firstCommit,commitWait,count⟩:=required
  have pairEq : (actualWait,actualRecord)=(waitPoint,waitRecord):=
    Option.some.inj (actualWaitHere.symm.trans waitHere)
  obtain ⟨pointEq,recordEq⟩:=Prod.mk.inj pairEq
  subst actualWait
  subst actualRecord
  obtain ⟨commitPoint,commitHere,commitPhase,commitFamily⟩:=
    graph_source_commit_metadata p profile initial e complete w commit waitRecord.family firstCommit.1
  obtain ⟨waitProgram,waitPhase,waitFamily⟩:=
    graph_source_wait_metadata p profile initial e complete w last waitPoint waitRecord waitHere
  have actualIssue:=(w.graph e).event_of_async_issue issue point record issueHere
  have issueProgram : (w.graph e).programPoint issue=some point:=by
    simp [ExecutionGraph.programPoint,actualIssue,Event.programPoint,EventOrigin.programPoint]
  obtain ⟨i,c,ih,ch,ordered⟩:=firstCommit.2.1
  have ieq : i=point:=Option.some.inj (ih.symm.trans issueProgram)
  have ceq : c=commitPoint:=Option.some.inj (ch.symm.trans commitHere)
  subst i
  subst c
  obtain ⟨c,q,ch,qh,afterCommit⟩:=commitWait
  have ceq : c=commitPoint:=Option.some.inj (ch.symm.trans commitHere)
  have qeq : q=waitPoint:=Option.some.inj (qh.symm.trans waitProgram)
  subst c
  subst q
  have clock : point.instruction < waitPoint.instruction:=by
    rcases ordered with ⟨sameThread,firstBefore | ⟨firstEqual,firstPhase⟩⟩ <;>
      rcases afterCommit with ⟨lastThread,lastBefore | ⟨lastEqual,lastPhase⟩⟩ <;> omega
  have threadEq : point.thread=waitPoint.thread:=ordered.1.trans afterCommit.1
  have owner:=identities.issueOwner issue point record issueHere
  rw [diagnostic_async_effect_score (w.graph e) issue first point record point.thread point.instruction
    issueHere owner.1 owner.2 effect,
    diagnostic_graph_program_score (w.graph e) last waitPoint waitProgram]
  apply Or.inl
  rw [threadEq]
  exact diagnosticNormalizedClock_strict waitPoint.thread point.instruction waitPoint.instruction clock

#print axioms diagnostic_group_completion_rank_strict
end HopperMatmul.DescriptorBootstrap
