import Kernels.HopperMatmul.DescriptorBootstrapCausalityRank
namespace HopperMatmul.DescriptorBootstrap
open PTX.Model
set_option maxHeartbeats 8000000
set_option maxRecDepth 32768

theorem diagnostic_graph_program_score (graph : ExecutionGraph SymbolicByte) (id : Nat) (point : ProgramPoint)
    (found : graph.programPoint id=some point) :
    diagnosticGraphScore graph id=(diagnosticNormalizedClock point.thread point.instruction,1,point.phase):=by
  cases here : graph.event? id with
  | none=>simp [ExecutionGraph.programPoint,here] at found
  | some event=>
    cases origin : event.origin <;>
      simp_all [ExecutionGraph.programPoint,Event.programPoint,EventOrigin.programPoint,
        diagnosticGraphScore,diagnosticEventScore]

theorem diagnostic_graph_po_strict (graph : ExecutionGraph SymbolicByte) (first last : Nat)
    (before : graph.po first last) :
    DiagnosticRankBefore (diagnosticGraphScore graph first) (diagnosticGraphScore graph last):=by
  obtain ⟨point,actual,firstHere,lastHere,ordered⟩:=before
  rw [diagnostic_graph_program_score graph first point firstHere,
    diagnostic_graph_program_score graph last actual lastHere]
  exact diagnostic_program_score_before point actual ordered

/-- An effect's score is read from its actual asynchronous origin and actual
issue identity. This states a numerical fact; it adds no issue/data BC edge. -/
theorem diagnostic_async_effect_score (graph : ExecutionGraph SymbolicByte) (issue effect : Nat)
    (point : ProgramPoint) (record : AsyncIssueRecord) (issuer : ThreadId) (instruction : Nat)
    (found : graph.asyncIssue? issue=some (point,record))
    (thread : record.identity.issuer=issuer) (clock : record.identity.instruction=instruction)
    (owned : graph.asyncEffectOf issue effect) :
    diagnosticGraphScore graph effect=(diagnosticNormalizedClock issuer instruction,2,0):=by
  obtain ⟨actualPoint,actualRecord,event,issueHere,effectHere,identity⟩:=owned
  have pairEq : (actualPoint,actualRecord)=(point,record):=Option.some.inj (issueHere.symm.trans found)
  obtain ⟨pointEq,recordEq⟩:=Prod.mk.inj pairEq
  subst actualPoint
  subst actualRecord
  cases origin : event.origin with
  | program p=>simp [origin,EventOrigin.asyncIdentity?] at identity
  | observer launch address=>simp [origin,EventOrigin.asyncIdentity?] at identity
  | boundary launch=>simp [origin,EventOrigin.asyncIdentity?] at identity
  | asynchronous actualIssuer actualInstruction agent slot=>
    have equal : (⟨actualIssuer,actualInstruction,agent⟩:AsyncIdentity)=record.identity:=by
      simpa only [origin,EventOrigin.asyncIdentity?,Option.some.injEq] using identity
    have sameThread:=(congrArg AsyncIdentity.issuer equal).trans thread
    have sameClock:=(congrArg AsyncIdentity.instruction equal).trans clock
    change actualIssuer=issuer at sameThread
    change actualInstruction=instruction at sameClock
    simp only [diagnosticGraphScore,effectHere,diagnosticEventScore,origin,sameThread,sameClock]

/-- Only an ORIGINAL asyncIssueOrder edge is ranked here. The WGMMA exclusion
and the absence of an issue-to-completeTx-control edge remain unchanged. -/
theorem diagnostic_async_issue_order_strict (graph : ExecutionGraph SymbolicByte)
    (identities : graph.AsyncIdentityRules) (first last : Nat)
    (edge : graph.asyncIssueOrder first last) :
    DiagnosticRankBefore (diagnosticGraphScore graph first) (diagnosticGraphScore graph last):=by
  obtain ⟨point,record,event,issueHere,effectHere,identity⟩:=edge.1
  have owner:=identities.issueOwner first point record issueHere
  have programHere:=graph.event_of_async_issue first point record issueHere
  have pointHere : graph.programPoint first=some point:=by
    simp [ExecutionGraph.programPoint,programHere,Event.programPoint,EventOrigin.programPoint]
  rw [diagnostic_graph_program_score graph first point pointHere,
    diagnostic_async_effect_score graph first last point record point.thread point.instruction issueHere owner.1 owner.2 edge.1]
  exact diagnostic_program_to_async_score point point.thread point.instruction rfl rfl

theorem diagnostic_wgmma_proxy_order_strict (graph : ExecutionGraph SymbolicByte) (first last : Nat)
    (edge : graph.wgmmaProxyFenceOrder first last) :
    DiagnosticRankBefore (diagnosticGraphScore graph first) (diagnosticGraphScore graph last):=by
  obtain ⟨operation,event,fence,memory,access,readOf,here,kind,mode,permits,before,readHere,accessHere,covers⟩:=edge
  obtain ⟨issue,readMemory,issued,effect,memoryHere,load,attributes⟩:=readOf
  obtain ⟨point,n,record,issuePoint,issueRecord,operationHere,issueHere,sameThread,sameClock,identity,family⟩:=issued
  have actualOperation:=graph.event_of_wgmma_issue operation point n record operationHere
  have pointHere : graph.programPoint operation=some point:=by
    simp [ExecutionGraph.programPoint,actualOperation,Event.programPoint,EventOrigin.programPoint]
  have operationScore:=diagnostic_graph_program_score graph operation point pointHere
  have effectScore:=diagnostic_async_effect_score graph issue last issuePoint issueRecord point.thread point.instruction issueHere
    (by rw [identity]) (by rw [identity]) effect
  have start:=diagnostic_graph_po_strict graph first operation before
  apply diagnosticRank_transitive _ (diagnosticGraphScore graph operation) _ start
  rw [operationScore,effectScore]
  exact diagnostic_program_to_async_score point point.thread point.instruction rfl rfl

#print axioms diagnostic_graph_program_score
#print axioms diagnostic_graph_po_strict
#print axioms diagnostic_async_effect_score
#print axioms diagnostic_async_issue_order_strict
#print axioms diagnostic_wgmma_proxy_order_strict
end HopperMatmul.DescriptorBootstrap
