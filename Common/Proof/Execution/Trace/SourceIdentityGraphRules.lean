import Common.Proof.Execution.Collectives.AsyncIssueIncomingRules
import Common.Proof.Execution.Trace.SourceIdentityRules
import Common.Proof.Execution.Trace.ProgramIdentityGraphRules
import Common.Proof.Execution.Collectives.WgmmaObservedEventRules
namespace PTX.Model
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768

theorem observed_async_event_in_execution {launch : KernelLaunch} (e : ObservedExecution launch)
    (event : Event SymbolicByte) (identity : AsyncIdentity) (member : event∈e.events)
    (origin : event.origin.asyncIdentity?=some identity) : event∈e.execution.events:=by
  simp only [ObservedExecution.events,List.mem_append,List.mem_singleton] at member
  rcases member with ((start | raw) | finish) | observer
  · subst event;cases origin
  · exact raw
  · subst event;cases origin
  · obtain ⟨site,here,equal⟩:=List.mem_map.mp observer
    subst event;cases origin

/-- Lift local evaluator provenance to the actual all-thread graph. Global
uniqueness uses logical thread identity and actual program-point uniqueness;
no event enumeration order is added to causality. -/
theorem observed_async_identity_rules {launch : KernelLaunch} (e : ObservedExecution launch)
    (each : ∀ thread,StateSourceIdentity (launch.geometry.threadId thread) (e.execution.finalState thread))
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat) :
    (e.toGraph rf co sc).AsyncIdentityRules:=by
  let graph:=e.toGraph rf co sc
  have uniquePoints:=observed_unique_program_points e (fun thread=>(each thread).1) rf co sc
  have issueThread (id : Nat) (point : ProgramPoint) (record : AsyncIssueRecord)
      (found : graph.asyncIssue? id=some (point,record)) :
      ∃ thread,IssueIn (e.execution.finalState thread).events point record:=by
    have here:=graph.event_of_async_issue id point record found
    have observed : (⟨.program point,.asyncIssue record⟩:Event SymbolicByte)∈e.events:=List.mem_iff_getElem?.mpr ⟨id,here⟩
    have raw:=observed_program_event_in_execution e _ point observed rfl
    exact (e.execution.event_mem _).mp raw
  have pointOwner (thread : ThreadCoord launch.geometry) (point : ProgramPoint) (record : AsyncIssueRecord)
      (member : IssueIn (e.execution.finalState thread).events point record) :
      point.thread=launch.geometry.threadId thread:=by
    apply (each thread).1.owner point
    exact List.mem_filterMap.mpr ⟨⟨.program point,.asyncIssue record⟩,member,rfl⟩
  refine ⟨?_,?_,?_⟩
  · intro id point record found
    obtain ⟨thread,member⟩:=issueThread id point record found
    exact (each thread).2.owner point record member
  · intro first last point actual left right foundLeft foundRight identity
    obtain ⟨threadA,leftMember⟩:=issueThread first point left foundLeft
    obtain ⟨threadB,rightMember⟩:=issueThread last actual right foundRight
    have leftOwner:=(each threadA).2.owner point left leftMember
    have rightOwner:=(each threadB).2.owner actual right rightMember
    have sameThread : point.thread=actual.thread:=leftOwner.1.symm.trans
      ((congrArg AsyncIdentity.issuer identity).trans rightOwner.1)
    have sameCoord : threadA=threadB:=launch.geometry.threadId_injective
      ((pointOwner threadA point left leftMember).symm.trans
        (sameThread.trans (pointOwner threadB actual right rightMember)))
    subst threadB
    have samePoint:=(each threadA).2.unique point actual left right leftMember rightMember identity
    apply uniquePoints first last point
    · have here:=graph.event_of_async_issue first point left foundLeft
      dsimp only [graph] at here
      simp [ExecutionGraph.programPoint,here,Event.programPoint,EventOrigin.programPoint]
    · have here:=graph.event_of_async_issue last actual right foundRight
      dsimp only [graph] at here
      simp [ExecutionGraph.programPoint,here,Event.programPoint,EventOrigin.programPoint,←samePoint]
  · intro id event identity here origin
    have observed : event∈e.events:=List.mem_iff_getElem?.mpr ⟨id,here⟩
    have raw:=observed_async_event_in_execution e event identity observed origin
    obtain ⟨thread,member⟩:=(e.execution.event_mem event).mp raw
    obtain ⟨point,record,issueMember,same⟩:=(each thread).2.known event member identity origin
    have issueRaw : (⟨.program point,.asyncIssue record⟩:Event SymbolicByte)∈e.execution.events:=
      (e.execution.event_mem _).mpr ⟨thread,issueMember⟩
    have issueObserved : (⟨.program point,.asyncIssue record⟩:Event SymbolicByte)∈e.events:=by
      simp only [ObservedExecution.events,List.mem_append,List.mem_singleton]
      exact Or.inl (Or.inl (Or.inr issueRaw))
    obtain ⟨issue,issueHere⟩:=List.mem_iff_getElem?.mp issueObserved
    refine ⟨issue,point,record,event,?_,here,?_⟩
    · have graphHere : (e.toGraph rf co sc).event? issue=some ⟨.program point,.asyncIssue record⟩:=issueHere
      simp [ExecutionGraph.asyncIssue?,graphHere]
    · rw [same];exact origin

#print axioms observed_async_event_in_execution
#print axioms observed_async_identity_rules
end PTX.Model
