import Kernels.AmpereTiledMatmul.BootstrapKnownEvents
namespace AmpereTiledMatmul.ParameterDependencyForward
open PTX.Model
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192

def issuePointShape (event : Event SymbolicByte) : Prop :=
  ∀ point record,event.origin=.program point → event.kind=.asyncIssue record →
    point.slot=0 ∧ point.phase=0

def asyncOriginShape (event : Event SymbolicByte) : Prop :=
  ∀ identity,event.origin.asyncIdentity?=some identity →
    ∃ lane : Fin 32,identity=(copyRecord lane 78).identity ∨ identity=(copyRecord lane 79).identity

theorem thread_issue_point_shape (cta : Fin 2) (lane : Fin 32) :
    ∀ event∈threadSequence cta lane,issuePointShape event := by
  fin_cases cta <;>
    simp only [threadSequence,parameterSequence,parameterEvent,activeSequence,
      publicationSequence,cpAsyncEvents,matrixEvents,matrixMultiplyEvent,storeSequence,
      outputWriteEvent,
      List.forall_mem_append,List.forall_mem_cons,List.forall_mem_nil,List.forall_mem_map,
      List.map_append,List.map_cons,List.map_nil]
  all_goals try simp only [List.forall_mem_append,List.forall_mem_cons,List.forall_mem_nil,List.forall_mem_map]
  all_goals simp [issuePointShape,or_imp,forall_and]

theorem thread_async_origin_shape (cta : Fin 2) (lane : Fin 32) :
    ∀ event∈threadSequence cta lane,asyncOriginShape event := by
  fin_cases cta <;>
    simp only [threadSequence,parameterSequence,parameterEvent,activeSequence,
      publicationSequence,cpAsyncEvents,matrixEvents,matrixMultiplyEvent,storeSequence,
      outputWriteEvent,
      List.forall_mem_append,List.forall_mem_cons,List.forall_mem_nil,List.forall_mem_map,
      List.map_append,List.map_cons,List.map_nil]
  all_goals try simp only [List.forall_mem_append,List.forall_mem_cons,List.forall_mem_nil,List.forall_mem_map]
  all_goals simp [asyncOriginShape,EventOrigin.asyncIdentity?,or_imp,forall_and]
  all_goals repeat' first
    | exact ⟨lane,Or.inl rfl⟩
    | exact ⟨lane,Or.inr rfl⟩
    | constructor

theorem graph_issue_point_shape (profile : MachineProfile) :
    ∀ id event,(graph profile).event? id=some event → issuePointShape event := by
  apply graph_property profile issuePointShape
  · simp [issuePointShape,or_imp,forall_and]
  · simp [issuePointShape,or_imp,forall_and]
  · exact thread_issue_point_shape
  · intro site
    simp [issuePointShape,observerEvent]

theorem graph_async_origin_shape (profile : MachineProfile) :
    ∀ id event,(graph profile).event? id=some event → asyncOriginShape event := by
  apply graph_property profile asyncOriginShape
  · simp [asyncOriginShape,EventOrigin.asyncIdentity?,or_imp,forall_and]
  · simp [asyncOriginShape,EventOrigin.asyncIdentity?,or_imp,forall_and]
  · exact thread_async_origin_shape
  · intro site
    simp [asyncOriginShape,observerEvent,EventOrigin.asyncIdentity?]

theorem issue_program_point (profile : MachineProfile) (id : Nat) (point : ProgramPoint)
    (record : AsyncIssueRecord) (h : (graph profile).asyncIssue? id=some (point,record)) :
    (graph profile).programPoint id=some point ∧ point.slot=0 ∧ point.phase=0 := by
  unfold ExecutionGraph.asyncIssue? at h
  cases he : (graph profile).event? id with
  | none=>simp only [he,reduceCtorEq] at h
  | some event=>
    have shape:=graph_issue_point_shape profile id event he
    rw [he] at h
    cases ho : event.origin <;> cases hk : event.kind <;>
      simp only [ho,hk,reduceCtorEq,Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl⟩
    exact ⟨by simp [ExecutionGraph.programPoint,he,Event.programPoint,ho,EventOrigin.programPoint],
      shape _ _ ho hk⟩

theorem graph_issue_unique (profile : MachineProfile) (a b : Nat)
    (p q : ProgramPoint) (ra rb : AsyncIssueRecord)
    (ha : (graph profile).asyncIssue? a=some (p,ra))
    (hb : (graph profile).asyncIssue? b=some (q,rb))
    (same : ra.identity=rb.identity) : a=b := by
  have ownA:=graph_issue_owner profile a p ra ha
  have ownB:=graph_issue_owner profile b q rb hb
  have pa:=issue_program_point profile a p ra ha
  have pb:=issue_program_point profile b q rb hb
  have threadEq : p.thread=q.thread :=
    ownA.1.symm.trans ((congrArg AsyncIdentity.issuer same).trans ownB.1)
  have clockEq : p.instruction=q.instruction :=
    ownA.2.symm.trans ((congrArg AsyncIdentity.instruction same).trans ownB.2)
  have slotEq : p.slot=q.slot := pa.2.1.trans pb.2.1.symm
  have phaseEq : p.phase=q.phase := pa.2.2.trans pb.2.2.symm
  have pointEq : p=q := by
    cases p;cases q
    cases threadEq;cases clockEq;cases slotEq;cases phaseEq
    rfl
  rw [←pointEq] at pb
  exact graph_program_points profile a b p pa.1 pb.1

theorem graph_known_effect (profile : MachineProfile) (id : Nat)
    (event : Event SymbolicByte) (identity : AsyncIdentity)
    (he : (graph profile).event? id=some event)
    (hi : event.origin.asyncIdentity?=some identity) :
    ∃ issue,(graph profile).asyncEffectOf issue id := by
  obtain ⟨lane,first | second⟩:=graph_async_origin_shape profile id event he identity hi
  · refine ⟨activeEventId lane 7,activePoint lane 78 0 0,copyRecord lane 78,event,
      copy_a_issue profile lane,he,?_⟩
    rw [←first]
    exact hi
  · refine ⟨activeEventId lane 10,activePoint lane 79 0 0,copyRecord lane 79,event,
      copy_b_issue profile lane,he,?_⟩
    rw [←second]
    exact hi

theorem graph_async_identities (profile : MachineProfile) : (graph profile).AsyncIdentityRules where
  issueOwner:=graph_issue_owner profile
  unique:=graph_issue_unique profile
  knownEffect:=graph_known_effect profile

#print axioms thread_issue_point_shape
#print axioms thread_async_origin_shape
#print axioms graph_issue_point_shape
#print axioms graph_async_origin_shape
#print axioms issue_program_point
#print axioms graph_issue_unique
#print axioms graph_known_effect
#print axioms graph_async_identities
end AmpereTiledMatmul.ParameterDependencyForward
