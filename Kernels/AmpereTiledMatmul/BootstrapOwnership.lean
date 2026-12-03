import Kernels.AmpereTiledMatmul.BootstrapCausalityFacts
namespace AmpereTiledMatmul.ParameterDependencyForward
open PTX.Model
set_option maxHeartbeats 600000
set_option maxRecDepth 8192

def ownershipCheck (event : Event SymbolicByte) : Bool :=
  match event.memory? with
  | none=>true
  | some op=>op.issuer == event.origin.participant

def issueOwnerCheck (event : Event SymbolicByte) : Bool :=
  match event.origin,event.kind with
  | .program point,.asyncIssue record=>
    record.identity.issuer == point.thread && record.identity.instruction == point.instruction
  | _,_=>true

def originCheck (event : Event SymbolicByte) : Bool :=
  ownershipCheck event && issueOwnerCheck event

theorem thread_origin_checked (cta : Fin 2) (lane : Fin 32) :
    (threadSequence cta lane).all originCheck=true := by
  fin_cases cta <;>
    simp [threadSequence,parameterSequence,parameterEvent,activeSequence,publicationSequence,
      cpAsyncEvents,matrixEvents,matrixMultiplyEvent,storeSequence,outputWriteEvent,
      originCheck,ownershipCheck,issueOwnerCheck,Event.memory?,EventOrigin.participant,
      loadAInstruction,loadBInstruction,LdMatrixCount.registers]

theorem graph_origin_all (profile : MachineProfile) :
    (graph profile).events.all originCheck=true := by
  have body : ((List.finRange 2).flatMap (fun cta=>
      (List.finRange 32).flatMap (fun lane=>threadSequence cta lane))).all originCheck=true := by
    apply List.all_eq_true.mpr
    intro event member
    obtain ⟨cta,_,member⟩:=List.mem_flatMap.mp member
    obtain ⟨lane,_,member⟩:=List.mem_flatMap.mp member
    exact (List.all_eq_true.mp (thread_origin_checked cta lane)) event member
  have observer : (observed profile).observerEvents.all originCheck=true := by
    apply List.all_eq_true.mpr
    intro event member
    change event∈(observed profile).domain.sites.map
      (fun site=>observerEvent params.launch site ((observed profile).observed site.physical)) at member
    obtain ⟨site,_,eq⟩:=List.mem_map.mp member
    rw [←eq]
    rfl
  rw [graph_events]
  simp only [List.all_append,List.all_cons,List.all_nil]
  rw [body,observer]
  rfl

theorem graph_origin_checked (profile : MachineProfile) (id : Nat) (event : Event SymbolicByte)
    (he : (graph profile).event? id=some event) : originCheck event=true :=
  (List.all_eq_true.mp (graph_origin_all profile)) event (List.mem_of_getElem? he)

theorem graph_ownership (profile : MachineProfile) : (graph profile).eventOwnership := by
  intro id event he op hm
  have checks:=graph_origin_checked profile id event he
  simp only [originCheck,Bool.and_eq_true] at checks
  simpa only [ownershipCheck,hm,beq_iff_eq] using checks.1

theorem graph_issue_owner (profile : MachineProfile) (id : Nat)
    (point : ProgramPoint) (record : AsyncIssueRecord)
    (h : (graph profile).asyncIssue? id=some (point,record)) :
    record.identity.issuer=point.thread ∧ record.identity.instruction=point.instruction := by
  unfold ExecutionGraph.asyncIssue? at h
  cases he : (graph profile).event? id with
  | none=>simp only [he,reduceCtorEq] at h
  | some event=>
    have checks:=graph_origin_checked profile id event he
    simp only [originCheck,Bool.and_eq_true] at checks
    have check:=checks.2
    rw [he] at h
    cases ho : event.origin <;> cases hk : event.kind <;>
      simp only [ho,hk,reduceCtorEq,Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl⟩
    simpa only [issueOwnerCheck,ho,hk,Bool.and_eq_true,beq_iff_eq] using check

#print axioms thread_origin_checked
#print axioms graph_origin_all
#print axioms graph_origin_checked
#print axioms graph_ownership
#print axioms graph_issue_owner
end AmpereTiledMatmul.ParameterDependencyForward
