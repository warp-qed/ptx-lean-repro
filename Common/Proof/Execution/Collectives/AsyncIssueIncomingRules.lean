import Common.Proof.Relations.BaseCausalityPathRules
namespace PTX.Model.ExecutionGraph
universe u
variable {Byte : Type u}
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768

theorem event_of_async_issue (g : ExecutionGraph Byte) (id : Nat)
    (point : ProgramPoint) (record : AsyncIssueRecord)
    (found : g.asyncIssue? id=some (point,record)) :
    g.event? id=some ⟨.program point,.asyncIssue record⟩:=by
  unfold asyncIssue? at found
  cases eventHere : g.event? id with
  | none=>simp [eventHere] at found
  | some event=>
    rcases event with ⟨origin,kind⟩
    cases origin <;> cases kind <;> simp_all

#print axioms event_of_async_issue

/-- In a graph with no strong write, an actual program issue receives no
non-PO base generator. This is an inversion lemma, not a new ordering rule.
Applications must derive the no-strong-write premise from their source. -/
theorem program_issue_no_incoming_nonpo (g : ExecutionGraph Byte)
    (sc : g.SCStructure) (noStrong : ∀ write,¬g.strongWrite write)
    (barriers : BarrierMatching) (mbarriers : MBarrierMatching)
    (id : Nat) (point : ProgramPoint) (record : AsyncIssueRecord)
    (found : g.event? id=some ⟨.program point,.asyncIssue record⟩) (first : Nat) :
    ¬(g.copyAwareOrder barriers mbarriers first id ∨ g.wgmmaProxyFenceOrder first id):=by
  have noBarrier : g.mbarrier? id=none:=by simp [mbarrier?,found]
  have noWait : g.asyncWait? id=none:=by simp [asyncWait?,found]
  have noMemory : g.memory? id=none:=by simp [memory?,found,Event.memory?]
  have noEffect : ∀ issue,¬g.asyncEffectOf issue id:=by
    rintro issue ⟨p,r,event,issueHere,eventHere,identity⟩
    have equalEvent:=Option.some.inj (eventHere.symm.trans found)
    subst event
    cases identity
  rintro (order | fence)
  · rcases order with ordinary | release | phase | issueOrder | copy | group
    · rcases ordinary with scEdge | barrier | release | completion
      · obtain ⟨event,here,scope,kind⟩:=(sc.2.1 first id scEdge).2
        have equalEvent:=Option.some.inj (here.symm.trans found)
        subst event
        cases kind
      · obtain ⟨a,b,p,q,ua,ub,ha,hb,oa,ob,ka,kb,rest⟩:=barrier
        have equalEvent:=Option.some.inj (hb.symm.trans found)
        subst b
        cases kb
      · obtain ⟨write,read,pattern,rest⟩:=release
        rcases pattern with ⟨_,strong,_⟩ | ⟨_,strong,_⟩ <;> exact noStrong write strong
      · rcases completion with ⟨a,b,p,launch,ha,hb,oa,ka,ob,kb,rest⟩ |
          ⟨a,b,launch,address,ha,hb,oa,ka,ob,rest⟩ |
          ⟨a,b,p,launch,ha,hb,oa,ka,ob,kb,rest⟩ |
          ⟨a,b,t,inst,ag,sl,launch,ha,hb,oa,ob,kb,rest⟩
        all_goals have equalEvent:=Option.some.inj (hb.symm.trans found)
        all_goals subst b
        all_goals first
          | solve | cases ob
          | solve | cases kb
    · obtain ⟨write,read,pattern,rest⟩:=release
      rcases pattern with ordinary | ⟨issue,event,effect,strong,rest⟩
      · rcases ordinary with ⟨_,strong,_⟩ | ⟨_,strong,_⟩ <;> exact noStrong write strong
      · exact noStrong write strong
    · obtain ⟨object,ai,wi,ar,wr,wait,state,ap,wp,before,hereA,hereB,rest⟩:=phase
      rw [noBarrier] at hereB
      cases hereB
    · exact noEffect first issueOrder.1
    · obtain ⟨issue,p,r,readOperation,writeOperation,hi,family,readEffect,writeEffect,rest⟩:=copy
      exact noEffect issue writeEffect
    · obtain ⟨issue,p,wait,mem,required,effect,waitHere,rest⟩:=group
      rw [noWait] at waitHere
      cases waitHere
  · obtain ⟨operation,event,proxy,memory,access,read,rest⟩:=fence
    obtain ⟨issue,readMemory,issued,effect,here,load,attributes⟩:=read
    rw [noMemory] at here
    cases here

/-- Every full base path ending at that real issue has an actual last PO
edge. The prefix is optional; asynchronous callers can exclude the empty case. -/
theorem program_issue_base_has_program_predecessor (g : ExecutionGraph Byte)
    (sc : g.SCStructure) (noStrong : ∀ write,¬g.strongWrite write)
    (barriers : BarrierMatching) (mbarriers : MBarrierMatching)
    (id : Nat) (point : ProgramPoint) (record : AsyncIssueRecord)
    (found : g.event? id=some ⟨.program point,.asyncIssue record⟩) (first : Nat)
    (path : g.wgmmaAwareBaseCausality barriers mbarriers first id) :
    ∃ previous,Rel.optional (g.wgmmaAwareBaseCausality barriers mbarriers) first previous ∧ g.po previous id:=by
  have primitive:=g.wgmma_base_primitive_path barriers mbarriers first id path
  cases primitive with
  | edge edge=>
    refine ⟨first,Or.inl rfl,?_⟩
    rcases edge with before | order
    · exact before
    · exact False.elim (g.program_issue_no_incoming_nonpo sc noStrong barriers mbarriers id point record found first order)
  | tail before edge=>
    refine ⟨_,Or.inr (g.primitive_path_wgmma_base barriers mbarriers _ _ before),?_⟩
    rcases edge with before | order
    · exact before
    · exact False.elim (g.program_issue_no_incoming_nonpo sc noStrong barriers mbarriers id point record found _ order)

#print axioms program_issue_no_incoming_nonpo
#print axioms program_issue_base_has_program_predecessor
end PTX.Model.ExecutionGraph
