import Common.Proof.Relations.BaseCausalityPathRules
namespace PTX.Model.ExecutionGraph
universe u
variable {Byte : Type u}
set_option maxHeartbeats 2000000

theorem weak_async_no_acquire_pattern (g : ExecutionGraph Byte) (id : Nat)
    (issuer : ThreadId) (instruction agent slot : Nat) (operation : MemoryOperation Byte)
    (found : g.event? id=some ⟨.asynchronous issuer instruction agent slot,.memory operation⟩)
    (weak : operation.attributes.semantics=.weak) (matching : MBarrierMatching) :
    ∀ first,¬(g.ordinaryAcquirePattern first id ∨ g.asyncAcquirePattern matching first id):=by
  have outside:=g.async_not_in_po id _ issuer instruction agent slot found rfl
  rintro first (ordinary | asynchronous)
  · rcases ordinary with ⟨equal,strong,event,here,acquire⟩ | ⟨before,rest⟩
    · have equalEvent:=Option.some.inj (here.symm.trans found)
      subst event
      simp [Event.hasAcquire,weak] at acquire
    · exact outside.2 first before
  · obtain ⟨issue,wait,event,strong,completion,before,rest⟩:=asynchronous
    exact outside.2 wait before

/-- API completion ends at a boundary,observer or new program thread; it
cannot enter an old asynchronous effect. -/
theorem asynchronous_no_incoming_completion (g : ExecutionGraph Byte) (id : Nat)
    (event : Event Byte) (issuer : ThreadId) (instruction agent slot : Nat)
    (found : g.event? id=some event) (origin : event.origin=.asynchronous issuer instruction agent slot) :
    ∀ first,¬g.completionSW first id:=by
  intro first completion
  rcases completion with ⟨a,b,p,launch,ha,hb,oa,ka,ob,rest⟩ |
    ⟨a,b,launch,address,ha,hb,oa,ka,ob,rest⟩ |
    ⟨a,b,p,launch,ha,hb,oa,ka,ob,rest⟩ |
    ⟨a,b,t,inst,ag,sl,launch,ha,hb,oa,ob,rest⟩
  all_goals have same : b=event:=Option.some.inj (hb.symm.trans found)
  all_goals subst b
  all_goals rw [origin] at ob
  all_goals cases ob

/-- A primitive edge entering a real weak TMA store must be its own issue
edge. Other issues or group identities cannot be substituted. -/
theorem mbarrier_store_incoming_order_is_own_issue (g : ExecutionGraph Byte)
    (identities : g.AsyncIdentityRules) (sc : g.SCStructure)
    (barriers : BarrierMatching) (mbarriers : MBarrierMatching)
    (id : Nat) (issuer : ThreadId) (instruction agent slot : Nat)
    (operation : MemoryOperation Byte)
    (found : g.event? id=some ⟨.asynchronous issuer instruction agent slot,.memory operation⟩)
    (weak : operation.attributes.semantics=.weak)
    (issue : Nat) (point : ProgramPoint) (record : AsyncIssueRecord) (address : ByteAddress) (bytes : Nat)
    (issueHere : g.asyncIssue? issue=some (point,record))
    (completion : record.completion=.mbarrier address bytes) (owned : g.asyncEffectOf issue id)
    (first : Nat) (edge : g.copyAwareOrder barriers mbarriers first id) : first=issue:=by
  have noAcquire:=g.weak_async_no_acquire_pattern id issuer instruction agent slot operation found weak mbarriers
  have noBarrier : g.mbarrier? id=none:=by simp [mbarrier?,found]
  have noWait : g.asyncWait? id=none:=by simp [asyncWait?,found]
  rcases edge with ordinary | release | phase | issueOrder | copy | group
  · rcases ordinary with scEdge | barrier | release | complete
    · obtain ⟨event,here,scope,kind⟩:=(sc.2.1 first id scEdge).2
      have equalEvent:=Option.some.inj (here.symm.trans found)
      subst event
      cases kind
    · obtain ⟨a,b,p,q,ua,ub,ha,hb,oa,ob,rest⟩:=barrier
      have equalEvent:=Option.some.inj (hb.symm.trans found)
      subst b
      cases ob
    · obtain ⟨w,r,pattern,acquire,rest⟩:=release
      exact False.elim (noAcquire r (Or.inl acquire))
    · exact False.elim (g.asynchronous_no_incoming_completion id _ issuer instruction agent slot found rfl first complete)
  · obtain ⟨w,r,pattern,acquire,rest⟩:=release
    exact False.elim (noAcquire r acquire)
  · obtain ⟨object,ai,wi,ar,wr,wait,state,ap,wp,before,hereA,hereB,rest⟩:=phase
    rw [noBarrier] at hereB
    cases hereB
  · exact g.async_effect_has_unique_issue identities first issue id issueOrder.1 owned
  · obtain ⟨copyIssue,p,r,readOperation,writeOperation,hi,family,readEffect,writeEffect,rest⟩:=copy
    have same:=g.async_effect_has_unique_issue identities copyIssue issue id writeEffect owned
    subst copyIssue
    have records : (p,r)=(point,record):=Option.some.inj (hi.symm.trans issueHere)
    cases records
    rw [completion] at family
    cases family
  · obtain ⟨copyIssue,p,wait,mem,required,copyEffect,waitHere,rest⟩:=group
    rw [noWait] at waitHere
    cases waitHere

theorem mbarrier_store_incoming_primitive_is_own_issue (g : ExecutionGraph Byte)
    (identities : g.AsyncIdentityRules) (sc : g.SCStructure)
    (barriers : BarrierMatching) (mbarriers : MBarrierMatching)
    (id : Nat) (issuer : ThreadId) (instruction agent slot : Nat)
    (operation : MemoryOperation Byte)
    (found : g.event? id=some ⟨.asynchronous issuer instruction agent slot,.memory operation⟩)
    (weak : operation.attributes.semantics=.weak) (store : operation.kind=.store)
    (issue : Nat) (point : ProgramPoint) (record : AsyncIssueRecord) (address : ByteAddress) (bytes : Nat)
    (issueHere : g.asyncIssue? issue=some (point,record))
    (completion : record.completion=.mbarrier address bytes) (owned : g.asyncEffectOf issue id)
    (first : Nat) (edge : g.po first id ∨ g.copyAwareOrder barriers mbarriers first id ∨ g.wgmmaProxyFenceOrder first id) :
    first=issue:=by
  rcases edge with before | order | fence
  · exact False.elim ((g.async_not_in_po id _ issuer instruction agent slot found rfl).2 first before)
  · exact g.mbarrier_store_incoming_order_is_own_issue identities sc barriers mbarriers id issuer instruction agent slot
      operation found weak issue point record address bytes issueHere completion owned first order
  · obtain ⟨op,event,proxy,memory,access,read,rest⟩:=fence
    obtain ⟨readIssue,readMemory,issued,effect,here,load,attributes⟩:=read
    have actual : g.memory? id=some operation:=by simp [memory?,found,Event.memory?]
    have same:=Option.some.inj (here.symm.trans actual)
    subst readMemory
    rw [store] at load
    cases load

/-- Last-step inversion of the full computed base: any path to this effect
must already reach its own real issue. The prefix may initially be empty. -/
theorem mbarrier_store_base_passes_own_issue (g : ExecutionGraph Byte)
    (identities : g.AsyncIdentityRules) (sc : g.SCStructure)
    (barriers : BarrierMatching) (mbarriers : MBarrierMatching)
    (id : Nat) (issuer : ThreadId) (instruction agent slot : Nat)
    (operation : MemoryOperation Byte)
    (found : g.event? id=some ⟨.asynchronous issuer instruction agent slot,.memory operation⟩)
    (weak : operation.attributes.semantics=.weak) (store : operation.kind=.store)
    (issue : Nat) (point : ProgramPoint) (record : AsyncIssueRecord) (address : ByteAddress) (bytes : Nat)
    (issueHere : g.asyncIssue? issue=some (point,record))
    (completion : record.completion=.mbarrier address bytes) (owned : g.asyncEffectOf issue id)
    (first : Nat) (path : g.wgmmaAwareBaseCausality barriers mbarriers first id) :
    Rel.optional (g.wgmmaAwareBaseCausality barriers mbarriers) first issue:=by
  have primitive:=g.wgmma_base_primitive_path barriers mbarriers first id path
  cases primitive with
  | edge edge=>
    exact Or.inl (g.mbarrier_store_incoming_primitive_is_own_issue identities sc barriers mbarriers
      id issuer instruction agent slot operation found weak store issue point record address bytes issueHere completion owned first edge)
  | tail before edge=>
    have same:=g.mbarrier_store_incoming_primitive_is_own_issue identities sc barriers mbarriers
      id issuer instruction agent slot operation found weak store issue point record address bytes issueHere completion owned _ edge
    exact Or.inr (by rw [←same];exact g.primitive_path_wgmma_base barriers mbarriers _ _ before)
#print axioms mbarrier_store_base_passes_own_issue

#print axioms weak_async_no_acquire_pattern
#print axioms asynchronous_no_incoming_completion
#print axioms mbarrier_store_incoming_order_is_own_issue
#print axioms mbarrier_store_incoming_primitive_is_own_issue
end PTX.Model.ExecutionGraph
