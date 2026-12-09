import Common.PTX.MemoryModel.Relations.WgmmaOrdering
import Common.Proof.Execution.Collectives.AsyncProgramPointRules
namespace PTX.Model.ExecutionGraph
universe u
variable {Byte : Type u}
set_option maxHeartbeats 2000000

/-- A weak async access cannot be the beginning of an ordinary or copy-aware
release pattern. This does not remove its actual completion visibility. -/
theorem weak_async_no_release_pattern (g : ExecutionGraph Byte) (id : Nat)
    (issuer : ThreadId) (instruction agent slot : Nat) (operation : MemoryOperation Byte)
    (found : g.event? id=some ⟨.asynchronous issuer instruction agent slot,.memory operation⟩)
    (weak : operation.attributes.semantics=.weak) :
    ∀ last,¬(g.ordinaryReleasePattern id last ∨ g.asyncReleasePattern id last):=by
  have outside:=g.async_not_in_po id _ issuer instruction agent slot found rfl
  rintro last (ordinary | asynchronous)
  · rcases ordinary with ⟨equal,strong,event,here,release⟩ | ⟨before,rest⟩
    · subst last
      have equalEvent:=Option.some.inj (here.symm.trans found)
      subst event
      simp [Event.hasRelease,weak] at release
    · exact outside.1 last before
  · obtain ⟨issue,event,effect,strong,before,rest⟩:=asynchronous
    exact outside.1 issue before

/-- Every non-API outgoing base-generator alternative of a real weak
mbarrier-completed write is impossible. In particular, a descriptor group
wait cannot create an outgoing edge for its data write. -/
theorem mbarrier_write_order_is_completion (g : ExecutionGraph Byte)
    (identities : g.AsyncIdentityRules) (sc : g.SCStructure)
    (barriers : BarrierMatching) (mbarriers : MBarrierMatching)
    (id : Nat) (issuer : ThreadId) (instruction agent slot : Nat)
    (operation : MemoryOperation Byte)
    (found : g.event? id=some ⟨.asynchronous issuer instruction agent slot,.memory operation⟩)
    (weak : operation.attributes.semantics=.weak) (writeOnly : operation.read=none)
    (issue : Nat) (point : ProgramPoint) (record : AsyncIssueRecord) (address : ByteAddress) (bytes : Nat)
    (issueHere : g.asyncIssue? issue=some (point,record))
    (completion : record.completion=.mbarrier address bytes) (owned : g.asyncEffectOf issue id)
    (last : Nat) (edge : g.copyAwareOrder barriers mbarriers id last) :
    g.completionSW id last:=by
  have outside:=g.async_not_in_po id _ issuer instruction agent slot found rfl
  have noRelease:=g.weak_async_no_release_pattern id issuer instruction agent slot operation found weak
  have noBarrier : g.mbarrier? id=none:=by simp [mbarrier?,found]
  have noIssue : g.asyncIssue? id=none:=by simp [asyncIssue?,found]
  have memory : g.memory? id=some operation:=by simp [memory?,found,Event.memory?]
  rcases edge with ordinary | release | phase | issueOrder | copy | group
  · rcases ordinary with scEdge | barrier | release | completion
    · obtain ⟨event,here,scope,kind⟩:=(sc.2.1 id last scEdge).1
      have equalEvent:=Option.some.inj (here.symm.trans found)
      subst event
      cases kind
    · obtain ⟨a,b,p,q,ua,ub,ha,hb,origin,rest⟩:=barrier
      have equalEvent:=Option.some.inj (ha.symm.trans found)
      subst a
      cases origin
    · obtain ⟨w,r,pattern,rest⟩:=release
      exact False.elim (noRelease w (Or.inl pattern))
    · exact completion
  · obtain ⟨w,r,pattern,rest⟩:=release
    exact False.elim (noRelease w pattern)
  · obtain ⟨object,ai,wi,ar,wr,wait,state,ap,wp,before,here,rest⟩:=phase
    rw [noBarrier] at here
    cases here
  · obtain ⟨_,_,p,r,here,rest⟩:=issueOrder
    rw [noIssue] at here
    cases here
  · obtain ⟨copyIssue,p,r,readOperation,writeOperation,hi,family,readEffect,writeEffect,
      distinct,readHere,hasRead,rest⟩:=copy
    have equalOp:=Option.some.inj (readHere.symm.trans memory)
    subst readOperation
    rw [writeOnly] at hasRead
    cases hasRead
  · exact False.elim (g.mbarrier_effect_not_group_completed identities issue id last point record
      address bytes issueHere completion owned group)

/-- At the finer primitive step level, the excluded po and proxy-fence cases
also cannot originate at this actual data effect. -/
theorem mbarrier_write_primitive_step_is_completion (g : ExecutionGraph Byte)
    (identities : g.AsyncIdentityRules) (sc : g.SCStructure)
    (barriers : BarrierMatching) (mbarriers : MBarrierMatching)
    (id : Nat) (issuer : ThreadId) (instruction agent slot : Nat)
    (operation : MemoryOperation Byte)
    (found : g.event? id=some ⟨.asynchronous issuer instruction agent slot,.memory operation⟩)
    (weak : operation.attributes.semantics=.weak) (writeOnly : operation.read=none)
    (issue : Nat) (point : ProgramPoint) (record : AsyncIssueRecord) (address : ByteAddress) (bytes : Nat)
    (issueHere : g.asyncIssue? issue=some (point,record))
    (completion : record.completion=.mbarrier address bytes) (owned : g.asyncEffectOf issue id)
    (last : Nat) (edge : g.po id last ∨ g.copyAwareOrder barriers mbarriers id last ∨ g.wgmmaProxyFenceOrder id last) :
    g.completionSW id last:=by
  rcases edge with before | order | fence
  · exact False.elim ((g.async_not_in_po id _ issuer instruction agent slot found rfl).1 last before)
  · exact g.mbarrier_write_order_is_completion identities sc barriers mbarriers id issuer instruction agent slot
      operation found weak writeOnly issue point record address bytes issueHere completion owned last order
  · obtain ⟨operation,event,proxy,mem,access,read,here,kind,rest⟩:=fence
    have equalEvent:=Option.some.inj (here.symm.trans found)
    subst event
    cases kind

#print axioms weak_async_no_release_pattern
#print axioms mbarrier_write_order_is_completion
#print axioms mbarrier_write_primitive_step_is_completion
end PTX.Model.ExecutionGraph
