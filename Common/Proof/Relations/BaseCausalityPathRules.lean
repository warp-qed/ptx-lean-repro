import Common.Proof.Execution.Collectives.MBarrierEffectOrderRules
namespace PTX.Model
universe u
namespace Rel
variable {α : Type u}
/-- Extract the first real generator from any nonempty finite path. -/
theorem TC.first_step {r : Rel α} {x y : α} (path : TC r x y) :
    ∃ middle,r x middle ∧ optional (TC r) middle y:=by
  induction path with
  | edge edge=>exact ⟨_,edge,Or.inl rfl⟩
  | tail before edge ih=>
    obtain ⟨middle,first,rest⟩:=ih
    refine ⟨middle,first,Or.inr ?_⟩
    rcases rest with equal | tail
    · subst middle
      exact TC.edge edge
    · exact TC.tail tail edge
end Rel
namespace ExecutionGraph
variable {Byte : Type u}

/-- Expand the nested transitive closures into their actual primitive edges.
The result retains all protocols and adds no edge or event-list ordering. -/
theorem wgmma_base_primitive_path (g : ExecutionGraph Byte)
    (barriers : BarrierMatching) (mbarriers : MBarrierMatching) (x y : Nat)
    (path : g.wgmmaAwareBaseCausality barriers mbarriers x y) :
    Rel.TC (fun a b=>g.po a b ∨ g.copyAwareOrder barriers mbarriers a b ∨ g.wgmmaProxyFenceOrder a b) x y:=by
  have copied : ∀ {a b},g.copyAwareBaseCausality barriers mbarriers a b →
      Rel.TC (fun a b=>g.po a b ∨ g.copyAwareOrder barriers mbarriers a b ∨ g.wgmmaProxyFenceOrder a b) a b:=by
    intro a b edge
    apply Rel.tc_mono (r:=Rel.union g.po (g.copyAwareOrder barriers mbarriers)) ?_ edge
    intro a b primitive
    rcases primitive with before | order
    · exact Or.inl before
    · exact Or.inr (Or.inl order)
  induction path with
  | edge edge=>
    rcases edge with order | fence
    · exact copied order
    · exact Rel.TC.edge (Or.inr (Or.inr fence))
  | tail before edge ih=>
    apply Rel.tc_trans ih
    rcases edge with order | fence
    · exact copied order
    · exact Rel.TC.edge (Or.inr (Or.inr fence))

theorem primitive_path_wgmma_base (g : ExecutionGraph Byte)
    (barriers : BarrierMatching) (mbarriers : MBarrierMatching) (x y : Nat)
    (path : Rel.TC (fun a b=>g.po a b ∨ g.copyAwareOrder barriers mbarriers a b ∨ g.wgmmaProxyFenceOrder a b) x y) :
    g.wgmmaAwareBaseCausality barriers mbarriers x y:=by
  induction path with
  | edge edge=>
    rcases edge with before | order | fence
    · exact g.po_into_wgmma_base barriers mbarriers before
    · exact g.copy_aware_base_subset_wgmma_base barriers mbarriers (Rel.TC.edge (Or.inr order))
    · exact g.wgmma_proxy_fence_into_base barriers mbarriers fence
  | tail before edge ih=>
    apply Rel.tc_trans ih
    rcases edge with before | order | fence
    · exact g.po_into_wgmma_base barriers mbarriers before
    · exact g.copy_aware_base_subset_wgmma_base barriers mbarriers (Rel.TC.edge (Or.inr order))
    · exact g.wgmma_proxy_fence_into_base barriers mbarriers fence

theorem asynchronous_completion_target (g : ExecutionGraph Byte) (source target : Nat)
    (event : Event Byte) (issuer : ThreadId) (instruction agent slot : Nat)
    (here : g.event? source=some event) (origin : event.origin=.asynchronous issuer instruction agent slot)
    (completion : g.completionSW source target) :
    ∃ boundary launch,g.event? target=some boundary ∧ boundary.origin=.boundary launch ∧ boundary.kind=.boundary .kernelEnd ∧ issuer.launch=launch:=by
  rcases completion with ⟨a,b,p,launch,ha,hb,oa,rest⟩ | ⟨a,b,launch,address,ha,hb,oa,rest⟩ |
    ⟨a,b,p,launch,ha,hb,oa,rest⟩ | ⟨a,b,thread,inst,ag,sl,launch,ha,hb,oa,ob,kb,rest⟩
  all_goals have same : a=event:=Option.some.inj (ha.symm.trans here)
  all_goals subst a
  · rw [origin] at oa
    cases oa
  · rw [origin] at oa
    cases oa
  · rw [origin] at oa
    cases oa
  · have issuerEq : issuer=thread:=(EventOrigin.asynchronous.inj (origin.symm.trans oa)).1
    exact ⟨b,launch,hb,ob,kb,by rw [issuerEq];exact rest⟩

/-- Every base path from this actual data write first passes kernelEnd.
The optional suffix is retained,not silently assumed to stop at the boundary. -/
theorem mbarrier_write_base_passes_kernel_end (g : ExecutionGraph Byte)
    (identities : g.AsyncIdentityRules) (sc : g.SCStructure)
    (barriers : BarrierMatching) (mbarriers : MBarrierMatching)
    (id : Nat) (issuer : ThreadId) (instruction agent slot : Nat)
    (operation : MemoryOperation Byte)
    (found : g.event? id=some ⟨.asynchronous issuer instruction agent slot,.memory operation⟩)
    (weak : operation.attributes.semantics=.weak) (writeOnly : operation.read=none)
    (issue : Nat) (point : ProgramPoint) (record : AsyncIssueRecord) (address : ByteAddress) (bytes : Nat)
    (issueHere : g.asyncIssue? issue=some (point,record))
    (completion : record.completion=.mbarrier address bytes) (owned : g.asyncEffectOf issue id)
    (last : Nat) (path : g.wgmmaAwareBaseCausality barriers mbarriers id last) :
    ∃ finish boundary launch,g.event? finish=some boundary ∧ boundary.origin=.boundary launch ∧
      boundary.kind=.boundary .kernelEnd ∧ issuer.launch=launch ∧ Rel.optional (g.wgmmaAwareBaseCausality barriers mbarriers) finish last:=by
  obtain ⟨finish,first,rest⟩:=(g.wgmma_base_primitive_path barriers mbarriers id last path).first_step
  have api:=g.mbarrier_write_primitive_step_is_completion identities sc barriers mbarriers id issuer
    instruction agent slot operation found weak writeOnly issue point record address bytes issueHere completion owned finish first
  obtain ⟨boundary,launch,here,origin,kind,sameLaunch⟩:=g.asynchronous_completion_target id finish _ issuer instruction agent slot found rfl api
  refine ⟨finish,boundary,launch,here,origin,kind,sameLaunch,?_⟩
  rcases rest with equal | suffix
  · exact Or.inl equal
  · exact Or.inr (g.primitive_path_wgmma_base barriers mbarriers finish last suffix)

#print axioms Rel.TC.first_step
#print axioms wgmma_base_primitive_path
#print axioms primitive_path_wgmma_base
#print axioms asynchronous_completion_target
#print axioms mbarrier_write_base_passes_kernel_end
end ExecutionGraph
end PTX.Model
