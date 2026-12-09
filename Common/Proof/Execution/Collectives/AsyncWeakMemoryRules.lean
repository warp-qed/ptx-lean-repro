import Common.PTX.MemoryModel.Protocols.AsyncGroups
namespace PTX.Model
universe u
namespace ByteGraph
variable {Byte : Type u}
theorem Observation.first_strong {g : ByteGraph Byte} {po : Rel Nat} {x y : Nat}
    (observed : g.Observation po x y) : ∃ middle,g.strong po x middle:=by
  induction observed with
  | direct strong source=>exact ⟨_,strong⟩
  | throughRMW first rmw last ihFirst ihLast=>exact ihFirst
end ByteGraph
namespace ExecutionGraph
variable {Byte : Type u}

/-- An asynchronous weak effect has neither a po point nor effective scope;
therefore it cannot start an observation-order chain. Actual byte causality
may still arise through instruction-specific completion rules. -/
theorem async_weak_not_strong (g : ExecutionGraph Byte) (id : Nat) (thread : ThreadId)
    (instruction agent slot : Nat) (operation : MemoryOperation Byte)
    (found : g.event? id=some ⟨.asynchronous thread instruction agent slot,.memory operation⟩)
    (weak : operation.attributes.effectiveScope=none) :
    ∀ other,¬g.toByteGraph.strong g.po id other:=by
  have outside:=g.async_not_in_po id _ thread instruction agent slot found rfl
  have actual : g.toByteGraph.operation id=some operation:=by
    simp only [toByteGraph,memory?,found,Option.bind,Event.memory?]
  rintro other ⟨a,b,ha,hb,strong⟩
  have aEq : a=operation:=Option.some.inj (ha.symm.trans actual)
  subst a
  rcases strong.1 with before | after | ⟨sx,sy,scope,rest⟩
  · exact outside.1 other before
  · exact outside.2 other after
  · rw [weak] at scope
    cases scope

theorem async_weak_no_observation (g : ExecutionGraph Byte) (id : Nat) (thread : ThreadId)
    (instruction agent slot : Nat) (operation : MemoryOperation Byte)
    (found : g.event? id=some ⟨.asynchronous thread instruction agent slot,.memory operation⟩)
    (weak : operation.attributes.effectiveScope=none) :
    ∀ other,¬g.toByteGraph.Observation g.po id other:=by
  intro other observed
  obtain ⟨middle,strong⟩:=observed.first_strong
  exact g.async_weak_not_strong id thread instruction agent slot operation found weak middle strong
#print axioms ByteGraph.Observation.first_strong
#print axioms async_weak_not_strong
#print axioms async_weak_no_observation
end ExecutionGraph
end PTX.Model
