import Common.Proof.Correspondence.FenceSCSpecification

namespace PTX.Model.Tests.SCWitnessRange
open PTX.Model

def thread (block : Nat) : ThreadId:=⟨⟨⟨0,0,0⟩,block⟩,0,0⟩
def fence (block : Nat) : Event SymbolicByte :=
  ⟨.program ⟨thread block,1,0,0⟩,.fence .sc .cta⟩
def order (x y : Nat) : Prop:=x=0 ∧ y=1

def graph : ExecutionGraph SymbolicByte :=
  ⟨[fence 0,fence 1],fun _=>none,fun _=>.bits 0,
    fun _ _ _=>False,fun _ _ _=>False,order,none⟩

theorem event_bound (id : Nat) (event : Event SymbolicByte)
    (h : graph.event? id=some event) : id<2 :=
  (List.getElem?_eq_some_iff.mp h).1

theorem strong_diagonal (x y : Nat) (h : graph.strong x y) : x=y := by
  obtain ⟨a,b,ha,hb,hs⟩:=h
  have bx:=event_bound x a ha
  have by_:=event_bound y b hb
  have hx : x=0 ∨ x=1:=by omega
  have hy : y=0 ∨ y=1:=by omega
  rcases hx with rfl | rfl
  all_goals rcases hy with rfl | rfl
  all_goals simp [ExecutionGraph.event?,graph] at ha hb
  all_goals subst a;subst b
  all_goals try rfl
  all_goals simp [fence,Event.morallyStrong,Event.memory?,Event.scope?,
    EventOrigin.participant,Scope.includesParticipant,Scope.includes,thread,
    ExecutionGraph.po,ExecutionGraph.programPoint,ExecutionGraph.event?,graph,
    Event.programPoint,EventOrigin.programPoint,ProgramPoint.before] at hs

theorem external_order : graph.FenceSCSpecification order := by
  constructor
  · rintro x ⟨rfl,bad⟩;cases bad
  · rintro x y z ⟨rfl,rfl⟩ ⟨bad,_⟩;cases bad
  · rintro x y ⟨rfl,rfl⟩
    constructor <;> refine ⟨_,rfl,.cta,rfl⟩
  · intro x y distinct _ _ strong
    exact False.elim (distinct (strong_diagonal x y strong))

/-- A legal partial SC order may order fences in different CTA scopes.
Comparability of morally strong pairs does not prohibit this edge. -/
theorem scoped_sc_witness_allowed : graph.SCStructure := by
  exact graph.specification_as_generators order external_order

theorem nonstrong_sc_edge_allowed :
    graph.sc 0 1 ∧ ¬graph.strong 0 1 ∧ graph.SCStructure := by
  refine ⟨⟨rfl,rfl⟩,?_,scoped_sc_witness_allowed⟩
  intro h
  have eq:=strong_diagonal 0 1 h
  cases eq

theorem full_order_is_represented : graph.fenceSCOrder=order :=
  graph.specification_closure_eq order external_order

#print axioms scoped_sc_witness_allowed
#print axioms nonstrong_sc_edge_allowed
#print axioms full_order_is_represented
end PTX.Model.Tests.SCWitnessRange
