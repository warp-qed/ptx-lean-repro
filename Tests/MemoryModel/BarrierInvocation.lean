import Common.Proof

namespace PTX.Model.BarrierPairingAudit

def geometry : LaunchGeometry:=⟨⟨0,0⟩,⟨1,1,1⟩,⟨1,1,1⟩,⟨1,1,1⟩⟩
def coord : ThreadCoord geometry:=⟨⟨⟨0,by decide⟩,⟨0,by decide⟩,⟨0,by decide⟩⟩,⟨⟨0,by decide⟩,⟨0,by decide⟩,⟨0,by decide⟩⟩⟩
def tid : ThreadId:=geometry.threadId coord
def use : BarrierUse:=⟨0,none,true⟩
def first : ProgramPoint:=⟨tid,1,0,0⟩
def last : ProgramPoint:=⟨tid,2,0,0⟩
def retFirst : ProgramPoint:=⟨tid,1,1,1⟩
def retLast : ProgramPoint:=⟨tid,2,1,1⟩
def graph : ExecutionGraph Nat:=
  ⟨[⟨.program first,.barrierArrive use⟩,⟨.program retFirst,.barrierReturn use⟩,
    ⟨.program last,.barrierArrive use⟩,⟨.program retLast,.barrierReturn use⟩],
    fun _=>none,fun _=>0,fun _ _ _=>False,fun _ _ _=>False,fun _ _=>False,none⟩
def matching : BarrierMatching:=⟨fun id=>if id=2 then 1 else 0⟩

theorem arrival_cases (id : Nat) (p : ProgramPoint) (u : BarrierUse)
    (h : graph.barrierArrival? id=some (p,u)) :
    (id=0 ∧ p=first ∧ u=use) ∨ (id=2 ∧ p=last ∧ u=use) := by
  cases id with
  | zero=>
    have he : (first,use)=(p,u):=Option.some.inj h
    exact Or.inl ⟨rfl,(congrArg Prod.fst he).symm,(congrArg Prod.snd he).symm⟩
  | succ id=>
    cases id with
    | zero=>cases h
    | succ id=>
      cases id with
      | zero=>
        have he : (last,use)=(p,u):=Option.some.inj h
        exact Or.inr ⟨rfl,(congrArg Prod.fst he).symm,(congrArg Prod.snd he).symm⟩
      | succ id=>
        cases id with
        | zero=>cases h
        | succ id=>cases h

theorem return_cases (id : Nat) (p : ProgramPoint) (u : BarrierUse)
    (h : graph.barrierReturn? id=some (p,u)) :
    (id=1 ∧ p=retFirst ∧ u=use) ∨ (id=3 ∧ p=retLast ∧ u=use) := by
  cases id with
  | zero=>cases h
  | succ id=>
    cases id with
    | zero=>
      have he : (retFirst,use)=(p,u):=Option.some.inj h
      exact Or.inl ⟨rfl,(congrArg Prod.fst he).symm,(congrArg Prod.snd he).symm⟩
    | succ id=>
      cases id with
      | zero=>cases h
      | succ id=>
        cases id with
        | zero=>
          have he : (retLast,use)=(p,u):=Option.some.inj h
          exact Or.inr ⟨rfl,(congrArg Prod.fst he).symm,(congrArg Prod.snd he).symm⟩
        | succ id=>cases h

theorem first_po_returns : graph.po 0 1 ∧ graph.po 0 3 := by
  constructor
  · exact ⟨first,retFirst,rfl,rfl,rfl,Or.inr ⟨rfl,by decide⟩⟩
  · exact ⟨first,retLast,rfl,rfl,rfl,Or.inl (by decide)⟩

theorem second_not_before_first : ¬graph.po 2 0 := by
  simp [ExecutionGraph.po,ExecutionGraph.programPoint,ExecutionGraph.event?,graph,last,first,
    Event.programPoint,EventOrigin.programPoint,ProgramPoint.before]

theorem return_generation_differs_from_same_invocation :
    matching.generation 3≠matching.generation 2 := by decide

#print axioms return_generation_differs_from_same_invocation
theorem old_matching_fails_paired_return : ¬graph.PairedBarrierReturns matching := by
  intro h
  obtain ⟨hslot,hphase,arrival,ha,hgeneration⟩:=h 3 retLast use rfl
  have hc:=arrival_cases arrival ⟨retLast.thread,retLast.instruction,0,0⟩ use ha
  rcases hc with ⟨rfl,hpoint,huse⟩ | ⟨rfl,hpoint,huse⟩
  · have hi:=congrArg ProgramPoint.instruction hpoint
    change 2=1 at hi
    omega
  · change 1=0 at hgeneration
    omega

def goodMatching : BarrierMatching:=⟨fun id=>if id<2 then 0 else 1⟩

theorem good_matching_pairs_returns : graph.PairedBarrierReturns goodMatching := by
  intro ret point u hret
  rcases return_cases ret point u hret with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · exact ⟨rfl,rfl,0,rfl,rfl⟩
  · exact ⟨rfl,rfl,2,rfl,rfl⟩

theorem good_matching_full_rules : graph.FullCTABarrierRules geometry goodMatching := by
  constructor
  · intro id p u h
    rcases arrival_cases id p u h with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ <;> decide
  · intro ret p u h
    rcases return_cases ret p u h with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
    · exact ⟨0,⟨first,use,rfl,rfl,rfl,rfl⟩,first_po_returns.1⟩
    · refine ⟨2,⟨last,use,rfl,rfl,rfl,rfl⟩,?_⟩
      exact ⟨last,retLast,rfl,rfl,rfl,Or.inr ⟨rfl,by decide⟩⟩
  · intro a b p q ua ub ha hb ht hu hg
    rcases arrival_cases a p ua ha with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ <;>
      rcases arrival_cases b q ub hb with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ <;>
      simp [goodMatching] at hg ⊢
  · intro a b p q ua ub ha hb ht hu hp
    rcases arrival_cases a p ua ha with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ <;>
      rcases arrival_cases b q ub hb with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
    · exact False.elim (graph.po_irreflexive 0 hp)
    · decide
    · exact False.elim (second_not_before_first hp)
    · exact False.elim (graph.po_irreflexive 2 hp)
  · intro ret p u h hc thread ht hcta
    have hthreads : geometry.threads=[tid]:=rfl
    rw [hthreads] at ht
    have ht : thread=tid:=List.mem_singleton.mp ht
    subst thread
    rcases return_cases ret p u h with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
    · exact Or.inl ⟨0,first,use,rfl,rfl,rfl,rfl⟩
    · exact Or.inl ⟨2,last,use,rfl,rfl,rfl,rfl⟩
  · intro ret p u n h hc
    rcases return_cases ret p u h with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ <;> cases hc
  · exact good_matching_pairs_returns

theorem old_matching_rejected : ¬graph.FullCTABarrierRules geometry matching := by
  intro h
  exact old_matching_fails_paired_return h.pairedReturn

#print axioms old_matching_fails_paired_return
#print axioms good_matching_pairs_returns
#print axioms good_matching_full_rules

#print axioms old_matching_rejected
end PTX.Model.BarrierPairingAudit
