import Tests.Execution.StoreBuffering.GraphProof
import Common.Proof.Relations.PlainCausalityRules

namespace PTX.Model.Tests.StoreBufferingExecution
open PTX.Model
set_option maxHeartbeats 8000000
set_option maxRecDepth 32768

theorem event_bound (id : Nat) (event : Event SymbolicByte)
    (h : graph.event? id=some event) : id<18 := by
  have hb:=(List.getElem?_eq_some_iff.mp h).1
  change id<graph.events.length at hb
  rw [actual_events] at hb
  exact hb

theorem point_bound (id : Nat) (point : ProgramPoint)
    (hp : graph.programPoint id=some point) : 1 ≤ id ∧ id ≤ 8 := by
  have bound : id<18 := by
    cases he : graph.event? id with
    | none => simp [ExecutionGraph.programPoint,he] at hp
    | some event => exact event_bound id event he
  have cases : id=0 ∨ id=1 ∨ id=2 ∨ id=3 ∨ id=4 ∨ id=5 ∨ id=6 ∨ id=7 ∨ id=8 ∨ id=9 ∨ id=10 ∨ id=11 ∨ id=12 ∨ id=13 ∨ id=14 ∨ id=15 ∨ id=16 ∨ id=17 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp [ExecutionGraph.programPoint,ExecutionGraph.event?,actual_events,
    events,threadEvents,observerEvent,Event.programPoint,EventOrigin.programPoint] at hp
  all_goals decide

def orderBound (x y : Nat) : Prop :=
  x<y ∧ (y<9 → x=0 ∨ (1≤x ∧ y≤4) ∨ (5≤x ∧ y≤8))

theorem orderBound_transitive : Rel.Transitive orderBound := by
  intro x y z hxy hyz
  rcases hxy with ⟨hxy,groupsXY⟩
  rcases hyz with ⟨hyz,groupsYZ⟩
  constructor
  · omega
  · intro hz
    have hy : y<9:=by omega
    have h1:=groupsXY hy
    have h2:=groupsYZ hz
    omega

theorem po_bound (x y : Nat) (h : graph.po x y) : orderBound x y := by
  obtain ⟨p,q,hp,hq,before⟩:=h
  have hx:=point_bound x p hp
  have hy:=point_bound y q hq
  have casesX : x=1 ∨ x=2 ∨ x=3 ∨ x=4 ∨ x=5 ∨ x=6 ∨ x=7 ∨ x=8 := by omega
  have casesY : y=1 ∨ y=2 ∨ y=3 ∨ y=4 ∨ y=5 ∨ y=6 ∨ y=7 ∨ y=8 := by omega
  rcases casesX with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals rcases casesY with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp [ExecutionGraph.programPoint,ExecutionGraph.event?,actual_events,
    events,threadEvents,observerEvent,Event.programPoint,EventOrigin.programPoint] at hp hq
  all_goals subst p;subst q
  all_goals simp [ProgramPoint.before,thread,geometry,coord,Coord3.linear,Dim3.volume,LaunchGeometry.threadId] at before
  all_goals simp [orderBound]

theorem completion_bound (x y : Nat) (h : graph.completionSW x y) : orderBound x y := by
  rcases h with ⟨a,b,p,launch,hx,hy,ha,hak,hb,hbk,hl⟩ |
    ⟨a,b,launch,address,hx,hy,ha,hak,hb,hm⟩ |
    ⟨a,b,p,launch,hx,hy,ha,hak,hb,hbk,hl⟩ |
    ⟨a,b,thread,instruction,agent,slot,launch,hx,hy,ha,hb,hbk,hl⟩
  all_goals have boundX:=event_bound x a hx
  all_goals have boundY:=event_bound y b hy
  all_goals have casesX : x=0 ∨ x=1 ∨ x=2 ∨ x=3 ∨ x=4 ∨ x=5 ∨ x=6 ∨ x=7 ∨ x=8 ∨ x=9 ∨ x=10 ∨ x=11 ∨ x=12 ∨ x=13 ∨ x=14 ∨ x=15 ∨ x=16 ∨ x=17 := by omega
  all_goals have casesY : y=0 ∨ y=1 ∨ y=2 ∨ y=3 ∨ y=4 ∨ y=5 ∨ y=6 ∨ y=7 ∨ y=8 ∨ y=9 ∨ y=10 ∨ y=11 ∨ y=12 ∨ y=13 ∨ y=14 ∨ y=15 ∨ y=16 ∨ y=17 := by omega
  all_goals rcases casesX with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals rcases casesY with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp [ExecutionGraph.event?,actual_events,events,threadEvents] at hx hy
  all_goals subst a;subst b
  all_goals simp_all [observerEvent]
  all_goals simp [orderBound]

theorem base_bounded :
    Rel.Subset (witness.base observed) orderBound := by
  exact ExecutionGraph.PlainEvents.base_into graph plain no_release
    (fun _ _ h=>h) witness.barriers witness.mbarriers orderBound
    orderBound_transitive (fun {_ _} h=>po_bound _ _ h) (fun {_ _} h=>completion_bound _ _ h)

theorem po_forward (x y : Nat) (h : graph.po x y) : x<y := (po_bound x y h).1

theorem completion_forward (x y : Nat) (h : graph.completionSW x y) : x<y :=
  (completion_bound x y h).1

end PTX.Model.Tests.StoreBufferingExecution
