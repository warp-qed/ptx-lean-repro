import Tests.Execution.LoadBuffering.GraphProof
import Common.Proof.Relations.PlainCausalityRules

namespace PTX.Model.Tests.LoadBufferingExecution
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

theorem point_positions (id : Nat) (point : ProgramPoint)
    (found : graph.programPoint id=some point) :
    (id=1 ∧ point=⟨thread 0,0,0,0⟩) ∨
    (id=2 ∧ point=⟨thread 0,5,0,0⟩) ∨
    (id=3 ∧ point=⟨thread 0,7,0,0⟩) ∨
    (id=4 ∧ point=⟨thread 0,8,0,0⟩) ∨
    (id=5 ∧ point=⟨thread 1,0,0,0⟩) ∨
    (id=6 ∧ point=⟨thread 1,5,0,0⟩) ∨
    (id=7 ∧ point=⟨thread 1,7,0,0⟩) ∨
    (id=8 ∧ point=⟨thread 1,8,0,0⟩) := by
  have bounds:=point_bound id point found
  have cases : id=1 ∨ id=2 ∨ id=3 ∨ id=4 ∨ id=5 ∨ id=6 ∨ id=7 ∨ id=8 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp [ExecutionGraph.programPoint,ExecutionGraph.event?,actual_events,
    events,threadEvents,observerEvent,Event.programPoint,EventOrigin.programPoint] at found
  all_goals subst point
  all_goals simp

theorem po_bound (x y : Nat) (h : graph.po x y) : orderBound x y := by
  obtain ⟨p,q,hp,hq,before⟩:=h
  have first:=point_positions x p hp
  have last:=point_positions y q hq
  have distinct : thread 0 ≠ thread 1 := by decide
  have reverse : thread 1 ≠ thread 0 := Ne.symm distinct
  rcases first with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ |
    ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  all_goals rcases last with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ |
    ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  all_goals simp_all [ProgramPoint.before,distinct,reverse,orderBound]

/-- Classify one event once; API ordering does not require an 18×18
enumeration for every alternative of completionSW. -/
theorem event_positions (id : Nat) (event : Event SymbolicByte)
    (here : graph.event? id=some event) :
    (event.kind=.threadExit → id=4 ∨ id=8) ∧
    (event.kind=.boundary .kernelEnd → id=9) ∧
    (event.kind=.boundary .kernelStart → id=0) ∧
    (∀ (launch : LaunchId) (address : ByteAddress), event.origin = .observer launch address → 10 ≤ id) ∧
    (∀ (issuer : ThreadId) (instruction agent slot : Nat), event.origin ≠ .asynchronous issuer instruction agent slot) := by
  have bound:=event_bound id event here
  have cases : id=0 ∨ id=1 ∨ id=2 ∨ id=3 ∨ id=4 ∨ id=5 ∨ id=6 ∨ id=7 ∨ id=8 ∨ id=9 ∨ id=10 ∨ id=11 ∨ id=12 ∨ id=13 ∨ id=14 ∨ id=15 ∨ id=16 ∨ id=17 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp only [ExecutionGraph.event?,actual_events,events,threadEvents,
    List.singleton_append,List.cons_append,List.nil_append,List.getElem?_cons_zero,
    List.getElem?_cons_succ] at here
  all_goals cases here
  all_goals simp [observerEvent]

theorem completion_bound (x y : Nat) (h : graph.completionSW x y) : orderBound x y := by
  rcases h with ⟨a,b,p,launch,hx,hy,ha,hak,hb,hbk,hl⟩ |
    ⟨a,b,launch,address,hx,hy,ha,hak,hb,hm⟩ |
    ⟨a,b,p,launch,hx,hy,ha,hak,hb,hbk,hl⟩ |
    ⟨a,b,issuer,instruction,agent,slot,launch,hx,hy,ha,hb,hbk,hl⟩
  · have first:=(event_positions x a hx).1 hak
    have last:=(event_positions y b hy).2.1 hbk
    unfold orderBound
    omega
  · have first:=(event_positions x a hx).2.1 hak
    have last:=(event_positions y b hy).2.2.2.1 launch address hb
    unfold orderBound
    omega
  · have first:=(event_positions x a hx).2.2.1 hak
    have last:=event_bound y b hy
    have lower:=point_bound y p (by
      simp [ExecutionGraph.programPoint,hy,Event.programPoint,EventOrigin.programPoint,hb])
    unfold orderBound
    omega
  · exact False.elim ((event_positions x a hx).2.2.2.2 issuer instruction agent slot ha)

theorem base_bounded :
    Rel.Subset (witness.base observed) orderBound := by
  exact ExecutionGraph.PlainEvents.base_into graph plain no_release
    (fun _ _ h=>h) witness.barriers witness.mbarriers orderBound
    orderBound_transitive (fun {_ _} h=>po_bound _ _ h) (fun {_ _} h=>completion_bound _ _ h)

theorem po_forward (x y : Nat) (h : graph.po x y) : x<y := (po_bound x y h).1

theorem completion_forward (x y : Nat) (h : graph.completionSW x y) : x<y :=
  (completion_bound x y h).1

end PTX.Model.Tests.LoadBufferingExecution
