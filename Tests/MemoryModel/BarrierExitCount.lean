import Common.PTX.MemoryModel.Protocols.Barrier

namespace PTX.Model.Tests.BarrierExitCount
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

/-- Protocol regression only:one live participant in a32-thread CTA reaches
an unaligned explicit full-count sync;the other31threads have exited.
This fixture does not claim a complete Consistent interpreter execution. -/
def geometry : LaunchGeometry := ⟨⟨0,0⟩,⟨1,1,1⟩,⟨32,1,1⟩,⟨1,1,1⟩⟩
def coord (t : Fin 32) : ThreadCoord geometry :=
  ⟨⟨⟨0,by decide⟩,⟨0,by decide⟩,⟨0,by decide⟩⟩,
   ⟨t,⟨0,by decide⟩,⟨0,by decide⟩⟩⟩
def tid (t : Fin 32) : ThreadId := geometry.threadId (coord t)
def use : BarrierUse := ⟨0,some 32,false⟩
def first : ProgramPoint := ⟨tid 0,1,0,0⟩
def returned : ProgramPoint := ⟨tid 0,1,1,1⟩
def arrival : Event SymbolicByte := ⟨.program first,.barrierArrive use⟩
def returning : Event SymbolicByte := ⟨.program returned,.barrierReturn use⟩
def exiting (t : Fin 32) : Event SymbolicByte := ⟨.program ⟨tid t,2,0,0⟩,.threadExit⟩
def events : List (Event SymbolicByte) := [arrival,returning]++List.ofFn exiting
def graph : ExecutionGraph SymbolicByte :=
  {events:=events,layout:=fun _=>none,initial:=fun _=>.bits 0,
   rf:=fun _ _ _=>False,co:=fun _ _ _=>False,sc:=fun _ _=>False}
def matching : BarrierMatching := ⟨fun _=>0⟩
def participants : List ThreadId := List.ofFn tid

theorem tid_injective : Function.Injective tid := by
  intro a b same
  have coordinates:=geometry.threadId_injective same
  exact congrArg (fun c : ThreadCoord geometry=>c.localThread.x) coordinates

theorem tail_kind (id : Nat) (event : Event SymbolicByte) (afterHead : 2 ≤ id)
    (found : graph.event? id=some event) : event.kind=.threadExit := by
  change events[id]?=some event at found
  have notHead : ¬id<2:=by omega
  have tail : (List.ofFn exiting)[id-2]?=some event := by
    simpa only [events,List.getElem?_append,
      show [arrival,returning].length=2 from rfl,ite_eq_right notHead] using found
  obtain ⟨t,rfl⟩:=List.mem_ofFn.mp (List.mem_iff_getElem?.mpr ⟨id-2,tail⟩)
  rfl

theorem arrival_cases (id : Nat) (point : ProgramPoint) (actual : BarrierUse)
    (found : graph.barrierArrival? id=some (point,actual)) :
    id=0 ∧ point=first ∧ actual=use := by
  by_cases zero : id=0
  · subst id
    have pair : (first,use)=(point,actual):=Option.some.inj found
    exact ⟨rfl,(congrArg Prod.fst pair).symm,(congrArg Prod.snd pair).symm⟩
  by_cases one : id=1
  · subst id;cases found
  obtain ⟨event,here,_,kind⟩:=graph.arrival_info id point actual found
  rw [tail_kind id event (by omega) here] at kind
  cases kind

theorem return_cases (id : Nat) (point : ProgramPoint) (actual : BarrierUse)
    (found : graph.barrierReturn? id=some (point,actual)) :
    id=1 ∧ point=returned ∧ actual=use := by
  by_cases zero : id=0
  · subst id;cases found
  by_cases one : id=1
  · subst id
    have pair : (returned,use)=(point,actual):=Option.some.inj found
    exact ⟨rfl,(congrArg Prod.fst pair).symm,(congrArg Prod.snd pair).symm⟩
  obtain ⟨event,here,_,kind⟩:=graph.return_info id point actual found
  rw [tail_kind id event (by omega) here] at kind
  cases kind

theorem exited_other (t : Fin 32) (different : t≠0) :
    graph.exitedBeforeGeneration matching (tid t) 0 0 := by
  have member : exiting t∈graph.events:=
    List.mem_append_right _ (List.mem_ofFn.mpr ⟨t,rfl⟩)
  obtain ⟨id,found⟩:=List.mem_iff_getElem?.mp member
  refine ⟨⟨id,exiting t,⟨tid t,2,0,0⟩,found,rfl,rfl,rfl⟩,?_⟩
  intro a point actual here owner _
  rcases arrival_cases a point actual here with ⟨rfl,rfl,rfl⟩
  exact False.elim (different (tid_injective owner.symm))

theorem participant_ready (thread : ThreadId) (member : thread∈participants) :
      thread∈geometry.threads ∧ thread.cta=(tid 0).cta ∧
        ((∃ a,graph.arrivalOf matching thread 0 0 a) ∨
          graph.exitedBeforeGeneration matching thread 0 0) := by
  have whole : participants=geometry.threads:=by decide
  obtain ⟨t,rfl⟩:=List.mem_ofFn.mp member
  refine ⟨?_,rfl,?_⟩
  · rw [←whole];exact List.mem_ofFn.mpr ⟨t,rfl⟩
  · by_cases same : t=0
    · subst t;exact Or.inl ⟨0,first,use,rfl,rfl,rfl,rfl⟩
    · exact Or.inr (exited_other t same)

theorem named_participants :
    ∃ threads : List ThreadId,threads.Nodup ∧ threads.length=32 ∧
      ∀ thread∈threads,thread∈geometry.threads ∧ thread.cta=(tid 0).cta ∧
        ((∃ a,graph.arrivalOf matching thread 0 0 a) ∨
          graph.exitedBeforeGeneration matching thread 0 0) := by
  have whole : participants=geometry.threads:=by decide
  refine ⟨participants,?_,by decide,participant_ready⟩
  rw [whole];exact geometry.threads_nodup

/-- The old arrival-only count clause rejects this concrete legal-count
protocol fixture,even without its additional membership/CTA restrictions. -/
theorem arrival_only_count_rejects :
    ¬∃ threads : List ThreadId,threads.Nodup ∧ threads.length=32 ∧
      ∀ thread∈threads,∃ a,graph.arrivalOf matching thread 0 0 a := by
  rintro ⟨threads,distinct,length,actual⟩
  have subset : threads⊆[tid 0] := by
    intro thread member
    obtain ⟨a,point,barrier,here,owner,_,_⟩:=actual thread member
    rcases arrival_cases a point barrier here with ⟨rfl,rfl,rfl⟩
    exact List.mem_singleton.mpr owner.symm
  have bound:=(distinct.subperm subset).length_le
  simp only [List.length_singleton] at bound
  omega

theorem full_rules_with_exit_credit : graph.FullCTABarrierRules geometry matching := by
  constructor
  · intro a point actual here
    rcases arrival_cases a point actual here with ⟨rfl,rfl,rfl⟩
    decide
  · intro ret point actual here
    rcases return_cases ret point actual here with ⟨rfl,rfl,rfl⟩
    refine ⟨0,⟨first,use,rfl,rfl,rfl,rfl⟩,?_⟩
    exact ⟨first,returned,rfl,rfl,rfl,Or.inr ⟨rfl,by decide⟩⟩
  · intro a b p q ua ub ha hb _ _ _
    rcases arrival_cases a p ua ha with ⟨rfl,rfl,rfl⟩
    rcases arrival_cases b q ub hb with ⟨rfl,rfl,rfl⟩
    rfl
  · intro a b p q ua ub ha hb _ _ ordered
    rcases arrival_cases a p ua ha with ⟨rfl,rfl,rfl⟩
    rcases arrival_cases b q ub hb with ⟨rfl,rfl,rfl⟩
    exact False.elim (graph.po_irreflexive 0 ordered)
  · intro ret point actual here none _
    rcases return_cases ret point actual here with ⟨rfl,rfl,rfl⟩
    cases none
  · intro ret point actual n here count
    rcases return_cases ret point actual here with ⟨rfl,rfl,rfl⟩
    have same : 32=n:=Option.some.inj count
    subst n
    have whole : participants=geometry.threads:=by decide
    refine ⟨participants,?_,by decide,participant_ready,?_,?_⟩
    · rw [whole];exact geometry.threads_nodup
    · intro a ap au found _ _ _
      rcases arrival_cases a ap au found with ⟨rfl,rfl,rfl⟩
      exact ⟨rfl,List.mem_ofFn.mpr ⟨0,rfl⟩⟩
    · intro thread launched _ _
      exact (participant_ready thread (by rw [whole];exact launched)).2.2
  · intro ret point actual here
    rcases return_cases ret point actual here with ⟨rfl,rfl,rfl⟩
    exact ⟨rfl,rfl,0,rfl,rfl⟩

theorem real_count_is_valid : use.validCount := by
  change 0<32 ∧ 32%32=0
  decide

#print axioms exited_other
#print axioms named_participants
#print axioms arrival_only_count_rejects
#print axioms full_rules_with_exit_credit
end PTX.Model.Tests.BarrierExitCount
