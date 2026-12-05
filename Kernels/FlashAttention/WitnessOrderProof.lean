import Kernels.FlashAttention.WitnessReadProof
namespace FlashAttention.Witness
open PTX.Model
open FlashAttention.Outer
def sameThreadIncreasing (x y : Event SymbolicByte) : Prop :=
  ∀ first last,x.programPoint=some first → y.programPoint=some last →
    first.thread=last.thread → first.instruction<last.instruction

theorem history_event_range (p : Params) (thread : ThreadCoord (geometry p))
    (base : Nat) (history : List Dot.IterationData) (event : Event SymbolicByte)
    (hmem : event∈Dot.historyEvents p thread base history) :
    ∃ (point : Nat) (access : MemoryAccess SymbolicByte),
      event=Dot.inputEvent p thread point access ∧ base+2≤point ∧ point<base+9*history.length := by
  induction history with
  | nil=>simp [Dot.historyEvents] at hmem
  | cons data earlier ih=>
    simp only [Dot.historyEvents,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hmem
    rcases hmem with previous | rfl | rfl
    · obtain ⟨point,access,he,hl,hu⟩:=ih previous
      exact ⟨point,access,he,hl,by simp only [List.length_cons];omega⟩
    · exact ⟨base+9*earlier.length+2,data.readA,rfl,by omega,by simp only [List.length_cons];omega⟩
    · exact ⟨base+9*earlier.length+3,data.readB,rfl,by omega,by simp only [List.length_cons];omega⟩

theorem history_events_increasing (p : Params) (thread : ThreadCoord (geometry p))
    (base : Nat) (history : List Dot.IterationData) :
    (Dot.historyEvents p thread base history).Pairwise sameThreadIncreasing := by
  induction history with
  | nil=>simp [Dot.historyEvents]
  | cons data earlier ih=>
    apply List.pairwise_append.mpr
    refine ⟨ih,?_,?_⟩
    · simp [sameThreadIncreasing,Dot.inputEvent,Event.programPoint,EventOrigin.programPoint]
    · intro x hx y hy first last hfirst hlast heq
      obtain ⟨point,access,rfl,hl,hu⟩:=history_event_range p thread base earlier x hx
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
      rcases hy with rfl | rfl <;> cases hfirst <;> cases hlast <;> dsimp only at ⊢ <;> omega


theorem event_case_program_owner (p : Params) (initial : InitialMemory)
    (q : Matrix p.m.toNat p.d.toNat) (k v : Matrix p.n.toNat p.d.toNat) (alpha : ℝ)
    (pre : Pre p initial q k v alpha) (thread : ThreadCoord (geometry p))
    (event : Event SymbolicByte) (classification : EventCase p initial q k v alpha pre thread event)
    (point : ProgramPoint) (hp : event.programPoint=some point) :
    point.thread=(geometry p).threadId thread ∧ point.slot=0 ∧ point.phase=0 := by
  cases classification <;> cases hp <;> exact ⟨rfl,rfl,rfl⟩

theorem parameter_event_range (p : Params) (alpha : ℝ) (thread : ThreadCoord (geometry p))
    (count : Nat) (bound : count≤8) (event : Event SymbolicByte)
    (member : event∈(parameterPrefix p thread (parameterArguments p alpha) count).events)
    (point : ProgramPoint) (hp : event.programPoint=some point) : point.instruction≤count := by
  rcases parameter_event_cases p alpha thread count bound event member with rfl|⟨slot,prior,rfl⟩
  · cases hp
    exact Nat.zero_le count
  · cases hp
    change slot.val+1≤count
    omega

theorem parameter_events_increasing (p : Params) (alpha : ℝ) (thread : ThreadCoord (geometry p)) :
    ∀ count,count≤8 →
      ((parameterPrefix p thread (parameterArguments p alpha) count).events).Pairwise sameThreadIncreasing := by
  intro count bound
  induction count with
  | zero=>simp [parameterPrefix,MachineState.initial]
  | succ count ih=>
    have less : count<8:=by omega
    let slot : ParameterSlot:=⟨count,less⟩
    have clock : (parameterPrefix p thread (parameterArguments p alpha) count).instruction=count+1 :=
      (parameter_prefix_frame p thread (parameterArguments p alpha) count (by omega)).2.2.2
    have events : (parameterPrefix p thread (parameterArguments p alpha) (count+1)).events=
        (parameterPrefix p thread (parameterArguments p alpha) count).events++[parameterEvent p alpha thread slot] := by
      simp only [parameterPrefix,less,reduceDIte,parameterResult,MachineState.write,MachineState.advance,
        MachineState.emitMemory,clock,parameterEvent,slot]
    rw [events]
    apply List.pairwise_append.mpr
    refine ⟨ih (by omega),by simp,?_⟩
    intro x hx y hy first last hfirst hlast heq
    have oldBound:=parameter_event_range p alpha thread count (by omega) x hx first hfirst
    have equal:=List.mem_singleton.mp hy
    subst y
    cases hlast
    change first.instruction<count+1
    omega

#print axioms event_case_program_owner
#print axioms parameter_event_range
#print axioms parameter_events_increasing

theorem iteration_event_range (p : Params) (initial : InitialMemory)
    (q : Matrix p.m.toNat p.d.toNat) (k v : Matrix p.n.toNat p.d.toNat) (alpha : ℝ)
    (pre : Pre p initial q k v alpha) (thread : ThreadCoord (geometry p))
    (hr : row p thread<p.m.toNat) (hc : col p thread<p.d.toNat)
    (key : Fin p.n.toNat) (instruction : Nat) (event : Event SymbolicByte)
    (member : event∈iterationEvents p initial q k v alpha pre thread hr hc key instruction) :
    ∃ (point : Nat) (access : MemoryAccess SymbolicByte),
      event=Dot.inputEvent p thread point access ∧ instruction+8≤point ∧ point < instruction+10+9*p.d.toNat := by
  simp only [iterationEvents,dotEvents] at member
  rcases List.mem_append.mp member with dot|value
  · obtain ⟨point,access,equal,lower,upper⟩:=
      history_event_range p thread (instruction+6)
        (dotHistory p initial q k v alpha pre ⟨row p thread,hr⟩ key p.d.toNat) event dot
    have length:=dot_history_length p initial q k v alpha pre ⟨row p thread,hr⟩ key p.d.toNat (by omega)
    exact ⟨point,access,equal,by omega,by omega⟩
  · simp only [List.mem_singleton] at value
    exact ⟨_,_,value,by omega,by omega⟩

theorem iteration_events_increasing (p : Params) (initial : InitialMemory)
    (q : Matrix p.m.toNat p.d.toNat) (k v : Matrix p.n.toNat p.d.toNat) (alpha : ℝ)
    (pre : Pre p initial q k v alpha) (thread : ThreadCoord (geometry p))
    (hr : row p thread<p.m.toNat) (hc : col p thread<p.d.toNat)
    (key : Fin p.n.toNat) (instruction : Nat) :
    (iterationEvents p initial q k v alpha pre thread hr hc key instruction).Pairwise sameThreadIncreasing := by
  unfold iterationEvents dotEvents
  apply List.pairwise_append.mpr
  refine ⟨history_events_increasing p thread (instruction+6) _,by simp,?_⟩
  intro x hx y hy first last hfirst hlast heq
  obtain ⟨point,access,rfl,lower,upper⟩:=
    history_event_range p thread (instruction+6)
      (dotHistory p initial q k v alpha pre ⟨row p thread,hr⟩ key p.d.toNat) x hx
  have equal:=List.mem_singleton.mp hy
  subst y
  cases hfirst
  cases hlast
  dsimp only at ⊢
  have length:=dot_history_length p initial q k v alpha pre ⟨row p thread,hr⟩ key p.d.toNat (by omega)
  omega

theorem iteration_steps_lower (p : Params) (count : Nat) : 19+9*p.d.toNat≤ iterationSteps p count := by
  unfold iterationSteps Online.updateSteps
  split <;> omega

theorem loop_time_lower (p : Params) (count : Nat) : 35≤loopTime p count := by
  induction count with
  | zero=>rfl
  | succ count ih=>
    change 35≤loopTime p count+iterationSteps p count
    omega

theorem outer_event_range (p : Params) (initial : InitialMemory)
    (q : Matrix p.m.toNat p.d.toNat) (k v : Matrix p.n.toNat p.d.toNat) (alpha : ℝ)
    (pre : Pre p initial q k v alpha) (thread : ThreadCoord (geometry p))
    (hr : row p thread<p.m.toNat) (hc : col p thread<p.d.toNat) :
    ∀ count,count≤p.n.toNat → ∀ event,
      event∈outerEvents p initial q k v alpha pre thread hr hc count →
      ∃ (point : Nat) (access : MemoryAccess SymbolicByte),
        event=Dot.inputEvent p thread point access ∧ 9≤point ∧ point<loopTime p count := by
  intro count bound
  induction count with
  | zero=>
    intro event member
    simp [outerEvents] at member
  | succ count ih=>
    intro event member
    have less : count<p.n.toNat:=by omega
    simp only [outerEvents,less,reduceDIte] at member
    rcases List.mem_append.mp member with old|fresh
    · obtain ⟨point,access,equal,lower,upper⟩:=ih (by omega) event old
      refine ⟨point,access,equal,lower,?_⟩
      change point<loopTime p count+iterationSteps p count
      omega
    · obtain ⟨point,access,equal,lower,upper⟩:=
        iteration_event_range p initial q k v alpha pre thread hr hc ⟨count,less⟩
          (loopTime p count+1) event fresh
      have timeLower:=loop_time_lower p count
      have stepsLower:=iteration_steps_lower p count
      refine ⟨point,access,equal,by omega,?_⟩
      change point<loopTime p count+iterationSteps p count
      omega

theorem outer_events_increasing (p : Params) (initial : InitialMemory)
    (q : Matrix p.m.toNat p.d.toNat) (k v : Matrix p.n.toNat p.d.toNat) (alpha : ℝ)
    (pre : Pre p initial q k v alpha) (thread : ThreadCoord (geometry p))
    (hr : row p thread<p.m.toNat) (hc : col p thread<p.d.toNat) :
    ∀ count,count≤p.n.toNat →
      (outerEvents p initial q k v alpha pre thread hr hc count).Pairwise sameThreadIncreasing := by
  intro count bound
  induction count with
  | zero=>simp [outerEvents]
  | succ count ih=>
    have less : count<p.n.toNat:=by omega
    simp only [outerEvents,less,reduceDIte]
    apply List.pairwise_append.mpr
    refine ⟨ih (by omega),iteration_events_increasing p initial q k v alpha pre thread hr hc ⟨count,less⟩ _,?_⟩
    intro x hx y hy first last hfirst hlast heq
    obtain ⟨firstClock,firstAccess,rfl,firstLower,firstUpper⟩:=
      outer_event_range p initial q k v alpha pre thread hr hc count (by omega) x hx
    obtain ⟨lastClock,lastAccess,rfl,lastLower,lastUpper⟩:=
      iteration_event_range p initial q k v alpha pre thread hr hc ⟨count,less⟩
        (loopTime p count+1) y hy
    cases hfirst
    cases hlast
    dsimp only at ⊢
    omega

#print axioms iteration_event_range
#print axioms iteration_events_increasing
#print axioms iteration_steps_lower
#print axioms loop_time_lower
#print axioms outer_event_range
#print axioms outer_events_increasing


theorem parameter_exit_events_increasing (p : Params) (alpha : ℝ) (thread : ThreadCoord (geometry p))
    (instruction : Nat) (lower : 9≤ instruction) :
    ((parameterPrefix p thread (parameterArguments p alpha) 8).events++[exitEvent p thread instruction]).Pairwise
      sameThreadIncreasing := by
  apply List.pairwise_append.mpr
  refine ⟨parameter_events_increasing p alpha thread 8 (by omega),by simp,?_⟩
  intro x hx y hy first last hfirst hlast heq
  have bound:=parameter_event_range p alpha thread 8 (by omega) x hx first hfirst
  have equal:=List.mem_singleton.mp hy
  subst y
  cases hlast
  change first.instruction < instruction
  omega

theorem active_events_increasing (p : Params) (initial : InitialMemory)
    (q : Matrix p.m.toNat p.d.toNat) (k v : Matrix p.n.toNat p.d.toNat) (alpha : ℝ)
    (pre : Pre p initial q k v alpha) (thread : ThreadCoord (geometry p))
    (hr : row p thread<p.m.toNat) (hc : col p thread<p.d.toNat) :
    (activeEvents p initial q k v alpha pre thread hr hc).Pairwise sameThreadIncreasing := by
  unfold activeEvents
  apply List.pairwise_append.mpr
  refine ⟨?_,?_,?_⟩
  · apply List.pairwise_append.mpr
    refine ⟨parameter_events_increasing p alpha thread 8 (by omega),
      outer_events_increasing p initial q k v alpha pre thread hr hc p.n.toNat (by omega),?_⟩
    intro x hx y hy first last hfirst hlast heq
    have firstBound:=parameter_event_range p alpha thread 8 (by omega) x hx first hfirst
    obtain ⟨point,access,rfl,lower,upper⟩:=outer_event_range p initial q k v alpha pre thread hr hc
      p.n.toNat (by omega) y hy
    cases hlast
    change first.instruction<point
    omega
  · simp [sameThreadIncreasing,outputEvent,exitEvent,Event.programPoint,EventOrigin.programPoint]
  · intro x hx y hy first last hfirst hlast heq
    rcases List.mem_append.mp hx with params|outer
    · have bound:=parameter_event_range p alpha thread 8 (by omega) x params first hfirst
      have timeLower:=loop_time_lower p p.n.toNat
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
      rcases hy with rfl|rfl <;> cases hlast <;> dsimp only at ⊢ <;> omega
    · obtain ⟨point,access,rfl,lower,upper⟩:=outer_event_range p initial q k v alpha pre thread hr hc
        p.n.toNat (by omega) x outer
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
      rcases hy with rfl|rfl <;> cases hfirst <;> cases hlast <;> dsimp only at ⊢ <;> omega

theorem execution_thread_increasing (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (q : Matrix p.m.toNat p.d.toNat) (k v : Matrix p.n.toNat p.d.toNat) (alpha : ℝ)
    (pre : Pre p initial q k v alpha) (thread : ThreadCoord (geometry p)) :
    ((execution p profile initial q k v alpha).threadEvents thread).Pairwise sameThreadIncreasing := by
  rcases execution_thread_trace p profile initial q k v alpha pre thread with rowOut|colOut|⟨hr,hc,active⟩
  · rw [rowOut]
    exact parameter_exit_events_increasing p alpha thread 19 (by omega)
  · rw [colOut]
    exact parameter_exit_events_increasing p alpha thread 21 (by omega)
  · rw [active]
    exact active_events_increasing p initial q k v alpha pre thread hr hc

theorem raw_events_increasing (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (q : Matrix p.m.toNat p.d.toNat) (k v : Matrix p.n.toNat p.d.toNat) (alpha : ℝ)
    (pre : Pre p initial q k v alpha) :
    (execution p profile initial q k v alpha).events.Pairwise sameThreadIncreasing := by
  change ((geometry p).threadCoords.flatMap
    (execution p profile initial q k v alpha).threadEvents).Pairwise sameThreadIncreasing
  apply List.pairwise_flatMap.mpr
  constructor
  · intro thread member
    exact execution_thread_increasing p profile initial q k v alpha pre thread
  · apply List.Pairwise.imp _ (geometry p).threadCoords_nodup
    intro first last distinct x hx y hy firstPoint lastPoint hfirst hlast equal
    have firstClass:=execution_event_classified p profile initial q k v alpha pre first x hx
    have lastClass:=execution_event_classified p profile initial q k v alpha pre last y hy
    have firstOwner:=(event_case_program_owner p initial q k v alpha pre first x firstClass firstPoint hfirst).1
    have lastOwner:=(event_case_program_owner p initial q k v alpha pre last y lastClass lastPoint hlast).1
    exact False.elim (distinct ((geometry p).threadId_injective
      (firstOwner.symm.trans (equal.trans lastOwner))))

#print axioms parameter_exit_events_increasing
#print axioms active_events_increasing
#print axioms execution_thread_increasing
#print axioms raw_events_increasing

theorem observed_events_increasing (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (q : Matrix p.m.toNat p.d.toNat) (k v : Matrix p.n.toNat p.d.toNat) (alpha : ℝ)
    (pre : Pre p initial q k v alpha) :
    (observed p profile initial q k v alpha pre).events.Pairwise sameThreadIncreasing := by
  let e:=observed p profile initial q k v alpha pre
  have hobs : e.observerEvents.Pairwise sameThreadIncreasing := by
    unfold ObservedExecution.observerEvents
    rw [List.pairwise_map]
    apply List.pairwise_of_forall
    intro a b first last hfirst hlast heq
    cases hfirst
  have hobsnone (event : Event SymbolicByte) (he : event ∈ e.observerEvents) : event.programPoint=none := by
    obtain ⟨site,hs,rfl⟩:=List.mem_map.mp he
    rfl
  change e.events.Pairwise sameThreadIncreasing
  unfold ObservedExecution.events
  apply List.pairwise_append.mpr
  refine ⟨?_,hobs,?_⟩
  · apply List.pairwise_append.mpr
    refine ⟨?_,by simp,?_⟩
    · apply List.pairwise_append.mpr
      refine ⟨by simp,raw_events_increasing p profile initial q k v alpha pre,?_⟩
      intro x hx y hy a b hxa hyb heq
      have hxeq:=List.mem_singleton.mp hx
      subst x
      cases hxa
    · intro x hx y hy a b hxa hyb heq
      have hyeq:=List.mem_singleton.mp hy
      subst y
      cases hyb
  · intro x hx y hy a b hxa hyb heq
    rw [hobsnone y hy] at hyb
    cases hyb
#print axioms raw_events_increasing
#print axioms observed_events_increasing


theorem program_points_unique (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (q : Matrix p.m.toNat p.d.toNat) (k v : Matrix p.n.toNat p.d.toNat) (alpha : ℝ)
    (pre : Pre p initial q k v alpha)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat) :
    ((observed p profile initial q k v alpha pre).toGraph rf co sc).uniqueProgramPoints := by
  apply ExecutionGraph.uniqueProgramPoints_of_filterMap_nodup
  apply List.pairwise_filterMap.mpr
  apply List.Pairwise.imp _ (observed_events_increasing p profile initial q k v alpha pre)
  intro x y hxy first hfirst last hlast heq
  subst last
  have hbad:=hxy first first hfirst hlast rfl
  omega

theorem po_forward (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (q : Matrix p.m.toNat p.d.toNat) (k v : Matrix p.n.toNat p.d.toNat) (alpha : ℝ)
    (pre : Pre p initial q k v alpha)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (x y : Nat) (h : ((observed p profile initial q k v alpha pre).toGraph rf co sc).po x y) :
    x<y := by
  let g:=(observed p profile initial q k v alpha pre).toGraph rf co sc
  obtain ⟨first,last,hfirst,hlast,hbefore⟩:=h
  change g.programPoint x=some first at hfirst
  change g.programPoint y=some last at hlast
  have hne : x≠y := by
    intro heq;subst y
    exact first.before_irreflexive (by
      have hp : first=last:=Option.some.inj (hfirst.symm.trans hlast)
      simpa only [hp] using hbefore)
  by_contra hnot
  have hrev : y<x:=by omega
  cases hx : g.event? x with
  | none=>simp [ExecutionGraph.programPoint,hx] at hfirst
  | some ex=>
    cases hy : g.event? y with
    | none=>simp [ExecutionGraph.programPoint,hy] at hlast
    | some ey=>
      simp only [ExecutionGraph.programPoint,hx,Option.bind_some] at hfirst
      simp only [ExecutionGraph.programPoint,hy,Option.bind_some] at hlast
      obtain ⟨hxb,hxval⟩:=List.getElem?_eq_some_iff.mp hx
      obtain ⟨hyb,hyval⟩:=List.getElem?_eq_some_iff.mp hy
      have hpair:=(observed_events_increasing p profile initial q k v alpha pre).rel_getElem_of_lt hyb hxb hrev
      rw [hyval,hxval] at hpair
      have hbad:=hpair last first hlast hfirst hbefore.1.symm
      have hb:=hbefore.2
      omega
#print axioms program_points_unique
#print axioms po_forward


end FlashAttention.Witness
