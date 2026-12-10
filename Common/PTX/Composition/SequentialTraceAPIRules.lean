import Common.PTX.Composition.SequentialTraceRules

namespace PTX.Model.SequentialTrace
set_option maxRecDepth 65536
set_option maxHeartbeats 12000000
variable {stages : List SequentialStage} {initial final : InitialMemory}
variable {nextIncoming tailIncoming : InitialMemory}

/-- The stage tag of a queried event identifies exactly the original
observed launch, not an independently supplied context. -/
theorem locate_snapshot (trace : SequentialTrace stages initial final)
    (id : Nat) (located : SequentialLocatedEvent) (found : trace.locate id=some located) :
    trace.snapshots[located.stage]?=some located.snapshot := by
  induction trace generalizing id located with
  | nil memory=>simp [locate,locations] at found
  | @cons stage rest incoming outgoing head nextIncoming tail ih=>
    by_cases inHead : id < head.events.length
    · have actual:=locate_head head tail ⟨id,inHead⟩
      have same:=Option.some.inj (found.symm.trans actual)
      subst located
      rfl
    · have splitId : id=head.events.length+(id-head.events.length) := by omega
      rw [splitId,locate_tail] at found
      cases next : tail.locate (id-head.events.length) with
      | none=>simp [next] at found
      | some source=>
        simp only [next,Option.map_some,Option.some.injEq] at found
        subst located
        simpa only [snapshots,SequentialLocatedEvent.afterStage,
          List.getElem?_cons_succ] using ih _ _ next

theorem snapshots_length (trace : SequentialTrace stages initial final) :
    trace.snapshots.length=stages.length := by
  have lengths:=congrArg List.length (snapshots_launches trace)
  simpa only [List.length_map] using lengths

theorem locate_stage_bound (trace : SequentialTrace stages initial final)
    (id : Nat) (located : SequentialLocatedEvent) (found : trace.locate id=some located) :
    located.stage < stages.length := by
  have source:=locate_snapshot trace id located found
  obtain ⟨bound,_⟩:=List.getElem?_eq_some_iff.mp source
  simpa only [snapshots_length] using bound

/-- A one-launch trace has no inter-launch API edge. -/
theorem singleton_no_apiSW {stage : SequentialStage}
    (trace : SequentialTrace [stage] initial final) (first last : Nat) :
    ¬trace.apiSW first last := by
  rintro ⟨left,right,hl,hr,adjacent,_⟩
  have leftBound:=locate_stage_bound trace first left hl
  have rightBound:=locate_stage_bound trace last right hr
  simp only [List.length_singleton] at leftBound rightBound
  omega

theorem observed_start {kernel : KernelLaunch} (observed : ObservedExecution kernel) :
    observed.events[0]?=some ⟨.boundary kernel.geometry.launch,.boundary .kernelStart⟩ := by
  simp [ObservedExecution.events]

theorem observed_finish {kernel : KernelLaunch} (observed : ObservedExecution kernel) :
    observed.events[1+observed.execution.events.length]?=
      some ⟨.boundary kernel.geometry.launch,.boundary .kernelEnd⟩ := by
  rw [Nat.add_comm 1 observed.execution.events.length]
  simp [ObservedExecution.events,List.getElem?_append]

/-- Actual adjacent complete launches generate the exact end/start API
edge. No thread schedule or descriptor freshness assumption is added. -/
theorem completed_adjacent_apiSW {first second : SequentialStage} {rest : List SequentialStage}
    (head : ObservedExecution (first.launch initial))
    (next : ObservedExecution (second.launch nextIncoming))
    (tail : SequentialTrace rest tailIncoming final)
    (completed : head.execution.Complete)
    (device : first.geometry.launch.device=second.geometry.launch.device) :
    (cons head (cons next tail)).apiSW
      (1+head.execution.events.length) head.events.length := by
  obtain ⟨endBound,endValue⟩:=List.getElem?_eq_some_iff.mp (observed_finish head)
  obtain ⟨startBound,startValue⟩:=List.getElem?_eq_some_iff.mp (observed_start next)
  let ending : SequentialLocatedEvent:=
    ⟨0,⟨first.launch initial,head⟩,⟨1+head.execution.events.length,endBound⟩⟩
  let starting : SequentialLocatedEvent:=⟨0,⟨second.launch nextIncoming,next⟩,⟨0,startBound⟩⟩
  have firstFound : (cons head (cons next tail)).locate (1+head.execution.events.length)=
      some ending := locate_head (initial:=initial) (stage:=first) head (cons next tail) ⟨1+head.execution.events.length,endBound⟩
  have secondFound : (cons head (cons next tail)).locate head.events.length=
      some starting.afterStage := by
    change (cons head (cons next tail)).locate (head.events.length+0)=
      some starting.afterStage
    rw [locate_tail (initial:=initial) (stage:=first) head (cons next tail) 0]
    rw [locate_head (initial:=nextIncoming) (stage:=second) next tail ⟨0,startBound⟩]
    rfl

  have endEvent : ending.event=
      ⟨.boundary first.geometry.launch,.boundary .kernelEnd⟩ := endValue
  have startEvent : starting.event=
      ⟨.boundary second.geometry.launch,.boundary .kernelStart⟩ := startValue
  refine ⟨ending,starting.afterStage,firstFound,secondFound,rfl,completed,device,?_,?_,?_,?_⟩
  · exact congrArg Event.origin endEvent
  · exact congrArg Event.kind endEvent
  · exact congrArg Event.origin startEvent
  · exact congrArg Event.kind startEvent

/-- Every actual synthetic output site is on its completed stage's cut.
The right endpoint is the actual successor start,not an invented host event. -/
theorem completed_observer_output_cut {first second : SequentialStage} {rest : List SequentialStage}
    (head : ObservedExecution (first.launch initial))
    (next : ObservedExecution (second.launch nextIncoming))
    (tail : SequentialTrace rest tailIncoming final)
    (completed : head.execution.Complete)
    (device : first.geometry.launch.device=second.geometry.launch.device)
    (site : GlobalObservationSite) (member : site∈head.domain.sites) :
    ∃ read,(cons head (cons next tail)).outputCutSW read head.events.length := by
  have observerMember : observerEvent first.geometry.launch site (head.observed site.physical)∈head.observerEvents :=
    List.mem_map.mpr ⟨site,member,rfl⟩
  have actualMember : observerEvent first.geometry.launch site (head.observed site.physical)∈head.events :=
    List.mem_append_right _ observerMember
  obtain ⟨read,foundRead⟩:=List.mem_iff_getElem?.mp actualMember
  obtain ⟨readBound,readValue⟩:=List.getElem?_eq_some_iff.mp foundRead
  obtain ⟨startBound,startValue⟩:=List.getElem?_eq_some_iff.mp (observed_start next)
  let reading : SequentialLocatedEvent:=⟨0,⟨first.launch initial,head⟩,⟨read,readBound⟩⟩
  let starting : SequentialLocatedEvent:=⟨0,⟨second.launch nextIncoming,next⟩,⟨0,startBound⟩⟩
  have firstFound : (cons head (cons next tail)).locate read=some reading :=
    locate_head (initial:=initial) (stage:=first) head (cons next tail) ⟨read,readBound⟩
  have secondFound : (cons head (cons next tail)).locate head.events.length=some starting.afterStage := by
    change (cons head (cons next tail)).locate (head.events.length+0)=some starting.afterStage
    rw [locate_tail (initial:=initial) (stage:=first) head (cons next tail) 0,
      locate_head (initial:=nextIncoming) (stage:=second) next tail ⟨0,startBound⟩]
    rfl
  have readEvent : reading.event=observerEvent first.geometry.launch site (head.observed site.physical) := readValue
  have startEvent : starting.event=⟨.boundary second.geometry.launch,.boundary .kernelStart⟩ := startValue
  refine ⟨read,reading,starting.afterStage,site.address,firstFound,secondFound,rfl,completed,device,?_,?_,?_,?_⟩
  · exact congrArg Event.origin readEvent
  · rw [readEvent];exact ⟨_,rfl⟩
  · exact congrArg Event.origin startEvent
  · exact congrArg Event.kind startEvent

theorem singleton_no_output_cut {stage : SequentialStage}
    (trace : SequentialTrace [stage] initial final) (first last : Nat) :
    ¬trace.outputCutSW first last := by
  rintro ⟨left,right,address,hl,hr,adjacent,_⟩
  have leftBound:=locate_stage_bound trace first left hl
  have rightBound:=locate_stage_bound trace last right hr
  simp only [List.length_singleton] at leftBound rightBound
  omega

theorem initialImage_cons {stage : SequentialStage} {rest : List SequentialStage}
    (head : ObservedExecution (stage.launch initial))
    (tail : SequentialTrace rest nextIncoming final) :
    (cons head tail).initialImage=(stage.launch initial).initial := rfl

theorem initialImage_global {stage : SequentialStage} {rest : List SequentialStage}
    (head : ObservedExecution (stage.launch initial))
    (tail : SequentialTrace rest nextIncoming final)
    (device : Nat) (offset : BitVec 64) (byte : PhysicalByte)
    (resolved : stage.memory.layout ⟨.global device,offset⟩=some byte)
    (notParameter : ¬stage.entryParameterByte byte) :
    (cons head tail).initialImage byte=initial byte := by
  rw [initialImage_cons]
  exact stage.input_global initial device offset byte resolved notParameter

theorem initialImage_parameter {stage : SequentialStage} {rest : List SequentialStage}
    (head : ObservedExecution (stage.launch initial))
    (tail : SequentialTrace rest nextIncoming final)
    (byte : PhysicalByte) (parameter : stage.entryParameterByte byte) :
    (cons head tail).initialImage byte=stage.privateInitial byte := by
  rw [initialImage_cons]
  exact stage.input_parameter initial byte parameter

#print axioms locate_snapshot
#print axioms locate_stage_bound
#print axioms singleton_no_apiSW
#print axioms completed_adjacent_apiSW
#print axioms completed_observer_output_cut
#print axioms singleton_no_output_cut
end PTX.Model.SequentialTrace
