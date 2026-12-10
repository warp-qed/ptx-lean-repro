import Common.PTX.Composition.SequentialTrace

namespace PTX.Model

/-- Actual direct handoffs of the fixed-layout contract history imply the
terminal boundary condition of the unified raw context. No additional Pre,
termination,Oracle or output-correctness assumption is introduced. -/
theorem SequentialTrace.terminalAligned_of_directHandoffs
    {stages : List SequentialStage} {initial final : InitialMemory}
    (trace : SequentialTrace stages initial final) (h : trace.DirectHandoffs) :
    trace.TerminalAligned := by
  revert h
  induction trace with
  | nil memory=>intro _;trivial
  | cons head tail ih=>
    intro handoffs
    exact ⟨fun _=>handoffs.1,ih handoffs.2⟩

theorem SequentialHistory.toTrace_terminalAligned
    {stages : List SequentialStage} {initial final : InitialMemory}
    (history : SequentialHistory stages initial final) : history.toTrace.TerminalAligned :=
  history.toTrace.terminalAligned_of_directHandoffs history.toTrace_directHandoffs

theorem SequentialExecution.trace_terminalAligned
    {stages : List SequentialStage} {initial final : InitialMemory}
    (execution : SequentialExecution stages initial final) : execution.trace.TerminalAligned :=
  execution.history.toTrace_terminalAligned

/-- Every actual snapshot retains its own stage's static program,geometry
and memory environment. No independent launch/layout callback is supplied. -/
theorem SequentialTrace.snapshot_stage_data
    {stages : List SequentialStage} {initial final : InitialMemory}
    (trace : SequentialTrace stages initial final) (snapshot : SequentialSnapshot)
    (member : snapshot∈trace.snapshots) :
    ∃ stage∈stages,snapshot.kernel.program=stage.program ∧
      snapshot.kernel.geometry=stage.geometry ∧ snapshot.kernel.memory=stage.memory := by
  induction trace generalizing snapshot with
  | nil memory=>simp [SequentialTrace.snapshots] at member
  | @cons stage rest incoming outgoing head nextIncoming tail ih=>
    change snapshot∈⟨stage.launch incoming,head⟩::tail.snapshots at member
    rcases List.mem_cons.mp member with same | inside
    · subst snapshot
      exact ⟨stage,by simp,rfl,rfl,rfl⟩
    · obtain ⟨other,belongs,program,geometry,memory⟩:=ih snapshot inside
      exact ⟨other,List.mem_cons_of_mem stage belongs,program,geometry,memory⟩

theorem SequentialTrace.first_global_input
    {stages : List SequentialStage} {initial final : InitialMemory}
    (trace : SequentialTrace stages initial final) (snapshot : SequentialSnapshot)
    (found : trace.snapshots[0]?=some snapshot)
    (device : Nat) (offset : BitVec 64) (byte : PhysicalByte)
    (mapped : snapshot.kernel.memory.layout ⟨.global device,offset⟩=some byte)
    (notParameter : ¬snapshot.kernel.entryParameterByte byte) :
    snapshot.kernel.initial byte=initial byte := by
  cases trace with
  | nil memory=>simp [SequentialTrace.snapshots] at found
  | @cons stage rest incoming outgoing head nextIncoming tail=>
    simp only [SequentialTrace.snapshots,List.getElem?_cons_zero,Option.some.injEq] at found
    subst snapshot
    exact stage.input_global initial device offset byte mapped notParameter

/-- Direct handoff fixes actual successor input,while launch-private entry
bytes remain fresh. Only actual global allocation/parameter facts are used. -/
theorem SequentialTrace.adjacent_global_input
    {stages : List SequentialStage} {initial final : InitialMemory}
    (trace : SequentialTrace stages initial final) (index : Nat)
    (before after : SequentialSnapshot)
    (beforeFound : trace.snapshots[index]?=some before)
    (afterFound : trace.snapshots[index+1]?=some after)
    (device : Nat) (offset : BitVec 64) (byte : PhysicalByte)
    (beforeMapped : before.kernel.memory.layout ⟨.global device,offset⟩=some byte)
    (afterMapped : after.kernel.memory.layout ⟨.global device,offset⟩=some byte)
    (notParameter : ¬after.kernel.entryParameterByte byte)
    (handoffs : trace.DirectHandoffs) :
    after.kernel.initial byte=before.observed.observed byte := by
  induction trace generalizing index before after with
  | nil memory=>simp [SequentialTrace.snapshots] at beforeFound
  | @cons stage rest incoming outgoing head nextIncoming tail ih=>
    cases index with
    | zero=>
      simp only [SequentialTrace.snapshots,List.getElem?_cons_zero,Option.some.injEq] at beforeFound
      subst before
      cases tail with
      | nil memory=>simp [SequentialTrace.snapshots] at afterFound
      | @cons nextStage nextRest nextRaw finalRaw next afterRaw remainder=>
        simp only [SequentialTrace.snapshots,List.getElem?_cons_succ,
          List.getElem?_cons_zero,Option.some.injEq] at afterFound
        subst after
        calc
          (nextStage.launch nextIncoming).initial byte=nextIncoming byte :=
            nextStage.input_global nextIncoming device offset byte afterMapped notParameter
          _=head.observe byte := congrArg (fun image : InitialMemory=>image byte) handoffs.1
          _=head.observed byte := head.observe_allocated device offset byte beforeMapped
    | succ index=>
      have prev : tail.snapshots[index]?=some before := by
        simpa only [SequentialTrace.snapshots,List.getElem?_cons_succ] using beforeFound
      have next : tail.snapshots[index+1]?=some after := by
        simpa only [SequentialTrace.snapshots,List.getElem?_cons_succ] using afterFound
      exact ih index before after prev next beforeMapped afterMapped notParameter handoffs.2

/-- The final actual Observer is the terminal raw image. This follows from
terminal boundary alignment alone,not per-launch consistency or a Post. -/
theorem SequentialTrace.last_observe_of_terminalAligned
    {stages : List SequentialStage} {initial final : InitialMemory}
    (trace : SequentialTrace stages initial final) (index : Nat)
    (snapshot : SequentialSnapshot) (found : trace.snapshots[index]?=some snapshot)
    (lastIndex : trace.snapshots.length=index+1) (aligned : trace.TerminalAligned) :
    snapshot.observed.observe=final := by
  induction trace generalizing index snapshot with
  | nil memory=>simp [SequentialTrace.snapshots] at found
  | @cons stage rest incoming outgoing head nextIncoming tail ih=>
    cases index with
    | zero=>
      simp only [SequentialTrace.snapshots,List.getElem?_cons_zero,Option.some.injEq] at found
      subst snapshot
      cases tail with
      | nil memory=>exact (aligned.1 rfl).symm
      | cons next remainder=>simp [SequentialTrace.snapshots] at lastIndex
    | succ index=>
      have tailFound : tail.snapshots[index]?=some snapshot := by
        simpa only [SequentialTrace.snapshots,List.getElem?_cons_succ] using found
      have tailLast : tail.snapshots.length=index+1 := by
        simpa only [SequentialTrace.snapshots,List.length_cons,Nat.add_right_cancel_iff] using lastIndex
      exact ih index snapshot tailFound tailLast aligned.2

/-- Recover the actual stage,its actual incoming image and its literal
interpreted candidate from a snapshot index. This preserves profile and
initialization as well as static code/layout;no reconstruction callback. -/
theorem SequentialTrace.snapshot_at_stage
    {stages : List SequentialStage} {initial final : InitialMemory}
    (trace : SequentialTrace stages initial final) (index : Nat) (snapshot : SequentialSnapshot)
    (found : trace.snapshots[index]?=some snapshot) :
    ∃ stage,stages[index]?=some stage ∧ ∃ incoming,
      ∃ observed : ObservedExecution (stage.launch incoming),snapshot=⟨stage.launch incoming,observed⟩ := by
  induction trace generalizing index snapshot with
  | nil memory=>simp [SequentialTrace.snapshots] at found
  | @cons stage rest incoming outgoing head nextIncoming tail previous=>
    cases index with
    | zero=>
      simp only [SequentialTrace.snapshots,List.getElem?_cons_zero,Option.some.injEq] at found
      exact ⟨stage,rfl,incoming,head,found.symm⟩
    | succ index=>
      have tailFound : tail.snapshots[index]?=some snapshot := by
        simpa only [SequentialTrace.snapshots,List.getElem?_cons_succ] using found
      obtain ⟨sourceStage,sourceFound,image,observed,same⟩:=previous index snapshot tailFound
      exact ⟨sourceStage,by simpa only [List.getElem?_cons_succ] using sourceFound,image,observed,same⟩

#print axioms SequentialTrace.snapshot_at_stage
#print axioms SequentialTrace.last_observe_of_terminalAligned
#print axioms SequentialTrace.first_global_input
#print axioms SequentialTrace.adjacent_global_input
#print axioms SequentialTrace.snapshot_stage_data
#print axioms SequentialTrace.terminalAligned_of_directHandoffs
#print axioms SequentialHistory.toTrace_terminalAligned
#print axioms SequentialExecution.trace_terminalAligned
end PTX.Model
