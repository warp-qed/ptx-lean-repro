import Common.Proof.Execution.State.UnifiedEventLaunchOriginRules
import Common.Proof.Composition.ProtocolViewCollectives
import Common.PTX.Composition.SequentialTraceGraph

namespace PTX.Model

theorem ExecutionCandidate.events_in_launch {kernel : KernelLaunch}
    (execution : ExecutionCandidate kernel) : EventsInLaunch kernel.geometry.launch execution.events := by
  intro event member
  obtain ⟨thread,inside⟩:=(execution.event_mem event).mp member
  exact MachineState.run_events_in_launch kernel.program kernel.geometry thread kernel.profile
    kernel.memory (execution.oracle thread) (execution.steps thread) event inside

/-- Unconditional provenance of actual full event lists,not an extra
candidate field or a condition added to Kernel Pre. -/
theorem ObservedExecution.events_in_launch {kernel : KernelLaunch}
    (observed : ObservedExecution kernel) : EventsInLaunch kernel.geometry.launch observed.events := by
  intro event member
  simp only [ObservedExecution.events,List.mem_append,List.mem_singleton] at member
  rcases member with ((start | raw) | finish) | observer
  · subst event;rfl
  · exact observed.execution.events_in_launch event raw
  · subst event;rfl
  · obtain ⟨site,inside,same⟩:=List.mem_map.mp observer
    subst event
    rfl

theorem ObservedExecution.graph_controls_in_launch {kernel : KernelLaunch}
    (observed : ObservedExecution kernel)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat) :
    (observed.toGraph rf co sc).ControlsInLaunch kernel.geometry.launch := by
  intro event member nonmemory
  exact observed.events_in_launch event member

/-- Every actual single-launch graph is unchanged by the protocol view.
There is no launch-origin hypothesis left for concrete Kernel proofs. -/
theorem ObservedExecution.graph_for_launch_protocols {kernel : KernelLaunch}
    (observed : ObservedExecution kernel)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat) :
    (observed.toGraph rf co sc).forLaunchProtocols kernel.geometry.launch=
      observed.toGraph rf co sc :=
  ExecutionGraph.forLaunchProtocols_eq_self _ _ (observed.graph_controls_in_launch rf co sc)

theorem CandidateConstraints.launch_protocol_checks_from_actual_execution {kernel : KernelLaunch}
    {observed : ObservedExecution kernel} {witness : ConsistencyWitness}
    (checks : CandidateConstraints observed witness) :
    (witness.graph observed).LaunchProtocolChecks observed.execution witness :=
  checks.launch_protocol_checks (observed.graph_controls_in_launch witness.rf witness.co witness.sc)

namespace SequentialTrace
variable {stages : List SequentialStage} {initial final : InitialMemory}

theorem located_event_launch (trace : SequentialTrace stages initial final)
    (id : Nat) (located : SequentialLocatedEvent) (found : trace.locate id=some located) :
    located.event.origin.owningLaunch=located.snapshot.launch :=
  located.snapshot.observed.events_in_launch located.event located.event_in_snapshot

/-- Program order relates events of the same actual launch,regardless of
history enumeration. No blanket inter-launch scheduler is introduced. -/
theorem po_same_launch (trace : SequentialTrace stages initial final)
    (first last : Nat) (ordered : trace.po first last) :
    ∃ left right,trace.locate first=some left ∧ trace.locate last=some right ∧
      left.snapshot.launch=right.snapshot.launch := by
  obtain ⟨left,right,p,q,hl,hr,hp,hq,before⟩:=ordered
  have pointLaunch (event : Event SymbolicByte) (point : ProgramPoint)
      (actual : event.programPoint=some point) :
      event.origin.owningLaunch=point.thread.launch := by
    cases origin : event.origin <;>
      simp_all [Event.programPoint,EventOrigin.programPoint,EventOrigin.owningLaunch]
  have sameThread:=congrArg ThreadId.launch before.1
  exact ⟨left,right,hl,hr,
    (located_event_launch trace first left hl).symm.trans
      ((pointLaunch left.event p hp).trans
        (sameThread.trans ((pointLaunch right.event q hq).symm.trans
          (located_event_launch trace last right hr))))⟩

#print axioms located_event_launch
#print axioms po_same_launch
end SequentialTrace

#print axioms ExecutionCandidate.events_in_launch
#print axioms ObservedExecution.graph_for_launch_protocols
#print axioms CandidateConstraints.launch_protocol_checks_from_actual_execution
end PTX.Model
