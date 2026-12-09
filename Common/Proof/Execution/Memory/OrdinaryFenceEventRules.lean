import Common.Proof.Correspondence.TensormapFenceGuardSpecification

namespace PTX.Model.ExecutionGraph

/-- Bind an ordinary fence to its exact event in the ACTUAL common evaluator.
Scope and single-direction semantics are retained;no data/Oracle operation. -/
theorem evalFence_event_in_context (graph : ExecutionGraph SymbolicByte)
    (state next : MachineState) (geometry : LaunchGeometry) (thread : ThreadCoord geometry)
    (profile : MachineProfile) (environment : MemoryEnvironment) (oracle : Oracle)
    (semantics : FenceSemantics) (scope : Scope) (before after : List (Event SymbolicByte))
    (success : state.evalOpcode geometry thread profile environment oracle (.fence semantics scope)=.ok next)
    (context : graph.events=before++next.events++after) :
    graph.event? (before.length+state.events.length)=some
      ⟨.program ⟨geometry.threadId thread,state.instruction,0,0⟩,.fence semantics scope⟩ := by
  change Except.ok ((state.emitKinds geometry thread [.fence semantics scope]).advance)=Except.ok next at success
  have same:=Except.ok.inj success
  rw [←same] at context
  let event : Event SymbolicByte:=
    ⟨.program ⟨geometry.threadId thread,state.instruction,0,0⟩,.fence semantics scope⟩
  change graph.events=before++(state.events++[event])++after at context
  have joined : graph.events=(before++state.events)++event::after := by
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using context
  simp only [event?,joined]
  have index : before.length+state.events.length=(before++state.events).length := by simp
  rw [index,List.getElem?_append_right (Nat.le_refl _)]
  simp only [Nat.sub_self,List.getElem?_cons_zero,event]

/-- A real single-direction release fence plus a later strong write forms the
existing ordinary release pattern. The actual flag write and po are required. -/
theorem evalReleaseFence_ordinary_pattern (graph : ExecutionGraph SymbolicByte)
    (state next : MachineState) (geometry : LaunchGeometry) (thread : ThreadCoord geometry)
    (profile : MachineProfile) (environment : MemoryEnvironment) (oracle : Oracle)
    (scope : Scope) (before after : List (Event SymbolicByte)) (write : Nat)
    (success : state.evalOpcode geometry thread profile environment oracle (.fence .release scope)=.ok next)
    (context : graph.events=before++next.events++after)
    (ordered : graph.po (before.length+state.events.length) write)
    (strong : graph.strongWrite write) :
    graph.ordinaryReleasePattern (before.length+state.events.length) write := by
  have found:=graph.evalFence_event_in_context state next geometry thread profile environment oracle
    .release scope before after success context
  exact Or.inr ⟨ordered,strong,Or.inl ⟨_,found,.release,scope,rfl,rfl⟩⟩

theorem evalAcquireFence_ordinary_pattern (graph : ExecutionGraph SymbolicByte)
    (state next : MachineState) (geometry : LaunchGeometry) (thread : ThreadCoord geometry)
    (profile : MachineProfile) (environment : MemoryEnvironment) (oracle : Oracle)
    (scope : Scope) (before after : List (Event SymbolicByte)) (read : Nat)
    (success : state.evalOpcode geometry thread profile environment oracle (.fence .acquire scope)=.ok next)
    (context : graph.events=before++next.events++after)
    (ordered : graph.po read (before.length+state.events.length))
    (strong : graph.strongRead read) :
    graph.ordinaryAcquirePattern read (before.length+state.events.length) := by
  have found:=graph.evalFence_event_in_context state next geometry thread profile environment oracle
    .acquire scope before after success context
  exact Or.inr ⟨ordered,strong,Or.inl ⟨_,found,.acquire,scope,rfl,rfl⟩⟩

/-- New source forms use the SAME existing read/write Observation and moral
strength requirements for SW. They do not synchronize merely by existing,
introduce global SC,or bypass scoped flag communication. -/
theorem evaluated_single_direction_fences_synchronize
    (graph : ExecutionGraph SymbolicByte) (geometry : LaunchGeometry)
    (releaseState releaseNext acquireState acquireNext : MachineState)
    (releaser acquirer : ThreadCoord geometry) (profile : MachineProfile)
    (environment : MemoryEnvironment) (oracle : Oracle) (releaseScope acquireScope : Scope)
    (beforeRelease afterRelease beforeAcquire afterAcquire : List (Event SymbolicByte))
    (write read : Nat)
    (releaseSuccess : releaseState.evalOpcode geometry releaser profile environment oracle
      (.fence .release releaseScope)=.ok releaseNext)
    (acquireSuccess : acquireState.evalOpcode geometry acquirer profile environment oracle
      (.fence .acquire acquireScope)=.ok acquireNext)
    (releaseContext : graph.events=beforeRelease++releaseNext.events++afterRelease)
    (acquireContext : graph.events=beforeAcquire++acquireNext.events++afterAcquire)
    (beforeWrite : graph.po (beforeRelease.length+releaseState.events.length) write)
    (afterRead : graph.po read (beforeAcquire.length+acquireState.events.length))
    (strongWrite : graph.strongWrite write) (strongRead : graph.strongRead read)
    (observation : graph.toByteGraph.Observation graph.po write read)
    (scopes : graph.strong (beforeRelease.length+releaseState.events.length)
      (beforeAcquire.length+acquireState.events.length)) :
    graph.acquireReleaseSW (beforeRelease.length+releaseState.events.length)
      (beforeAcquire.length+acquireState.events.length) :=
  ⟨write,read,
    graph.evalReleaseFence_ordinary_pattern releaseState releaseNext geometry releaser profile
      environment oracle releaseScope beforeRelease afterRelease write releaseSuccess releaseContext beforeWrite strongWrite,
    graph.evalAcquireFence_ordinary_pattern acquireState acquireNext geometry acquirer profile
      environment oracle acquireScope beforeAcquire afterAcquire read acquireSuccess acquireContext afterRead strongRead,
    observation,scopes⟩

#print axioms evalFence_event_in_context
#print axioms evaluated_single_direction_fences_synchronize
end PTX.Model.ExecutionGraph
