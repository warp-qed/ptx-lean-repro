import Common.Proof.Execution.State.TensorMapReplaceDataRules
import Common.Proof.Execution.Memory.MemoryEventInvariantRules
import Common.Proof.Execution.State.EventLaunchOriginRules
import Common.Proof.Relations.ScalarProxyEventRules

namespace PTX.Model.MachineState

/-- Both data facets are well formed and allocated by the existing common
access constructor. No new consistency constraint or expected Oracle. -/
theorem evalTensorMapReplace_preserves_memory_ready
    (s next : MachineState) (geometry : LaunchGeometry) (thread : ThreadCoord geometry)
    (environment : MemoryEnvironment) (oracle : Oracle) (spec : TensorMapReplaceInstruction)
    (success : s.evalTensorMapReplace geometry thread environment oracle spec=.ok next)
    (prior : MemoryEventsWellFormedAndMapped environment.layout s.events) :
    MemoryEventsWellFormedAndMapped environment.layout next.events := by
  obtain ⟨data,valid,rfl⟩:=evalTensorMapReplace_data_provenance s next geometry thread environment oracle spec success
  intro event operation member selected
  change event∈s.events++data.events (geometry.threadId thread) s.instruction at member
  rcases List.mem_append.mp member with old | fresh
  · exact prior event operation old selected
  · simp only [TensorMapReplaceData.events,List.mem_cons,List.mem_nil_iff,or_false] at fresh
    rcases fresh with rfl | rfl
    · cases selected
      refine ⟨?_,?_⟩
      · simp [TensorMapReplaceData.readOperation,MemoryOperation.wellFormed,MemoryAttributes.wellFormed]
      · intro access facet
        rcases facet with reading | writing
        · have same:=Option.some.inj reading
          subst access
          exact makeMemoryAccess_allocated environment (geometry.threadId thread) spec.space data.raw
            (tensorMapObjectBytes data.old) 128 data.read valid.read
        · cases writing
    · cases selected
      refine ⟨?_,?_⟩
      · simp [TensorMapReplaceData.writeOperation,MemoryOperation.wellFormed,MemoryAttributes.wellFormed]
      · intro access facet
        rcases facet with reading | writing
        · cases reading
        · have same:=Option.some.inj writing
          subst access
          exact makeMemoryAccess_allocated environment (geometry.threadId thread) spec.space data.raw
            (tensorMapObjectBytes data.updated) 128 data.write valid.write

/-- The update belongs to the issuing launch, with a real program identity. -/
theorem evalTensorMapReplace_events_in_launch (s next : MachineState)
    (geometry : LaunchGeometry) (thread : ThreadCoord geometry)
    (environment : MemoryEnvironment) (oracle : Oracle) (spec : TensorMapReplaceInstruction)
    (success : s.evalTensorMapReplace geometry thread environment oracle spec=.ok next)
    (prior : EventsInLaunch geometry.launch s.events) : EventsInLaunch geometry.launch next.events := by
  obtain ⟨data,_,rfl⟩:=evalTensorMapReplace_data_provenance s next geometry thread environment oracle spec success
  exact prior.append ((program_singleton_in_launch geometry thread s.instruction 0 0 _).append
    (program_singleton_in_launch geometry thread s.instruction 1 1 _))

/-- Modification alone does not emit a release/acquire or proxy fence. -/
theorem evalTensorMapReplace_no_new_proxy_fences (s next : MachineState)
    (geometry : LaunchGeometry) (thread : ThreadCoord geometry)
    (environment : MemoryEnvironment) (oracle : Oracle) (spec : TensorMapReplaceInstruction)
    (success : s.evalTensorMapReplace geometry thread environment oracle spec=.ok next) :
    NoNewProxyFenceEvents s next := by
  obtain ⟨data,_,rfl⟩:=evalTensorMapReplace_data_provenance s next geometry thread environment oracle spec success
  apply proxy_fence_events_of_nonproxy_append _ _ _ rfl
  intro event member
  simp only [TensorMapReplaceData.events,List.mem_cons,List.mem_nil_iff,or_false] at member
  rcases member with rfl | rfl <;> rfl

/-- The actual updater preserves the old event prefix; no observer event or
synchronization-completion witness is manufactured by the field update. -/
theorem evalTensorMapReplace_events_extend (s next : MachineState)
    (geometry : LaunchGeometry) (thread : ThreadCoord geometry)
    (environment : MemoryEnvironment) (oracle : Oracle) (spec : TensorMapReplaceInstruction)
    (success : s.evalTensorMapReplace geometry thread environment oracle spec=.ok next) :
    EventsExtend s next := by
  obtain ⟨data,_,rfl⟩:=evalTensorMapReplace_data_provenance s next geometry thread environment oracle spec success
  exact ⟨_,rfl⟩

#print axioms evalTensorMapReplace_preserves_memory_ready
#print axioms evalTensorMapReplace_events_in_launch
#print axioms evalTensorMapReplace_no_new_proxy_fences
#print axioms evalTensorMapReplace_events_extend
end PTX.Model.MachineState
