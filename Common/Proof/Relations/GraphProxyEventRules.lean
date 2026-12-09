import Common.Proof.Relations.UnifiedProxyEventRules

namespace PTX.Model.ExecutionCandidate
variable {kernel : KernelLaunch}

theorem events_proxy_fence_validity (execution : ExecutionCandidate kernel) :
    MachineState.ProxyFenceEventsValid execution.events := by
  intro event fence member selected
  obtain ⟨thread,inside⟩:=(execution.event_mem event).mp member
  exact MachineState.run_proxy_fence_validity kernel.program kernel.geometry thread
    kernel.profile kernel.memory (execution.oracle thread) (execution.steps thread)
    event fence inside selected

end PTX.Model.ExecutionCandidate

namespace PTX.Model.ObservedExecution
variable {kernel : KernelLaunch}

theorem events_proxy_fence_validity (execution : ObservedExecution kernel) :
    MachineState.ProxyFenceEventsValid execution.events := by
  intro event fence member selected
  simp only [events,List.mem_append,List.mem_singleton] at member
  rcases member with ((start | raw) | finish) | observation
  · subst event;cases selected
  · exact execution.execution.events_proxy_fence_validity event fence raw selected
  · subst event;cases selected
  · obtain ⟨site,inside,same⟩:=List.mem_map.mp observation
    subst event;cases selected

/-- Every proxy-fence kind in an actual arbitrary common graph has its genuine
program origin and supported record. No CandidateConstraints or Pre needed. -/
theorem graph_proxy_fence_metadata (execution : ObservedExecution kernel)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (id : Nat) (event : Event SymbolicByte) (fence : ProxyFence)
    (found : (execution.toGraph rf co sc).event? id=some event)
    (kind : event.kind=.proxyFence fence) :
    ∃ point,event.origin=.program point ∧ fence.supportedFor point.thread ∧
      (execution.toGraph rf co sc).proxyFence? id=some (point,fence) := by
  obtain ⟨point,origin,supported⟩:=execution.events_proxy_fence_validity event fence
    (List.mem_of_getElem? found) (by simp [Event.rawProxyFence?,kind])
  refine ⟨point,origin,supported,?_⟩
  simp only [ExecutionGraph.proxyFence?,found,origin,kind]

#print axioms events_proxy_fence_validity
#print axioms graph_proxy_fence_metadata
end PTX.Model.ObservedExecution
