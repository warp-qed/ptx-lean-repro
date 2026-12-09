import Common.Proof
import Frontend.Fence

namespace PTX.Model.Tests.FenceExecution

theorem ordinary_fence_evaluates (state : MachineState) (geometry : LaunchGeometry)
    (thread : ThreadCoord geometry) (profile : MachineProfile)
    (environment : MemoryEnvironment) (oracle : Oracle)
    (semantics : FenceSemantics) (scope : Scope) :
    state.evalOpcode geometry thread profile environment oracle (.fence semantics scope)=
      .ok ((state.emitKinds geometry thread [.fence semantics scope]).advance) := rfl

theorem alias_fence_evaluates (state : MachineState) (geometry : LaunchGeometry)
    (thread : ThreadCoord geometry) (profile : MachineProfile)
    (environment : MemoryEnvironment) (oracle : Oracle) :
    state.evalOpcode geometry thread profile environment oracle .aliasFence=
      .ok ((state.emitKinds geometry thread [.aliasFence]).advance) := rfl

theorem async_fence_evaluates (state : MachineState) (geometry : LaunchGeometry)
    (thread : ThreadCoord geometry) (environment : MemoryEnvironment) (space : AsyncFenceSpace) :
    state.evalProxyFence geometry thread environment (.async space)=
      .ok (({state with events:=state.events++
        [⟨.program ⟨geometry.threadId thread,state.instruction,0,0⟩,
          .proxyFence (asyncProxyFence space (geometry.threadId thread))⟩]} : MachineState).advance) := rfl

theorem async_fence_metadata_supported (thread : ThreadId) (space : AsyncFenceSpace) :
    (asyncProxyFence space thread).supportedFor thread := by
  cases space <;> simp [asyncProxyFence,AsyncFenceSpace.domain,ProxyFence.supportedFor]

theorem async_fence_does_not_query (state : MachineState) (geometry : LaunchGeometry)
    (thread : ThreadCoord geometry) (environment : MemoryEnvironment) (space : AsyncFenceSpace)
    (next : MachineState) (h : state.evalProxyFence geometry thread environment (.async space)=.ok next) :
    next.query=state.query ∧ next.registers=state.registers ∧
      next.pc=state.pc+1 ∧ next.instruction=state.instruction+1 := by
  rw [async_fence_evaluates] at h
  cases h
  exact ⟨rfl,rfl,rfl,rfl⟩

/-- The emitted proxy control is neither a data read/write nor a barrier. Its
ordering effect is supplied by the existing byte-covered proxy paths. -/
theorem proxy_control_has_no_memory_facet (thread : ThreadId) (space : AsyncFenceSpace) :
    (⟨.program ⟨thread,1,0,0⟩,.proxyFence (asyncProxyFence space thread)⟩ :
      Event SymbolicByte).memory?=none := rfl

#print axioms ordinary_fence_evaluates
#print axioms alias_fence_evaluates
#print axioms async_fence_evaluates
#print axioms async_fence_metadata_supported
#print axioms async_fence_does_not_query
#print axioms proxy_control_has_no_memory_facet
end PTX.Model.Tests.FenceExecution
