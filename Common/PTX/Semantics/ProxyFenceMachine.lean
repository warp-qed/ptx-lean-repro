import Common.PTX.Semantics.Memory

namespace PTX.Model

inductive AsyncFenceSpace where
  | all | global | sharedCTA | sharedCluster
  deriving DecidableEq, Repr

def AsyncFenceSpace.domain (space : AsyncFenceSpace) (thread : ThreadId) : ProxyFenceDomain :=
  match space with
  | .all => .all
  | .global => .global thread.cta.cluster.device
  | .sharedCTA => .sharedCTA thread.cta
  | .sharedCluster => .sharedCluster thread.cta.cluster

/-- Only implemented source forms are admitted. Sync-restricted and fabric
forms require their own ordering rules; they have no silent fallback here. -/
inductive ProxyFenceInstruction where
  | async (space : AsyncFenceSpace)
  | tensormapRelease (scope : Scope)
  | tensormapAcquire (scope : Scope) (address : MemoryOperand)

def asyncProxyFence (space : AsyncFenceSpace) (thread : ThreadId) : ProxyFence :=
  ⟨.generic, .async, .bidirectional, none, space.domain thread, none⟩

namespace MachineState

/-- An acquire tensor-map fence covers the actual runtime 128-byte generic
global range. This does not manufacture or read a tensor-map byte encoding. -/
noncomputable def proxyFenceRecord (s : MachineState) (geometry : LaunchGeometry)
    (thread : ThreadCoord geometry) (environment : MemoryEnvironment) :
    ProxyFenceInstruction → Except MachineFault ProxyFence
  | .async space => .ok (asyncProxyFence space (geometry.threadId thread))
  | .tensormapRelease scope =>
      .ok ⟨.generic, .tensormap, .release, some scope,
        .global (geometry.threadId thread).cta.cluster.device, none⟩
  | .tensormapAcquire scope address => do
      let raw ← s.memoryPointer geometry thread address
      let dummy : EncodedScalar := ⟨128, by decide, fun _ => .bits 0⟩
      let range ← makeMemoryAccess environment (geometry.threadId thread) .generic raw dummy 1
      if range.footprint.space != .global (geometry.threadId thread).cta.cluster.device then
        throw (.memory "tensor-map acquire fence requires generic global address")
      return ⟨.generic, .tensormap, .acquire, some scope,
        .global (geometry.threadId thread).cta.cluster.device, some range.footprint⟩

noncomputable def evalProxyFence (s : MachineState) (geometry : LaunchGeometry)
    (thread : ThreadCoord geometry) (environment : MemoryEnvironment)
    (spec : ProxyFenceInstruction) : Except MachineFault MachineState := do
  let fence ← s.proxyFenceRecord geometry thread environment spec
  let event : Event SymbolicByte :=
    ⟨.program ⟨geometry.threadId thread, s.instruction, 0, 0⟩, .proxyFence fence⟩
  return ({ s with events := s.events ++ [event] }).advance

end MachineState

theorem async_proxy_fence_has_both_directions (space : AsyncFenceSpace) (thread : ThreadId) :
    (asyncProxyFence space thread).permits .generic .async ∧
      (asyncProxyFence space thread).permits .async .generic := by
  exact ⟨Or.inl ⟨rfl, rfl⟩, Or.inr ⟨rfl, rfl, rfl⟩⟩

theorem shared_cta_proxy_fence_excludes_global (thread : ThreadId)
    (device : Nat) (offset : BitVec 64) :
    ¬ (asyncProxyFence .sharedCTA thread).coversAddress ⟨.global device, offset⟩ := by
  intro h
  exact h.1

theorem bidirectional_proxy_fence_has_no_scope (space : AsyncFenceSpace) (thread : ThreadId) :
    (asyncProxyFence space thread).scope = none := rfl

end PTX.Model
