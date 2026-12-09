import Common.PTX.Execution.Execution
import Common.Proof.Execution.Memory.MemoryAccessRules

namespace PTX.Model.MachineState

private theorem proxyFence_bind_success {α β : Type} (input : Except MachineFault α)
    (action : α → Except MachineFault β) (value : β)
    (h : (input >>= action)=.ok value) :
    ∃ result,input=.ok result ∧ action result=.ok value := by
  cases input with
  | error fault=>cases h
  | ok result=>exact ⟨result,rfl,h⟩

/-- Successful proxy fences emit their actual resolved fence record.
No new memory edge or assumed completion is introduced by this fact. -/
theorem evalProxyFence_data_provenance (s next : MachineState) (geometry : LaunchGeometry)
    (thread : ThreadCoord geometry) (environment : MemoryEnvironment)
    (spec : ProxyFenceInstruction)
    (h : s.evalProxyFence geometry thread environment spec=.ok next) :
    ∃ (fence : ProxyFence),s.proxyFenceRecord geometry thread environment spec=.ok fence ∧
      next=({s with events:=s.events++
        [⟨.program ⟨geometry.threadId thread,s.instruction,0,0⟩,.proxyFence fence⟩]} : MachineState).advance := by
  unfold evalProxyFence at h
  obtain ⟨fence,record,h⟩:=proxyFence_bind_success _ _ _ h
  simp only [pure,Except.pure,Except.ok.injEq] at h
  exact ⟨fence,record,h.symm⟩

/-- All represented forms preserve registers and Oracle position and retire
exactly one instruction. Acquiring fences still must resolve their address. -/
theorem evalProxyFence_control_frame (s next : MachineState) (geometry : LaunchGeometry)
    (thread : ThreadCoord geometry) (environment : MemoryEnvironment)
    (spec : ProxyFenceInstruction)
    (h : s.evalProxyFence geometry thread environment spec=.ok next) :
    next.pc=s.pc+1 ∧ next.instruction=s.instruction+1 ∧
      next.status=s.status ∧ next.query=s.query ∧ next.registers=s.registers := by
  obtain ⟨fence,record,nextState⟩:=evalProxyFence_data_provenance s next geometry thread environment spec h
  rw [nextState]
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

#print axioms evalProxyFence_data_provenance
#print axioms evalProxyFence_control_frame
end PTX.Model.MachineState

namespace PTX.Model.MachineState

/-- Acquire range metadata is derived from the real generic address operand
and checked memory footprint; it is never supplied by a proof callback. -/
theorem tensormapAcquire_record_provenance (s : MachineState) (geometry : LaunchGeometry)
    (thread : ThreadCoord geometry) (environment : MemoryEnvironment) (scope : Scope)
    (address : MemoryOperand) (fence : ProxyFence)
    (h : s.proxyFenceRecord geometry thread environment (.tensormapAcquire scope address)=.ok fence) :
    ∃ (raw : BitVec 64) (access : MemoryAccess SymbolicByte),
      s.memoryPointer geometry thread address=.ok raw ∧
      makeMemoryAccess environment (geometry.threadId thread) .generic raw
        ⟨128,by decide,fun _=>.bits 0⟩ 1=.ok access ∧
      access.footprint.space=.global (geometry.threadId thread).cta.cluster.device ∧
      fence=⟨.generic,.tensormap,.acquire,some scope,
        .global (geometry.threadId thread).cta.cluster.device,some access.footprint⟩ := by
  unfold proxyFenceRecord at h
  obtain ⟨raw,pointer,h⟩:=proxyFence_bind_success _ _ _ h
  obtain ⟨access,memory,h⟩:=proxyFence_bind_success _ _ _ h
  by_cases globalSpace : access.footprint.space=.global (geometry.threadId thread).cta.cluster.device
  · simp [globalSpace,pure,Except.pure,bind,Except.bind] at h
    exact ⟨raw,access,pointer,memory,globalSpace,h.symm⟩
  · simp [globalSpace,throw,throwThe,bind,Except.bind,Functor.map,Except.map] at h


#print axioms tensormapAcquire_record_provenance
end PTX.Model.MachineState

namespace PTX.Model.MachineState

/-- The actual evaluator emits precisely supported scoped/ranged metadata.
This discharges only record validity, not cross-thread publication. -/
theorem proxyFenceRecord_supported (s : MachineState) (geometry : LaunchGeometry)
    (thread : ThreadCoord geometry) (environment : MemoryEnvironment)
    (spec : ProxyFenceInstruction) (fence : ProxyFence)
    (h : s.proxyFenceRecord geometry thread environment spec=.ok fence) :
    fence.supportedFor (geometry.threadId thread) := by
  cases spec with
  | async space=>
    simp only [proxyFenceRecord,Except.ok.injEq] at h
    subst fence
    cases space <;> simp [asyncProxyFence,AsyncFenceSpace.domain,ProxyFence.supportedFor]
  | tensormapRelease scope=>
    simp only [proxyFenceRecord,Except.ok.injEq] at h
    subst fence
    exact ⟨rfl,rfl,⟨scope,rfl⟩,rfl,rfl⟩
  | tensormapAcquire scope address=>
    obtain ⟨raw,access,pointer,memory,globalSpace,record⟩:=
      tensormapAcquire_record_provenance s geometry thread environment scope address fence h
    obtain ⟨resolved,resolve,space,base,size,rest⟩:=
      makeMemoryAccess_sound environment (geometry.threadId thread) .generic raw
        ⟨128,by decide,fun _=>.bits 0⟩ 1 access memory
    rw [record]
    exact ⟨rfl,rfl,rfl,scope,access.footprint,rfl,rfl,size,globalSpace⟩

#print axioms proxyFenceRecord_supported
end PTX.Model.MachineState
