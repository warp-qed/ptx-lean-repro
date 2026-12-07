import Kernels.HopperMatmulParam.SourceEventFormsBaseProof
namespace HopperMatmulParam
open PTX.Model
set_option maxHeartbeats 8000000
set_option maxRecDepth 32768

theorem fixed_entry_source_forms (p : Params) (thread : ThreadCoord (geometry p)) :
    SourceEventForms (fixedEntry p thread) := by
  simp [SourceEventForms,fixedEntry,descriptorEntry,descriptorParameterResult,scalarParameterResult,
    MachineState.emitMemory,MachineState.advance,MachineState.write,MachineState.initial,SourceEventForm]

theorem source_forms_prefill_entry (p : Params) (thread : ThreadCoord (geometry p))
    (state : MachineState) (forms : SourceEventForms state) (clock : state.instruction = 5) :
    SourceEventForms (prefillEntry p thread state) := by
  intro event member
  cases flag : producerFlag p thread
  · simp [prefillEntry,afterFirstBarrier,firstBarrierState,publishedInit,
      initialized,initResult,afterProducerGuard,afterProducerCompare,afterThreadIndex,flag,
      MachineState.emitKinds,MachineState.write,MachineState.advance] at member
    rcases member with old | rfl | rfl
    · exact forms event old
    · trivial
    · trivial
  · simp [prefillEntry,afterFirstBarrier,firstBarrierState,publishedInit,
      initialized,initResult,afterProducerGuard,afterProducerCompare,afterThreadIndex,flag,
      MachineState.emitKinds,MachineState.write,MachineState.advance] at member
    rcases member with old | rfl | rfl | rfl | rfl | rfl
    · exact forms event old
    · trivial
    · trivial
    · exact ⟨_,rfl,by simp [clock],by simp [ProxyFence.supportedFor,asyncProxyFence,AsyncFenceSpace.domain]⟩
    · trivial
    · trivial

theorem source_forms_expect (p : Params) (thread : ThreadCoord (geometry p)) (stage : Fin 2)
    (state : MachineState) (forms : SourceEventForms state) :
    SourceEventForms (expectResult p thread stage state) := by
  intro event member
  change event ∈ state.events ++ [_] at member
  rcases List.mem_append.mp member with old | fresh
  · exact forms event old
  · have equal := List.mem_singleton.mp fresh
    subst event
    trivial

theorem source_forms_prefill
    {p : Params} {initial : InitialMemory} {thread : ThreadCoord (geometry p)} {O : Oracle}
    {entry final : MachineState} (data : PrefillData p initial thread O entry final)
    (forms : SourceEventForms entry) : SourceEventForms final := by
  rcases data with ⟨flag,a0,b0,a1,da0,db0,da1,db1⟩ | ⟨flag,equal⟩
  · have a0Forms := source_forms_after_tma p initial thread O _ _ _
      (source_forms_expect p thread 0 entry forms) da0.evaluation
    have b0Forms := source_forms_after_tma p initial thread O _ _ _ a0Forms db0.evaluation
    have a1Forms := source_forms_after_tma p initial thread O _ _ _
      (source_forms_expect p thread 1 b0 b0Forms) da1.evaluation
    exact source_forms_after_tma p initial thread O _ _ _ a1Forms db1.evaluation
  · rw [equal]
    exact forms

theorem source_forms_loop_ready (p : Params) (thread : ThreadCoord (geometry p))
    (state : MachineState) (forms : SourceEventForms state) :
    SourceEventForms (loopReady p thread state) := by
  have initializedForms := source_forms_of_events_equal state (loopInitPrefix state 5)
    (loop_init_frame state 5 (by decide)).2.2.2.2 forms
  exact source_forms_emit_kinds p thread (loopInitPrefix state 5) [_] initializedForms (by
    intro kind member point owner
    have equal := List.mem_singleton.mp member
    subst kind
    trivial)

#print axioms fixed_entry_source_forms
#print axioms source_forms_prefill_entry
#print axioms source_forms_loop_ready
end HopperMatmulParam
