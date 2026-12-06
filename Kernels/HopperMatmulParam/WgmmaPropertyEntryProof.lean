import Kernels.HopperMatmulParam.WgmmaPropertyBaseProof
namespace HopperMatmulParam
open PTX.Model
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768
variable {P : WgmmaIssueProperty}

theorem fixed_entry_issue_property (p : Params) (thread : ThreadCoord (geometry p)) :
    WgmmaPropertyState P (fixedEntry p thread):=by
  intro event member point n record equal
  rw [equal] at member
  simp [fixedEntry,descriptorEntry,descriptorParameterResult,scalarParameterResult,
    MachineState.emitMemory,MachineState.advance,MachineState.write,MachineState.initial] at member

theorem issue_property_prefill_entry (p : Params) (thread : ThreadCoord (geometry p))
    (state : MachineState) (issue_property : WgmmaPropertyState P state) :
    WgmmaPropertyState P (prefillEntry p thread state) := by
  intro event member point n record equal
  rw [equal] at member
  have old : (⟨.program point,.wgmmaIssue n record⟩:Event SymbolicByte)∈state.events := by
    cases flag : producerFlag p thread <;>
      simpa [prefillEntry,afterFirstBarrier,firstBarrierState,publishedInit,initialized,initResult,
        afterProducerGuard,afterProducerCompare,afterThreadIndex,flag,
        MachineState.emitKinds,MachineState.write,MachineState.advance] using member
  exact issue_property _ old point n record rfl

theorem issue_property_expect (p : Params) (thread : ThreadCoord (geometry p)) (stage : Fin 2)
    (state : MachineState) (issue_property : WgmmaPropertyState P state) :
    WgmmaPropertyState P (expectResult p thread stage state) := by
  intro event member point n record equal
  rw [equal] at member
  have old : (⟨.program point,.wgmmaIssue n record⟩:Event SymbolicByte)∈state.events := by
    simpa [expectResult,MachineState.advance] using member
  exact issue_property _ old point n record rfl

theorem issue_property_prefill {p : Params} {initial : InitialMemory} {thread : ThreadCoord (geometry p)} {O : Oracle}
    {entry final : MachineState} (data : PrefillData p initial thread O entry final)
    (issue_property : WgmmaPropertyState P entry) : WgmmaPropertyState P final := by
  rcases data with ⟨flag,a0,b0,a1,da0,db0,da1,db1⟩ | ⟨flag,equal⟩
  · have a0Sig:=issue_property_after_tma p initial thread O _ _ _ (issue_property_expect p thread 0 entry issue_property) da0.evaluation
    have b0Sig:=issue_property_after_tma p initial thread O _ _ _ a0Sig db0.evaluation
    have a1Sig:=issue_property_after_tma p initial thread O _ _ _ (issue_property_expect p thread 1 b0 b0Sig) da1.evaluation
    exact issue_property_after_tma p initial thread O _ _ _ a1Sig db1.evaluation
  · rw [equal];exact issue_property

theorem issue_property_loop_ready (p : Params) (thread : ThreadCoord (geometry p))
    (state : MachineState) (issue_property : WgmmaPropertyState P state) :
    WgmmaPropertyState P (loopReady p thread state) := by
  have initializedSig : WgmmaPropertyState P (loopInitPrefix state 5) :=
    issue_property_of_events_equal state _ (loop_init_frame state 5 (by decide)).2.2.2.2 issue_property
  exact issue_property_emit_kinds p thread (loopInitPrefix state 5) [_] initializedSig (by
    intro kind member
    have equal:=List.mem_singleton.mp member
    subst kind
    rfl)

#print axioms fixed_entry_issue_property
#print axioms issue_property_prefill_entry
#print axioms issue_property_expect
#print axioms issue_property_prefill
#print axioms issue_property_loop_ready
end HopperMatmulParam
