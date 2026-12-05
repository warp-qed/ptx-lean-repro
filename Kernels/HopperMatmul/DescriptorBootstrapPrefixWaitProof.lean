import Kernels.HopperMatmul.ProgramMBarrierShapeBaseProof
namespace HopperMatmul.DescriptorBootstrap
open PTX.Model
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768

/-- Proof-only exclusion for the source prefix. It is not a new protocol or
admission condition,and allows all actual initialize/arrive/complete records. -/
def noWaitProperty : ProgramMBarrierProperty:=fun _ record=>∀ wait,record.operation≠.wait wait
abbrev NoProgramWaitState (state : MachineState) : Prop:=ProgramMBarrierPropertyState noWaitProperty state

theorem no_wait_parameter_result (p : Params) (thread : ThreadCoord (geometry p)) (state : MachineState)
    (slot : ParameterSlot) (value : Scalar) (encoded : EncodedScalar) (size : encoded.size=slotSize slot)
    (signature : NoProgramWaitState state) :
    NoProgramWaitState (parameterResult p thread state slot value encoded size) := by
  intro event member point record equal
  rw [equal] at member
  have old : (⟨.program point,.mbarrier record⟩:Event SymbolicByte)∈state.events := by
    simpa [parameterResult,MachineState.emitMemory,MachineState.advance,MachineState.write] using member
  exact signature _ old point record rfl

theorem complete_parameter_no_wait (p : Params) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (steps : Nat)
    (complete : (runState p profile thread O steps).status=.exited) :
    ∀ count,count≤4 → NoProgramWaitState (runState p profile thread O count) := by
  intro count bound
  induction count with
  | zero=>simp [NoProgramWaitState,noWaitProperty,ProgramMBarrierPropertyState,ProgramMBarrierEventProperty,runState,MachineState.run,MachineState.initial]
  | succ count ih=>
    let slot : ParameterSlot:=⟨count,by omega⟩
    have facts:=complete_parameter_prefix p profile thread O steps complete (count+1) bound
    obtain ⟨next,evaluation,runNext⟩:=facts.2.2.2.2 slot (by change count<count+1;omega)
    obtain ⟨value,encoded,size,answer,typed,encoding,nextEq⟩:=
      successful_parameter_load p thread (runState p profile thread O count) next slot O evaluation
    change runState p profile thread O (count+1)=next at runNext
    rw [runNext,nextEq]
    exact no_wait_parameter_result p thread _ slot value encoded size (ih (by omega))

theorem no_wait_init (p : Params) (thread : ThreadCoord (geometry p)) (stage : Fin 2)
    (state : MachineState) (property : NoProgramWaitState state)
    (producer : producerFlag p thread=true) (clock : state.instruction=8+stage.val) :
    NoProgramWaitState (initResult p thread stage state) := by
  exact control_property_append state _ _ _ rfl property (by intro wait impossible;cases impossible)

theorem no_wait_prefill_entry (p : Params) (thread : ThreadCoord (geometry p))
    (state : MachineState) (property : NoProgramWaitState state)
    (clock : state.instruction=5) :
    NoProgramWaitState (prefillEntry p thread state) := by
  have header : NoProgramWaitState (afterProducerGuard p thread state) :=
    control_property_of_events_equal state _ (by
      cases flag : producerFlag p thread <;>
        simp [afterProducerGuard,afterProducerCompare,afterThreadIndex,flag,
          MachineState.write,MachineState.advance]) property
  have first : NoProgramWaitState (firstBarrierState p thread state) := by
    cases flag : producerFlag p thread
    · simpa only [firstBarrierState,flag,Bool.false_eq_true,reduceIte] using header
    · have headerClock : (afterProducerGuard p thread state).instruction=8 := by
        simp [afterProducerGuard,afterProducerCompare,afterThreadIndex,flag,
          MachineState.advance,MachineState.write,clock]
      have firstProperty:=no_wait_init p thread 0 _ header flag (by simpa using headerClock)
      have secondClock :
          (initResult p thread 0 (afterProducerGuard p thread state)).instruction=9 := by
        change (afterProducerGuard p thread state).instruction+1=9
        omega
      have initializedProperty:=no_wait_init p thread 1 _ firstProperty flag
        (by simpa using secondClock)
      have publishedProperty : NoProgramWaitState (publishedInit p thread state) := by
        intro event member point record equal
        rw [equal] at member
        have old : (⟨.program point,.mbarrier record⟩ : Event SymbolicByte)∈
            (initialized p thread state).events := by
          simpa [publishedInit,MachineState.advance] using member
        exact initializedProperty _ old point record rfl
      simpa only [firstBarrierState,flag,reduceIte] using publishedProperty
  intro event member point record equal
  rw [equal] at member
  have old : (⟨.program point,.mbarrier record⟩ : Event SymbolicByte)∈
      (firstBarrierState p thread state).events := by
    cases flag : producerFlag p thread <;>
      simpa [prefillEntry,afterFirstBarrier,flag,MachineState.emitKinds,
        MachineState.write,MachineState.advance] using member
  exact first _ old point record rfl

theorem no_wait_expect (p : Params) (thread : ThreadCoord (geometry p)) (stage : Fin 2)
    (state : MachineState) (property : NoProgramWaitState state)
    (producer : producerFlag p thread=true) :
    NoProgramWaitState (expectResult p thread stage state) := by
  exact control_property_append state _ _ _ rfl property (by intro wait impossible;cases impossible)

theorem no_wait_prefill {p : Params} {thread : ThreadCoord (geometry p)} {O : Oracle}
    {entry final : MachineState} (data : PrefillData p thread O entry final)
    (signature : NoProgramWaitState entry) : NoProgramWaitState final := by
  rcases data with ⟨flag,a0,b0,a1,da0,db0,da1,db1⟩ | ⟨flag,equal⟩
  · have a0Sig:=control_property_after_tma p thread O _ _ _ (no_wait_expect p thread 0 entry signature flag) da0.evaluation
    have b0Sig:=control_property_after_tma p thread O _ _ _ a0Sig db0.evaluation
    have a1Sig:=control_property_after_tma p thread O _ _ _ (no_wait_expect p thread 1 b0 b0Sig flag) da1.evaluation
    exact control_property_after_tma p thread O _ _ _ a1Sig db1.evaluation
  · rw [equal];exact signature

theorem no_wait_loop_ready (p : Params) (thread : ThreadCoord (geometry p))
    (state : MachineState) (signature : NoProgramWaitState state) :
    NoProgramWaitState (loopReady p thread state) := by
  have initializedSig : NoProgramWaitState (loopInitPrefix state 5) :=
    control_property_of_events_equal state _ (loop_init_frame state 5 (by decide)).2.2.2.2 signature
  exact control_property_emit_kinds p thread (loopInitPrefix state 5) [_] initializedSig (by
    intro kind member
    have equal:=List.mem_singleton.mp member
    subst kind
    intro record equal
    cases equal)


/-- No prefill,parameter,initialization or ready-control instruction emits
a program mbarrier wait. This follows from the actual common evaluator and
actual PrefillData; no descriptor-value or memory-law premise is needed. -/
theorem complete_entry_no_program_wait (p : Params) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (steps : Nat)
    (complete : (runState p profile thread O steps).status=.exited) :
    NoProgramWaitState (runState p profile thread O (prefillSteps p thread+6)):=by
  obtain ⟨entry,actual⟩:=complete_entry p profile thread O steps complete
  have parameters:=complete_parameter_no_wait p profile thread O steps complete 4 (by decide)
  have clock : (runState p profile thread O 4).instruction=5:=
    (complete_parameter_prefix p profile thread O steps complete 4 (by decide)).2.2.2.1
  have before:=no_wait_prefill_entry p thread _ parameters clock
  have prefill:=no_wait_prefill entry.prefillData before
  rw [entry.readyRun]
  exact no_wait_loop_ready p thread _ prefill

#print axioms complete_parameter_no_wait
#print axioms no_wait_prefill_entry
#print axioms no_wait_prefill
#print axioms no_wait_loop_ready
#print axioms complete_entry_no_program_wait
end HopperMatmul.DescriptorBootstrap
