import Kernels.HopperMatmul.ProgramMBarrierShapeBaseProof
namespace HopperMatmul
open PTX.Model
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768

theorem barrier_shape_parameter_result (p : Params) (thread : ThreadCoord (geometry p)) (state : MachineState)
    (slot : ParameterSlot) (value : Scalar) (encoded : EncodedScalar) (size : encoded.size=slotSize slot)
    (signature : ProgramBarrierShapeState p thread state) :
    ProgramBarrierShapeState p thread (parameterResult p thread state slot value encoded size) := by
  intro event member point record equal
  rw [equal] at member
  have old : (⟨.program point,.mbarrier record⟩:Event SymbolicByte)∈state.events := by
    simpa [parameterResult,MachineState.emitMemory,MachineState.advance,MachineState.write] using member
  exact signature _ old point record rfl

theorem complete_parameter_barrier_shape (p : Params) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (steps : Nat)
    (complete : (runState p profile thread O steps).status=.exited) :
    ∀ count,count≤4 → ProgramBarrierShapeState p thread (runState p profile thread O count) := by
  intro count bound
  induction count with
  | zero=>simp [ProgramBarrierShapeState,ProgramMBarrierPropertyState,ProgramMBarrierEventProperty,runState,MachineState.run,MachineState.initial]
  | succ count ih=>
    let slot : ParameterSlot:=⟨count,by omega⟩
    have facts:=complete_parameter_prefix p profile thread O steps complete (count+1) bound
    obtain ⟨next,evaluation,runNext⟩:=facts.2.2.2.2 slot (by change count<count+1;omega)
    obtain ⟨value,encoded,size,answer,typed,encoding,nextEq⟩:=
      successful_parameter_load p thread (runState p profile thread O count) next slot O evaluation
    change runState p profile thread O (count+1)=next at runNext
    rw [runNext,nextEq]
    exact barrier_shape_parameter_result p thread _ slot value encoded size (ih (by omega))

theorem barrier_shape_init (p : Params) (thread : ThreadCoord (geometry p)) (stage : Fin 2)
    (state : MachineState) (property : ProgramBarrierShapeState p thread state)
    (producer : producerFlag p thread=true) (clock : state.instruction=8+stage.val) :
    ProgramBarrierShapeState p thread (initResult p thread stage state) := by
  exact control_property_append state _ _ _ rfl property (.initialize stage producer (by rw [clock]))

theorem barrier_shape_prefill_entry (p : Params) (thread : ThreadCoord (geometry p))
    (state : MachineState) (property : ProgramBarrierShapeState p thread state)
    (clock : state.instruction=5) :
    ProgramBarrierShapeState p thread (prefillEntry p thread state) := by
  have header : ProgramBarrierShapeState p thread (afterProducerGuard p thread state) :=
    control_property_of_events_equal state _ (by
      cases flag : producerFlag p thread <;>
        simp [afterProducerGuard,afterProducerCompare,afterThreadIndex,flag,
          MachineState.write,MachineState.advance]) property
  have first : ProgramBarrierShapeState p thread (firstBarrierState p thread state) := by
    cases flag : producerFlag p thread
    · simpa only [firstBarrierState,flag,Bool.false_eq_true,reduceIte] using header
    · have headerClock : (afterProducerGuard p thread state).instruction=8 := by
        simp [afterProducerGuard,afterProducerCompare,afterThreadIndex,flag,
          MachineState.advance,MachineState.write,clock]
      have firstProperty:=barrier_shape_init p thread 0 _ header flag (by simpa using headerClock)
      have secondClock :
          (initResult p thread 0 (afterProducerGuard p thread state)).instruction=9 := by
        change (afterProducerGuard p thread state).instruction+1=9
        omega
      have initializedProperty:=barrier_shape_init p thread 1 _ firstProperty flag
        (by simpa using secondClock)
      have publishedProperty : ProgramBarrierShapeState p thread (publishedInit p thread state) := by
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

theorem barrier_shape_expect (p : Params) (thread : ThreadCoord (geometry p)) (stage : Fin 2)
    (state : MachineState) (property : ProgramBarrierShapeState p thread state)
    (producer : producerFlag p thread=true) :
    ProgramBarrierShapeState p thread (expectResult p thread stage state) := by
  exact control_property_append state _ _ _ rfl property (.arrive stage producer rfl)

theorem barrier_shape_prefill {p : Params} {thread : ThreadCoord (geometry p)} {O : Oracle}
    {entry final : MachineState} (data : PrefillData p thread O entry final)
    (signature : ProgramBarrierShapeState p thread entry) : ProgramBarrierShapeState p thread final := by
  rcases data with ⟨flag,a0,b0,a1,da0,db0,da1,db1⟩ | ⟨flag,equal⟩
  · have a0Sig:=control_property_after_tma p thread O _ _ _ (barrier_shape_expect p thread 0 entry signature flag) da0.evaluation
    have b0Sig:=control_property_after_tma p thread O _ _ _ a0Sig db0.evaluation
    have a1Sig:=control_property_after_tma p thread O _ _ _ (barrier_shape_expect p thread 1 b0 b0Sig flag) da1.evaluation
    exact control_property_after_tma p thread O _ _ _ a1Sig db1.evaluation
  · rw [equal];exact signature

theorem barrier_shape_loop_ready (p : Params) (thread : ThreadCoord (geometry p))
    (state : MachineState) (signature : ProgramBarrierShapeState p thread state) :
    ProgramBarrierShapeState p thread (loopReady p thread state) := by
  have initializedSig : ProgramBarrierShapeState p thread (loopInitPrefix state 5) :=
    control_property_of_events_equal state _ (loop_init_frame state 5 (by decide)).2.2.2.2 signature
  exact control_property_emit_kinds p thread (loopInitPrefix state 5) [_] initializedSig (by
    intro kind member
    have equal:=List.mem_singleton.mp member
    subst kind
    intro record equal
    cases equal)

#print axioms barrier_shape_parameter_result
#print axioms complete_parameter_barrier_shape
#print axioms barrier_shape_init
#print axioms barrier_shape_prefill_entry
#print axioms barrier_shape_expect
#print axioms barrier_shape_prefill
#print axioms barrier_shape_loop_ready
end HopperMatmul
