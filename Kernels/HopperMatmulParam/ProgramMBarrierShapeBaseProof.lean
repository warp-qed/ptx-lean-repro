import Kernels.HopperMatmulParam.RawExecutionProof
import Common.Proof.Execution.Collectives.TmaProgramEventRules
import Common.Proof.Execution.Collectives.WgmmaInputShapeRules

namespace HopperMatmulParam
open PTX.Model
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768

abbrev ProgramMBarrierProperty := ProgramPoint → MBarrierRecord → Prop

/-- A proof-only invariant over actual program control events.
It is never added to execution semantics or consistency. -/
def ProgramMBarrierEventProperty (P : ProgramMBarrierProperty)
    (event : Event SymbolicByte) : Prop :=
  ∀ (point : ProgramPoint) (record : MBarrierRecord),
    event=⟨.program point,.mbarrier record⟩ → P point record

def ProgramMBarrierPropertyState (P : ProgramMBarrierProperty) (state : MachineState) : Prop :=
  ∀ event∈state.events,ProgramMBarrierEventProperty P event

variable {P : ProgramMBarrierProperty}

theorem control_property_nonbarrier (event : Event SymbolicByte)
    (other : ∀ record,event.kind≠.mbarrier record) :
    ProgramMBarrierEventProperty P event := by
  intro point record equal
  exact False.elim (other record (congrArg Event.kind equal))

theorem control_property_of_events_equal (first last : MachineState)
    (equal : last.events=first.events)
    (property : ProgramMBarrierPropertyState P first) :
    ProgramMBarrierPropertyState P last := by
  rw [ProgramMBarrierPropertyState,equal]
  exact property

theorem control_property_emit_kinds (p : Params) (thread : ThreadCoord (geometry p))
    (state : MachineState) (kinds : List (EventKind SymbolicByte))
    (property : ProgramMBarrierPropertyState P state)
    (other : ∀ kind∈kinds,∀ record,kind≠.mbarrier record) :
    ProgramMBarrierPropertyState P (state.emitKinds (geometry p) thread kinds) := by
  intro event member
  rcases List.mem_append.mp member with old | fresh
  · exact property event old
  · obtain ⟨⟨kind,slot⟩,inKinds,rfl⟩:=List.mem_map.mp fresh
    apply control_property_nonbarrier
    exact other kind (List.fst_mem_of_mem_zipIdx inKinds)

theorem control_property_after_tma (p : Params) (initial : InitialMemory) (thread : ThreadCoord (geometry p))
    (O : Oracle) (spec : Tma2DInstruction) (state next : MachineState)
    (property : ProgramMBarrierPropertyState P state)
    (success : state.evalTma2D (geometry p) thread (memory p initial) O spec=.ok next) :
    ProgramMBarrierPropertyState P next := by
  intro event member point record equal
  have origin : event.origin=.program point := by rw [equal]
  rcases MachineState.evalTma2D_program_events state next (geometry p) thread (memory p initial) O spec
      success event member point origin with old | ⟨issue,kind⟩
  · exact property event old point record equal
  · rw [equal] at kind
    cases kind

theorem control_property_after_multiply (p : Params) (initial : InitialMemory) (thread : ThreadCoord (geometry p))
    (O : Oracle) (state next : MachineState) (data : MachineState.WgmmaData multiplySpec)
    (property : ProgramMBarrierPropertyState P state)
    (valid : data.Valid state next (geometry p) thread (memory p initial) O) :
    ProgramMBarrierPropertyState P next := by
  intro event member point record equal
  have origin : event.origin=.program point := by rw [equal]
  rcases data.program_events state next (geometry p) thread (memory p initial) O valid event member point origin
      with old | operation | issue
  · exact property event old point record equal
  · rw [operation] at equal
    cases equal
  · rw [issue] at equal
    cases equal


/-- Exact program-side mbarrier record forms of this kernel.  This excludes
TMA-origin complete-tx records, which require a separate provenance proof. -/
inductive ProgramBarrierShape (p : Params) (thread : ThreadCoord (geometry p)) (point : ProgramPoint) :
    MBarrierRecord → Prop where
  | initialize (stage : Fin 2) (producer : producerFlag p thread=true)
      (identity : point=⟨(geometry p).threadId thread,8+stage.val,0,0⟩) : ProgramBarrierShape p thread point
      ⟨objectAddress p thread stage,.relaxed,.cta,.initialize .v0 1⟩
  | arrive (stage : Fin 2) (producer : producerFlag p thread=true)
      (identity : point=⟨(geometry p).threadId thread,point.instruction,0,0⟩) :
      ProgramBarrierShape p thread point
      ⟨objectAddress p thread stage,.release,.cta,.update (.arrive 1 false 2304 false) none⟩
  | wait (counter : BitVec 32) (success : Bool) : ProgramBarrierShape p thread point
      ⟨objectAddress p thread (stageIndex counter),.acquire,.cta,
        .wait ⟨.primary,.parity (phaseWord counter),success,none⟩⟩

abbrev barrierShapeProperty (p : Params) (thread : ThreadCoord (geometry p)) :
    ProgramMBarrierProperty := fun point record=>ProgramBarrierShape p thread point record

abbrev ProgramBarrierShapeState (p : Params) (thread : ThreadCoord (geometry p))
    (state : MachineState) : Prop :=
  ProgramMBarrierPropertyState (barrierShapeProperty p thread) state

theorem control_property_append (first last : MachineState)
    (point : ProgramPoint) (record : MBarrierRecord)
    (events : last.events=first.events++[⟨.program point,.mbarrier record⟩])
    (property : ProgramMBarrierPropertyState P first) (satisfied : P point record) :
    ProgramMBarrierPropertyState P last := by
  intro event member actualPoint actualRecord equal
  rw [events] at member
  rcases List.mem_append.mp member with old | fresh
  · exact property event old actualPoint actualRecord equal
  · have emitted:=List.mem_singleton.mp fresh
    have whole:=emitted.symm.trans equal
    have points:=EventOrigin.program.inj (congrArg Event.origin whole)
    have records:=EventKind.mbarrier.inj (congrArg Event.kind whole)
    cases points
    cases records
    exact satisfied

#print axioms control_property_append
#print axioms control_property_nonbarrier
#print axioms control_property_of_events_equal
#print axioms control_property_emit_kinds
#print axioms control_property_after_tma
#print axioms control_property_after_multiply
end HopperMatmulParam
