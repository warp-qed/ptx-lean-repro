import Kernels.HopperMatmulParam.RawExecutionProof
import Common.Proof.Execution.Collectives.TmaBarrierEventRules
import Common.Proof.Execution.Collectives.WgmmaBarrierEventRules

namespace HopperMatmulParam
open PTX.Model
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768

/-- This kernel's only nonprogram barrier effects are TMA release.cluster
complete-tx records. Their exact source/map/address is separately retained
by the evaluator provenance theorem; no phase identity is assumed here. -/
def CompletionBarrierRecord (record : MBarrierRecord) : Prop :=
  ∃ bytes,record.operation=.update (.completeTx bytes) none ∧
    record.semantics=.release ∧ record.scope=.cluster

def NonprogramBarrierEvent (event : Event SymbolicByte) : Prop :=
  ∀ (origin : EventOrigin) (record : MBarrierRecord),
    event=⟨origin,.mbarrier record⟩ → origin.programPoint=none →
      CompletionBarrierRecord record ∧ origin.asyncIdentity?.isSome

def NonprogramBarrierState (state : MachineState) : Prop :=
  ∀ event∈state.events,NonprogramBarrierEvent event

theorem nonprogram_barrier_of_events_equal (first last : MachineState)
    (equal : last.events=first.events) (property : NonprogramBarrierState first) :
    NonprogramBarrierState last := by
  rw [NonprogramBarrierState,equal]
  exact property

theorem nonprogram_barrier_emit_kinds (p : Params) (thread : ThreadCoord (geometry p))
    (state : MachineState) (kinds : List (EventKind SymbolicByte))
    (property : NonprogramBarrierState state) :
    NonprogramBarrierState (state.emitKinds (geometry p) thread kinds) := by
  intro event member origin record equal nonprogram
  rcases List.mem_append.mp member with old | fresh
  · exact property event old origin record equal nonprogram
  · obtain ⟨⟨kind,slot⟩,inKinds,rfl⟩:=List.mem_map.mp fresh
    have originEq:=congrArg Event.origin equal
    change EventOrigin.program _=origin at originEq
    rw [←originEq] at nonprogram
    cases nonprogram

theorem nonprogram_barrier_after_tma (p : Params) (initial : InitialMemory) (thread : ThreadCoord (geometry p))
    (O : Oracle) (spec : Tma2DInstruction) (state next : MachineState)
    (property : NonprogramBarrierState state)
    (success : state.evalTma2D (geometry p) thread (memory p initial) O spec=.ok next) :
    NonprogramBarrierState next := by
  intro event member origin record equal nonprogram
  have kind : event.kind=.mbarrier record := congrArg Event.kind equal
  rcases MachineState.evalTma2D_mbarrier_event_provenance state next (geometry p) thread (memory p initial)
      O spec success event member record kind with old | ⟨map,barrier,mapRead,barrierRead,completion⟩
  · exact property event old origin record equal nonprogram
  · have recordEq : record=
        ⟨barrier,.release,.cluster,.update (.completeTx map.transferBytes) none⟩ :=
      EventKind.mbarrier.inj (congrArg Event.kind (equal.symm.trans completion))
    rw [recordEq]
    refine ⟨⟨map.transferBytes,rfl,rfl,rfl⟩,?_⟩
    have originEq:=congrArg Event.origin (equal.symm.trans completion)
    dsimp only at originEq
    rw [originEq]
    rfl

theorem nonprogram_barrier_after_multiply (p : Params) (initial : InitialMemory) (thread : ThreadCoord (geometry p))
    (O : Oracle) (state next : MachineState) (data : MachineState.WgmmaData multiplySpec)
    (property : NonprogramBarrierState state)
    (valid : data.Valid state next (geometry p) thread (memory p initial) O) :
    NonprogramBarrierState next := by
  intro event member origin record equal nonprogram
  have old:=data.mbarrier_events state next (geometry p) thread (memory p initial) O valid event member record
    (congrArg Event.kind equal)
  exact property event old origin record equal nonprogram

#print axioms nonprogram_barrier_of_events_equal
#print axioms nonprogram_barrier_emit_kinds
#print axioms nonprogram_barrier_after_tma
#print axioms nonprogram_barrier_after_multiply
end HopperMatmulParam
