import Kernels.HopperMatmulParam.WitnessSelectedThreadProof
import Common.Proof.Execution.Collectives.TmaBarrierEventRules
import Common.Proof.Execution.Collectives.WgmmaBarrierEventRules
namespace HopperMatmulParam.Witness
open PTX.Model
set_option maxHeartbeats 6000000
set_option maxRecDepth 32768

def objectEvent? (event : Event SymbolicByte) : Option (Event SymbolicByte) :=
  match event.kind with | .mbarrier _=>some event | _=>none

def objectEvents (events : List (Event SymbolicByte)) : List (Event SymbolicByte) :=
  events.filterMap objectEvent?

theorem object_events_append (first last : List (Event SymbolicByte)) :
    objectEvents (first++last)=objectEvents first++objectEvents last :=
  List.filterMap_append

theorem object_events_empty_memory (events : List (Event SymbolicByte))
    (memory : ∀ event∈events,∃ operation,event.kind=.memory operation) :
    objectEvents events=[] := by
  apply List.filterMap_eq_nil_iff.mpr
  intro event member
  obtain ⟨operation,kind⟩:=memory event member
  simp [objectEvent?,kind]

theorem object_events_after_tma
    (p : Params) (initial : InitialMemory) (thread : ThreadCoord (geometry p))
    (O : Oracle) (spec : Tma2DInstruction) (state next : MachineState)
    (success : state.evalTma2D (geometry p) thread (memory p initial) O spec=.ok next) :
    ∃ (map : TensorMap2D) (barrier : ByteAddress),
      objectEvents next.events=objectEvents state.events++
        [⟨.asynchronous ((geometry p).threadId thread) state.instruction 0 (2*map.elements+1),
          .mbarrier ⟨barrier,.release,.cluster,.update (.completeTx map.transferBytes) none⟩⟩] := by
  obtain ⟨map,barrier,descriptor,effects,query,x,y,destination,firstDataQuery,
    mapRead,descriptorRead,data,events,queries⟩:=
    MachineState.evalTma2D_event_provenance state next (geometry p) thread (memory p initial) O spec success
  obtain ⟨raw,access,pointer,read,descriptorEq⟩:=
    MachineState.tensorMapRead_event_provenance state (geometry p) thread (memory p initial)
      spec map descriptor descriptorRead
  have empty:=object_events_empty_memory effects
    (MachineState.tma2DElements_effect_memory state (geometry p) thread (memory p initial) O
      spec map x y destination query effects data)
  refine ⟨map,barrier,?_⟩
  rw [events,object_events_append]
  simp only [tma2DEvents,object_events_append,empty]
  simp [objectEvents,objectEvent?,descriptorEq]

theorem object_events_after_multiply
    (p : Params) (initial : InitialMemory) (thread : ThreadCoord (geometry p))
    (O : Oracle) (state next : MachineState) (data : MachineState.WgmmaData multiplySpec)
    (valid : data.Valid state next (geometry p) thread (memory p initial) O) :
    objectEvents next.events=objectEvents state.events := by
  have aEmpty:=object_events_empty_memory data.a.events
    (MachineState.readWgmmaA_memory_events state (geometry p) thread (memory p initial) O
      multiplySpec data.a valid.aInputs)
  have bEmpty : objectEvents (data.bEvents state (geometry p) thread)=[] := by
    apply object_events_empty_memory
    intro event member
    obtain ⟨i,here,rfl⟩:=List.mem_map.mp member
    exact ⟨_,rfl⟩
  rw [valid.nextState,data.emitted_events]
  simp only [object_events_append,aEmpty,bEmpty]
  simp [objectEvents,objectEvent?,MachineState.WgmmaData.operation,MachineState.WgmmaData.issue]

theorem wait_trace_positive {p : Params} {thread : ThreadCoord (geometry p)}
    {O : Oracle} {counter : BitVec 32} {entry final : MachineState} {count : Nat}
    (trace : WaitTrace p thread O counter entry count final) : 2≤count := by
  cases trace <;> omega

theorem wait_trace_single_success {p : Params} {thread : ThreadCoord (geometry p)}
    {O : Oracle} {counter : BitVec 32} {entry final : MachineState} {count : Nat}
    (trace : WaitTrace p thread O counter entry count final) (single : count=2) :
    final=pollResult p thread counter true entry ∧ O entry.query=.scalar (.predicate true) := by
  cases trace with
  | success state answer=>exact ⟨rfl,answer⟩
  | retry state count final answer tail=>
    have lower:=wait_trace_positive tail
    omega

def selectedWaitEvent (p : Params) (thread : ThreadCoord (geometry p))
    (counter : BitVec 32) (entry : MachineState) : Event SymbolicByte :=
  ⟨.program ⟨(geometry p).threadId thread,(stagePrefix counter entry 8).instruction,0,0⟩,
    .mbarrier ⟨objectAddress p thread (stageIndex counter),.acquire,.cta,
      .wait ⟨.primary,.parity (phaseWord counter),true,none⟩⟩⟩

theorem selected_compute_object_events
    {p : Params} {initial : InitialMemory} {thread : ThreadCoord (geometry p)}
    {O : Oracle} {counter : BitVec 32} {entry : MachineState}
    (snapshot : ComputeSnapshot p initial thread O counter entry)
    (single : snapshot.steps=19) :
    objectEvents snapshot.final.events=
      objectEvents entry.events++[selectedWaitEvent p thread counter entry] := by
  have polls : snapshot.polls=2 := by unfold ComputeSnapshot.steps at single;omega
  have waited:=wait_trace_single_success snapshot.trace polls
  have stageEvents:=(stage_frame counter entry 8 (by decide)).2.2.2.2
  have descriptorEvents:=(descriptor_frame counter snapshot.waited 5 (by decide)).2.2.2.2
  change objectEvents (computedState p thread snapshot.issued).events=_
  have controls : objectEvents (computedState p thread snapshot.issued).events=
      objectEvents snapshot.issued.events := by
    simp [computedState,afterMultiplyBarrier,afterWaitGroup,afterCommit,
      MachineState.emitKinds,MachineState.advance,objectEvents,List.filterMap_append,objectEvent?]
  rw [controls,object_events_after_multiply p initial thread O _ _ snapshot.data snapshot.valid,
    descriptorEvents,waited.1]
  simp [pollResult,waitResult,MachineState.advance,objectEvents,List.filterMap_append,
    objectEvent?,stageEvents,selectedWaitEvent]

#print axioms object_events_after_tma
#print axioms object_events_after_multiply
#print axioms selected_compute_object_events
end HopperMatmulParam.Witness
