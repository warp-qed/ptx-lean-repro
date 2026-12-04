import Kernels.HopperMatmul.SourceArrivalBaseProof
namespace HopperMatmul
open PTX.Model
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768

def sourceArrivalAt (p : Params) (thread : ThreadCoord (geometry p))
    (stage : Fin 2) (instruction : Nat) : ProgramPoint×MBarrierRecord :=
  (⟨(geometry p).threadId thread,instruction,0,0⟩,
    ⟨objectAddress p thread stage,.release,.cta,.update (.arrive 1 false 2304 false) none⟩)

theorem source_arrivals_parameter_result (p : Params) (thread : ThreadCoord (geometry p))
    (state : MachineState) (slot : ParameterSlot) (value : Scalar)
    (encoded : EncodedScalar) (size : encoded.size=slotSize slot) :
    sourceArrivals (parameterResult p thread state slot value encoded size).events=
      sourceArrivals state.events := by
  simp [parameterResult,MachineState.emitMemory,MachineState.advance,MachineState.write,
    source_arrivals_append,sourceArrivals,sourceArrival?]

theorem complete_parameter_source_arrivals (p : Params) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (steps : Nat)
    (complete : (runState p profile thread O steps).status=.exited) :
    ∀ count,count≤4 → sourceArrivals (runState p profile thread O count).events=[] := by
  intro count bound
  induction count with
  | zero=>rfl
  | succ count ih=>
    let slot : ParameterSlot:=⟨count,by omega⟩
    have facts:=complete_parameter_prefix p profile thread O steps complete (count+1) bound
    obtain ⟨next,evaluation,runNext⟩:=facts.2.2.2.2 slot (by change count<count+1;omega)
    obtain ⟨value,encoded,size,answer,typed,encoding,nextEq⟩:=
      successful_parameter_load p thread (runState p profile thread O count) next slot O evaluation
    change runState p profile thread O (count+1)=next at runNext
    rw [runNext,nextEq,source_arrivals_parameter_result]
    exact ih (by omega)

theorem source_arrivals_prefill_entry (p : Params) (thread : ThreadCoord (geometry p))
    (state : MachineState) :
    sourceArrivals (prefillEntry p thread state).events=sourceArrivals state.events := by
  cases flag : producerFlag p thread <;>
    simp [prefillEntry,afterFirstBarrier,firstBarrierState,publishedInit,initialized,
      initResult,afterProducerGuard,afterProducerCompare,afterThreadIndex,flag,
      MachineState.emitKinds,MachineState.advance,MachineState.write,
      sourceArrivals,List.filterMap_append,sourceArrival?]

theorem source_arrivals_expect (p : Params) (thread : ThreadCoord (geometry p))
    (stage : Fin 2) (state : MachineState) :
    sourceArrivals (expectResult p thread stage state).events=
      sourceArrivals state.events++[sourceArrivalAt p thread stage state.instruction] := by
  simp [expectResult,MachineState.advance,source_arrivals_append,
    sourceArrivals,sourceArrival?,sourceArrivalAt]

/-- Full ordered prefill arrivals, including their actual dynamic instruction
numbers. The nonproducer contributes none; TMA contributes no extra arrives. -/
theorem PrefillData.source_arrivals {p : Params} {thread : ThreadCoord (geometry p)}
    {O : Oracle} {entry final : MachineState}
    (data : PrefillData p thread O entry final) :
    sourceArrivals final.events=sourceArrivals entry.events++
      if producerFlag p thread then
        [sourceArrivalAt p thread 0 entry.instruction,
         sourceArrivalAt p thread 1 (entry.instruction+3)]
      else [] := by
  rcases data with ⟨flag,a0,b0,a1,da0,db0,da1,db1⟩ | ⟨flag,equal⟩
  · have clock : b0.instruction=entry.instruction+3 := by
      rw [db0.instruction,da0.instruction]
      change (entry.instruction+1)+1+1=entry.instruction+3
      omega
    rw [source_arrivals_after_tma p thread O _ _ _ db1.evaluation,
      source_arrivals_after_tma p thread O _ _ _ da1.evaluation,
      source_arrivals_expect,
      source_arrivals_after_tma p thread O _ _ _ db0.evaluation,
      source_arrivals_after_tma p thread O _ _ _ da0.evaluation,
      source_arrivals_expect,clock]
    simp [flag,List.append_assoc]
  · rw [equal]
    simp [flag]

theorem source_arrivals_loop_ready (p : Params) (thread : ThreadCoord (geometry p))
    (state : MachineState) :
    sourceArrivals (loopReady p thread state).events=sourceArrivals state.events := by
  have frame:=(loop_init_frame state 5 (by decide)).2.2.2.2
  change sourceArrivals (((loopInitPrefix state 5).emitKinds (geometry p) thread [_]).advance).events=_
  simp only [MachineState.advance,MachineState.emitKinds,source_arrivals_append]
  simp [sourceArrivals,sourceArrival?,frame]

theorem prefill_entry_producer_clock (p : Params) (thread : ThreadCoord (geometry p))
    (state : MachineState) (producer : producerFlag p thread=true) :
    (prefillEntry p thread state).instruction=state.instruction+8 := by
  simp [prefillEntry,afterFirstBarrier,firstBarrierState,publishedInit,initialized,
    initResult,afterProducerGuard,afterProducerCompare,afterThreadIndex,producer,
    MachineState.emitKinds,MachineState.advance,MachineState.write]

/-- The actual source ABI and control prefix give the exact two prefill
arrivals at dynamic instructions 13 and 16. No correct-parameter oracle or
memory-law assumption is used. -/
theorem EntrySnapshot.source_arrivals {p : Params} {profile : MachineProfile}
    {thread : ThreadCoord (geometry p)} {O : Oracle} (snapshot : EntrySnapshot p profile thread O)
    (steps : Nat) (complete : (runState p profile thread O steps).status=.exited) :
    sourceArrivals snapshot.ready.events=
      if producerFlag p thread then
        [sourceArrivalAt p thread 0 13,sourceArrivalAt p thread 1 16] else [] := by
  rw [EntrySnapshot.ready,source_arrivals_loop_ready,snapshot.prefillData.source_arrivals,
    source_arrivals_prefill_entry,complete_parameter_source_arrivals p profile thread O steps complete 4 (by decide)]
  cases flag : producerFlag p thread
  · simp [flag]
  · have clock:=prefill_entry_producer_clock p thread (runState p profile thread O 4) flag
    have parameterClock:=(complete_parameter_prefix p profile thread O steps complete 4 (by decide)).2.2.2.1
    have exactClock : (prefillEntry p thread (runState p profile thread O 4)).instruction=13 := by
      rw [clock,parameterClock]
    simp [flag,exactClock]

#print axioms source_arrivals_parameter_result
#print axioms complete_parameter_source_arrivals
#print axioms source_arrivals_prefill_entry
#print axioms source_arrivals_expect
#print axioms PrefillData.source_arrivals
#print axioms source_arrivals_loop_ready
#print axioms prefill_entry_producer_clock
#print axioms EntrySnapshot.source_arrivals
end HopperMatmul
