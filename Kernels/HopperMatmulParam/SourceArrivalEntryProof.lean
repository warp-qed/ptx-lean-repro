import Kernels.HopperMatmulParam.SourceArrivalBaseProof
namespace HopperMatmulParam
open PTX.Model
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768

def sourceArrivalAt (p : Params) (thread : ThreadCoord (geometry p))
    (stage : Fin 2) (instruction : Nat) : ProgramPoint×MBarrierRecord :=
  (⟨(geometry p).threadId thread,instruction,0,0⟩,
    ⟨objectAddress p thread stage,.release,.cta,.update (.arrive 1 false 2304 false) none⟩)

theorem source_arrivals_fixed_entry (p : Params) (thread : ThreadCoord (geometry p)) :
    sourceArrivals (fixedEntry p thread).events=[]:=by
  simp [fixedEntry,descriptorEntry,descriptorParameterResult,scalarParameterResult,
    MachineState.emitMemory,MachineState.advance,MachineState.write,MachineState.initial,
    sourceArrivals,sourceArrival?]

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
theorem PrefillData.source_arrivals {p : Params} {initial : InitialMemory} {thread : ThreadCoord (geometry p)}
    {O : Oracle} {entry final : MachineState}
    (data : PrefillData p initial thread O entry final) :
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
    rw [source_arrivals_after_tma p initial thread O _ _ _ db1.evaluation,
      source_arrivals_after_tma p initial thread O _ _ _ da1.evaluation,
      source_arrivals_expect,
      source_arrivals_after_tma p initial thread O _ _ _ db0.evaluation,
      source_arrivals_after_tma p initial thread O _ _ _ da0.evaluation,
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
theorem EntrySnapshot.source_arrivals {p : Params} {initial : InitialMemory} {profile : MachineProfile}
    {thread : ThreadCoord (geometry p)} {O : Oracle}
    (matrixA : Matrix 64 (inner p)) (matrixB : Matrix (inner p) 8) (pre : Pre p initial matrixA matrixB)
    (snapshot : EntrySnapshot p initial profile thread O)
    (steps : Nat) (complete : (runState p profile initial thread O steps).status=.exited) :
    sourceArrivals snapshot.ready.events=
      if producerFlag p thread then
        [sourceArrivalAt p thread 0 13,sourceArrivalAt p thread 1 16] else [] := by
  have fixed:=actual_fixed_entry p profile initial matrixA matrixB pre thread O
  change runState p profile initial thread O 4=fixedEntry p thread at fixed
  have parameterClock : (runState p profile initial thread O 4).instruction=5:=by rw [fixed];rfl
  have parameterPC : (runState p profile initial thread O 4).pc=4:=by rw [fixed];rfl
  rw [EntrySnapshot.ready,source_arrivals_loop_ready,snapshot.prefillData.source_arrivals,
    source_arrivals_prefill_entry,fixed,source_arrivals_fixed_entry p thread]
  cases flag : producerFlag p thread
  · simp [flag]
  · have clock:=prefill_entry_producer_clock p thread (fixedEntry p thread) flag
    have exactClock : (prefillEntry p thread (fixedEntry p thread)).instruction=13 := by
      rw [clock]
      rfl
    simp [flag,exactClock]

#print axioms source_arrivals_fixed_entry
#print axioms source_arrivals_prefill_entry
#print axioms source_arrivals_expect
#print axioms PrefillData.source_arrivals
#print axioms source_arrivals_loop_ready
#print axioms prefill_entry_producer_clock
#print axioms EntrySnapshot.source_arrivals
end HopperMatmulParam
