import Kernels.HopperMatmulParam.WitnessRefillObjectProof
namespace HopperMatmulParam.Witness
open PTX.Model
set_option maxHeartbeats 6000000
set_option maxRecDepth 32768

def initialObjectEvents (p : Params) (thread : ThreadCoord (geometry p))
    (state : MachineState) : List (Event SymbolicByte) :=
  [⟨.program ⟨(geometry p).threadId thread,(afterProducerGuard p thread state).instruction,0,0⟩,
    .mbarrier ⟨objectAddress p thread 0,.relaxed,.cta,.initialize .v0 1⟩⟩,
   ⟨.program ⟨(geometry p).threadId thread,(afterProducerGuard p thread state).instruction+1,0,0⟩,
    .mbarrier ⟨objectAddress p thread 1,.relaxed,.cta,.initialize .v0 1⟩⟩]

theorem object_events_fixed_entry (p : Params) (thread : ThreadCoord (geometry p)) :
    objectEvents (fixedEntry p thread).events=[] := by
  simp [fixedEntry,descriptorEntry,descriptorParameterResult,scalarParameterResult,
    MachineState.emitMemory,MachineState.advance,MachineState.write,MachineState.initial,
    objectEvents,objectEvent?]

theorem object_events_prefill_entry (p : Params) (thread : ThreadCoord (geometry p))
    (state : MachineState) :
    objectEvents (prefillEntry p thread state).events=objectEvents state.events++
      (if producerFlag p thread then initialObjectEvents p thread state else []) := by
  cases flag : producerFlag p thread <;>
    simp [prefillEntry,afterFirstBarrier,firstBarrierState,publishedInit,initialized,initResult,
      afterProducerGuard,afterProducerCompare,afterThreadIndex,flag,
      MachineState.emitKinds,MachineState.write,MachineState.advance,
      objectEvents,List.filterMap_append,objectEvent?,initialObjectEvents]

theorem object_events_loop_ready (p : Params) (thread : ThreadCoord (geometry p))
    (state : MachineState) :
    objectEvents (loopReady p thread state).events=objectEvents state.events := by
  have frame:=(loop_init_frame state 5 (by decide)).2.2.2.2
  simp [loopReady,MachineState.emitKinds,MachineState.advance,frame,
    objectEvents,List.filterMap_append,objectEvent?]

/-- All actual prefill control effects, retaining all four transfer snapshots
and their actual maps/objects for the same by-value source execution. -/
inductive PrefillObjectLog (p : Params) (initial : InitialMemory)
    (thread : ThreadCoord (geometry p)) (O : Oracle)
    (entry final : MachineState) : List (Event SymbolicByte) → Prop where
  | inactive (flag : producerFlag p thread=false) (same : final=entry) :
      PrefillObjectLog p initial thread O entry final []
  | active (flag : producerFlag p thread=true)
      (a0 b0 a1 : MachineState)
      (da0 : TmaTransfer p initial thread O (initialTmaSpec 0 0) (expectResult p thread 0 entry) a0)
      (db0 : TmaTransfer p initial thread O (initialTmaSpec 0 1) a0 b0)
      (da1 : TmaTransfer p initial thread O (initialTmaSpec 1 0) (expectResult p thread 1 b0) a1)
      (db1 : TmaTransfer p initial thread O (initialTmaSpec 1 1) a1 final)
      (maps : Fin 4 → TensorMap2D) (objects : Fin 4 → ByteAddress)
      (a0Events : objectEvents a0.events=objectEvents (expectResult p thread 0 entry).events++
        [copyObjectEvent p thread (expectResult p thread 0 entry).instruction (maps 0) (objects 0)])
      (b0Events : objectEvents b0.events=objectEvents a0.events++
        [copyObjectEvent p thread a0.instruction (maps 1) (objects 1)])
      (a1Events : objectEvents a1.events=objectEvents (expectResult p thread 1 b0).events++
        [copyObjectEvent p thread (expectResult p thread 1 b0).instruction (maps 2) (objects 2)])
      (b1Events : objectEvents final.events=objectEvents a1.events++
        [copyObjectEvent p thread a1.instruction (maps 3) (objects 3)]) :
      PrefillObjectLog p initial thread O entry final
        [expectedObjectEvent p thread 0 entry,
         copyObjectEvent p thread (expectResult p thread 0 entry).instruction (maps 0) (objects 0),
         copyObjectEvent p thread a0.instruction (maps 1) (objects 1),
         expectedObjectEvent p thread 1 b0,
         copyObjectEvent p thread (expectResult p thread 1 b0).instruction (maps 2) (objects 2),
         copyObjectEvent p thread a1.instruction (maps 3) (objects 3)]

theorem prefill_object_log_exists
    {p : Params} {initial : InitialMemory} {thread : ThreadCoord (geometry p)} {O : Oracle}
    {entry final : MachineState} (data : PrefillData p initial thread O entry final) :
    ∃ added,PrefillObjectLog p initial thread O entry final added ∧
      objectEvents final.events=objectEvents entry.events++added := by
  rcases data with ⟨flag,a0,b0,a1,da0,db0,da1,db1⟩ | ⟨flag,same⟩
  · obtain ⟨map0,object0,event0⟩:=object_events_after_tma p initial thread O _ _ _ da0.evaluation
    obtain ⟨map1,object1,event1⟩:=object_events_after_tma p initial thread O _ _ _ db0.evaluation
    obtain ⟨map2,object2,event2⟩:=object_events_after_tma p initial thread O _ _ _ da1.evaluation
    obtain ⟨map3,object3,event3⟩:=object_events_after_tma p initial thread O _ _ _ db1.evaluation
    let maps : Fin 4 → TensorMap2D:=![map0,map1,map2,map3]
    let objects : Fin 4 → ByteAddress:=![object0,object1,object2,object3]
    refine ⟨_,.active flag a0 b0 a1 da0 db0 da1 db1 maps objects event0 event1 event2 event3,?_⟩
    rw [event3,event2,object_events_expect,event1,event0,object_events_expect]
    simp only [List.append_assoc,List.singleton_append]
    rfl
  · refine ⟨[],.inactive flag same,?_⟩
    rw [same,List.append_nil]

#print axioms object_events_prefill_entry
#print axioms prefill_object_log_exists
end HopperMatmulParam.Witness
