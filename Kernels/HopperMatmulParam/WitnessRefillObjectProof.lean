import Kernels.HopperMatmulParam.WitnessObjectProjectionProof
namespace HopperMatmulParam.Witness
open PTX.Model
set_option maxHeartbeats 6000000
set_option maxRecDepth 32768

def expectedObjectEvent (p : Params) (thread : ThreadCoord (geometry p))
    (stage : Fin 2) (state : MachineState) : Event SymbolicByte :=
  ⟨.program ⟨(geometry p).threadId thread,state.instruction,0,0⟩,
    .mbarrier ⟨objectAddress p thread stage,.release,.cta,
      .update (.arrive 1 false 2304 false) none⟩⟩

def copyObjectEvent (p : Params) (thread : ThreadCoord (geometry p))
    (clock : Nat) (map : TensorMap2D) (barrier : ByteAddress) : Event SymbolicByte :=
  ⟨.asynchronous ((geometry p).threadId thread) clock 0 (2*map.elements+1),
    .mbarrier ⟨barrier,.release,.cluster,.update (.completeTx map.transferBytes) none⟩⟩

theorem object_events_expect (p : Params) (thread : ThreadCoord (geometry p))
    (stage : Fin 2) (state : MachineState) :
    objectEvents (expectResult p thread stage state).events=
      objectEvents state.events++[expectedObjectEvent p thread stage state] := by
  simp [expectResult,MachineState.advance,objectEvents,List.filterMap_append,
    objectEvent?,expectedObjectEvent]

theorem object_events_refill_dispatch (counter tripCount : BitVec 32)
    (producer : Bool) (state : MachineState) :
    objectEvents (refillDispatch counter tripCount producer state).events=
      objectEvents state.events := by
  cases flag : refillFlag counter tripCount <;> cases producer <;>
    simp [refillDispatch,refillCoordinate,refillProducerBranch,refillRangeBranch,
      refillCompare,refillAdd,flag,MachineState.write,MachineState.advance]

/-- Exact actual additions in the refill branch. TMA map/object identities
remain attached to the REAL transfer snapshots for subsequent ABI recovery;
the event list is derived, never assumed as a protocol premise. -/
inductive RefillObjectLog (p : Params) (initial : InitialMemory)
    (thread : ThreadCoord (geometry p)) (O : Oracle)
    (counter tripCount : BitVec 32) (producer : Bool)
    (state final : MachineState) : List (Event SymbolicByte) → Prop where
  | inactive (flag : (refillFlag counter tripCount && producer)=false)
      (same : final=refillDispatch counter tripCount producer state) :
      RefillObjectLog p initial thread O counter tripCount producer state final []
  | active (flag : (refillFlag counter tripCount && producer)=true)
      (first second : MachineState)
      (firstEq : first=expectResult p thread (stageIndex counter)
        (refillDispatch counter tripCount producer state))
      (a : TmaTransfer p initial thread O (refillTmaSpec 0) first second)
      (b : TmaTransfer p initial thread O (refillTmaSpec 1) second final)
      (mapA mapB : TensorMap2D) (barrierA barrierB : ByteAddress)
      (aEvents : objectEvents second.events=objectEvents first.events++
        [copyObjectEvent p thread first.instruction mapA barrierA])
      (bEvents : objectEvents final.events=objectEvents second.events++
        [copyObjectEvent p thread second.instruction mapB barrierB]) :
      RefillObjectLog p initial thread O counter tripCount producer state final
        [expectedObjectEvent p thread (stageIndex counter)
            (refillDispatch counter tripCount producer state),
          copyObjectEvent p thread first.instruction mapA barrierA,
          copyObjectEvent p thread second.instruction mapB barrierB]

theorem refill_object_log_exists
    {p : Params} {initial : InitialMemory} {thread : ThreadCoord (geometry p)}
    {O : Oracle} {counter tripCount : BitVec 32} {producer : Bool}
    {state final : MachineState}
    (data : RefillData p initial thread O counter tripCount producer state final) :
    ∃ added,RefillObjectLog p initial thread O counter tripCount producer state final added ∧
      objectEvents final.events=objectEvents state.events++added := by
  rcases data with ⟨flag,first,second,firstEq,a,b⟩ | ⟨flag,same⟩
  · obtain ⟨mapA,barrierA,aEvents⟩:=object_events_after_tma p initial thread O _ _ _ a.evaluation
    obtain ⟨mapB,barrierB,bEvents⟩:=object_events_after_tma p initial thread O _ _ _ b.evaluation
    refine ⟨_,.active flag first second firstEq a b mapA mapB barrierA barrierB aEvents bEvents,?_⟩
    rw [bEvents,aEvents,firstEq,object_events_expect,object_events_refill_dispatch]
    simp only [List.append_assoc,List.singleton_append]
    rfl
  · refine ⟨[],.inactive flag same,?_⟩
    rw [same,object_events_refill_dispatch,List.append_nil]

structure ObjectIteration where
  counter : BitVec 32
  clock : Nat
  refills : List (Event SymbolicByte)

def ObjectIteration.events (p : Params) (thread : ThreadCoord (geometry p))
    (iteration : ObjectIteration) : List (Event SymbolicByte) :=
  [⟨.program ⟨(geometry p).threadId thread,iteration.clock,0,0⟩,
    .mbarrier ⟨objectAddress p thread (stageIndex iteration.counter),.acquire,.cta,
      .wait ⟨.primary,.parity (phaseWord iteration.counter),true,none⟩⟩⟩]++iteration.refills

theorem selected_iteration_object_events
    {p : Params} {initial : InitialMemory} {profile : MachineProfile}
    {thread : ThreadCoord (geometry p)} {O : Oracle} {index : Nat}
    {counter tripCount : BitVec 32} {producer : Bool} {entry : MachineState}
    (snapshot : IterationSnapshot p initial profile thread O index counter tripCount producer entry)
    (single : snapshot.computed.steps=19) :
    ∃ added,RefillObjectLog p initial thread O counter tripCount producer
        snapshot.computed.final snapshot.refilled added ∧
      objectEvents snapshot.final.events=objectEvents entry.events++
        (ObjectIteration.mk counter (stagePrefix counter entry 8).instruction added).events p thread := by
  obtain ⟨added,log,refill⟩:=refill_object_log_exists snapshot.refillData
  refine ⟨added,log,?_⟩
  have backedge : snapshot.final.events=snapshot.refilled.events := by
    cases flag : loopFlag counter tripCount <;>
      simp [IterationSnapshot.final,loopBackedge,loopCompare,loopIncrement,flag,
        MachineState.advance,MachineState.write]
  rw [backedge,refill,selected_compute_object_events snapshot.computed single,List.append_assoc]
  rfl

#print axioms refill_object_log_exists
#print axioms selected_iteration_object_events
end HopperMatmulParam.Witness
