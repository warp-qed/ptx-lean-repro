import Kernels.HopperMatmulParam.WitnessLoopObjectProof
import Kernels.HopperMatmulParam.WitnessOriginalRefillObjectProof
import Kernels.HopperMatmulParam.MapRegisterFrameProof
import Kernels.HopperMatmulParam.SourceTmaCompletionProof
namespace HopperMatmulParam.Witness
open PTX.Model
set_option maxHeartbeats 6000000
set_option maxRecDepth 32768

theorem refill_object_log_projection
    {p : Params} {initial : InitialMemory} {thread : ThreadCoord (geometry p)}
    {O : Oracle} {counter tripCount : BitVec 32} {producer : Bool}
    {state final : MachineState} {added : List (Event SymbolicByte)}
    (log : RefillObjectLog p initial thread O counter tripCount producer state final added) :
    objectEvents final.events=objectEvents state.events++added := by
  cases log with
  | inactive flag same=>rw [same,object_events_refill_dispatch,List.append_nil]
  | active flag first second firstEq a b mapA mapB barrierA barrierB aEvents bEvents=>
    rw [bEvents,aEvents,firstEq,object_events_expect,object_events_refill_dispatch]
    simp only [List.append_assoc,List.singleton_append]
    rfl

/-- Each actual loop block's refill list has the source's actual fixed maps,
stage object, and byte counts. This recovers facts from the retained actual
snapshot; they are not extra fields of CandidateConstraints or Pre. -/
theorem object_iteration_original_refill
    (p : Params) (initial : InitialMemory) (profile : MachineProfile)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (thread : ThreadCoord (geometry p)) (O : Oracle)
    (tripCount : BitVec 32) (producer : Bool) (iteration : ObjectIteration)
    (actual : ObjectIterationSource p initial profile thread O tripCount producer iteration) :
    ∃ (index : Nat) (entry : MachineState)
      (snapshot : IterationSnapshot p initial profile thread O index
        iteration.counter tripCount producer entry),
      snapshot.computed.steps=19 ∧
      iteration.clock=(stagePrefix iteration.counter entry 8).instruction ∧
      iteration.refills=canonicalRefillObjectEvents p thread iteration.counter tripCount producer
        snapshot.computed.final := by
  obtain ⟨index,entry,snapshot,maps,single,clock,log⟩:=actual
  have computedMaps : DescriptorRegisters p snapshot.computed.final :=
    fun role=>(snapshot.computed.map_register role).trans (maps role)
  have normalized:=original_refill_object_events p initial a b pre thread O
    iteration.counter tripCount producer snapshot.computed.final snapshot.refilled
      snapshot.refillData computedMaps snapshot.computed.tma_barrier_register
  have projected:=refill_object_log_projection log
  exact ⟨index,entry,snapshot,single,clock,List.append_cancel_left (projected.symm.trans normalized)⟩

#print axioms object_iteration_original_refill
end HopperMatmulParam.Witness
