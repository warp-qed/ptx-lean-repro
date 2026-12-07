import Kernels.HopperMatmulParam.WitnessFixedObjectCopyProof
import Kernels.HopperMatmulParam.WitnessRefillObjectProof
import Kernels.HopperMatmulParam.DescriptorRegisterProof
namespace HopperMatmulParam.Witness
open PTX.Model
set_option maxHeartbeats 6000000
set_option maxRecDepth 32768

def canonicalRefillObjectEvents (p : Params) (thread : ThreadCoord (geometry p))
    (counter tripCount : BitVec 32) (producer : Bool) (state : MachineState) :
    List (Event SymbolicByte) :=
  if refillFlag counter tripCount && producer then
    let dispatch:=refillDispatch counter tripCount producer state
    [expectedObjectEvent p thread (stageIndex counter) dispatch,
     copyObjectEvent p thread (dispatch.instruction+1) (inputMap p 0)
       (objectAddress p thread (stageIndex counter)),
     copyObjectEvent p thread (dispatch.instruction+2) (inputMap p 1)
       (objectAddress p thread (stageIndex counter))]
  else []

/-- Actual refill effects with the fixed host descriptor and actual stage
operand recovered. The completion byte counts/objects now come from source
operands, rather than unconstrained fields of a projected event inventory. -/
theorem original_refill_object_events
    (p : Params) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (thread : ThreadCoord (geometry p)) (O : Oracle)
    (counter tripCount : BitVec 32) (producer : Bool) (state final : MachineState)
    (data : RefillData p initial thread O counter tripCount producer state final)
    (maps : DescriptorRegisters p state)
    (barrier : state.registers 13=some (.bits 32 (barrierWord counter))) :
    objectEvents final.events=objectEvents state.events++
      canonicalRefillObjectEvents p thread counter tripCount producer state := by
  have dispatchMaps : DescriptorRegisters p (refillDispatch counter tripCount producer state) := by
    intro role
    have bound:=role.isLt
    exact (HopperMatmulParam.refill_dispatch_register_frame counter tripCount producer state (20+role.val)
      (by fin_cases role <;> decide) (by fin_cases role <;> decide) (by fin_cases role <;> decide)).trans (maps role)
  have dispatchBarrier : (refillDispatch counter tripCount producer state).registers 13=
      some (.bits 32 (barrierWord counter)) :=
    (HopperMatmulParam.refill_dispatch_register_frame counter tripCount producer state 13
      (by decide) (by decide) (by decide)).trans barrier
  rcases data with ⟨active,first,second,firstEq,dataA,dataB⟩ | ⟨inactive,same⟩
  · have firstMaps : DescriptorRegisters p first := by
      rw [firstEq];exact dispatchMaps
    have firstBarrier : first.registers 13=some (.bits 32 (barrierWord counter)) := by
      rw [firstEq];exact dispatchBarrier
    have secondMaps:=DescriptorRegisters.of_registers firstMaps dataA.registers
    have secondBarrier : second.registers 13=some (.bits 32 (barrierWord counter)) :=
      (congrFun dataA.registers 13).trans firstBarrier
    have pointerA : first.memoryPointer (geometry p) thread (refillTmaSpec 0).barrier=
        .ok (barrierPointer (stageIndex counter)) := by
      simp [refillTmaSpec,MachineState.memoryPointer,MachineState.operand,MachineState.pointerBits,
        firstBarrier,(stage_pointers counter).2.2,pure,Except.pure,bind,Except.bind]
    have pointerB : second.memoryPointer (geometry p) thread (refillTmaSpec 1).barrier=
        .ok (barrierPointer (stageIndex counter)) := by
      simp [refillTmaSpec,MachineState.memoryPointer,MachineState.operand,MachineState.pointerBits,
        secondBarrier,(stage_pointers counter).2.2,pure,Except.pure,bind,Except.bind]
    have eventA:=fixed_copy_object_events p initial a b pre thread O (refillTmaSpec 0)
      first second dataA 0 (stageIndex counter)
      (refill_tma_descriptor_pointer p thread first firstMaps 0) rfl pointerA
    have eventB:=fixed_copy_object_events p initial a b pre thread O (refillTmaSpec 1)
      second final dataB 1 (stageIndex counter)
      (refill_tma_descriptor_pointer p thread second secondMaps 1) rfl pointerB
    have firstClock : first.instruction=(refillDispatch counter tripCount producer state).instruction+1 := by
      rw [firstEq];rfl
    have secondClock : second.instruction=(refillDispatch counter tripCount producer state).instruction+2 := by
      rw [dataA.instruction,firstClock]
    rw [eventB,eventA]
    have firstEvents:=congrArg (fun s : MachineState=>objectEvents s.events) firstEq
    rw [firstEvents,object_events_expect,object_events_refill_dispatch,firstClock,secondClock]
    simp only [canonicalRefillObjectEvents,active,↓reduceIte,List.append_assoc,List.singleton_append]
    rfl
  · rw [same,object_events_refill_dispatch]
    simp only [canonicalRefillObjectEvents,inactive,Bool.false_eq_true,↓reduceIte,List.append_nil]

#print axioms original_refill_object_events
end HopperMatmulParam.Witness
