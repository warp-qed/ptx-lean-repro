import Kernels.HopperMatmulParam.WitnessFixedObjectCopyProof
import Kernels.HopperMatmulParam.WitnessPrefillObjectProof
import Kernels.HopperMatmulParam.DescriptorRegisterProof
namespace HopperMatmulParam.Witness
open PTX.Model
set_option maxHeartbeats 6000000
set_option maxRecDepth 32768

def expectObjectAt (p : Params) (thread : ThreadCoord (geometry p))
    (stage : Fin 2) (clock : Nat) : Event SymbolicByte :=
  ⟨.program ⟨(geometry p).threadId thread,clock,0,0⟩,
    .mbarrier ⟨objectAddress p thread stage,.release,.cta,
      .update (.arrive 1 false 2304 false) none⟩⟩

def canonicalPrefillObjectEvents (p : Params) (thread : ThreadCoord (geometry p))
    (clock : Nat) : List (Event SymbolicByte) :=
  [expectObjectAt p thread 0 clock,
   copyObjectEvent p thread (clock+1) (inputMap p 0) (objectAddress p thread 0),
   copyObjectEvent p thread (clock+2) (inputMap p 1) (objectAddress p thread 0),
   expectObjectAt p thread 1 (clock+3),
   copyObjectEvent p thread (clock+4) (inputMap p 0) (objectAddress p thread 1),
   copyObjectEvent p thread (clock+5) (inputMap p 1) (objectAddress p thread 1)]

theorem initial_copy_barrier_pointer (p : Params) (thread : ThreadCoord (geometry p))
    (state : MachineState) (stage role : Fin 2) :
    state.memoryPointer (geometry p) thread (initialTmaSpec stage role).barrier=
      .ok (barrierPointer stage) := by
  simp [initialTmaSpec,MachineState.memoryPointer,MachineState.operand,MachineState.pointerBits,
    pure,Except.pure,bind,Except.bind]

theorem original_prefill_object_events
    (p : Params) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (entry final : MachineState)
    (data : PrefillData p initial thread O entry final) (maps : DescriptorRegisters p entry) :
    objectEvents final.events=objectEvents entry.events++
      (if producerFlag p thread then canonicalPrefillObjectEvents p thread entry.instruction else []) := by
  rcases data with ⟨active,a0,b0,a1,da0,db0,da1,db1⟩ | ⟨inactive,same⟩
  · have a0Maps:=DescriptorRegisters.of_registers maps da0.registers
    have b0Maps:=DescriptorRegisters.of_registers a0Maps db0.registers
    have a1Maps:=DescriptorRegisters.of_registers b0Maps da1.registers
    have event0:=fixed_copy_object_events p initial a b pre thread O (initialTmaSpec 0 0)
      _ a0 da0 0 0 (initial_tma_descriptor_pointer p thread _ maps 0 0) rfl
      (initial_copy_barrier_pointer p thread _ 0 0)
    have event1:=fixed_copy_object_events p initial a b pre thread O (initialTmaSpec 0 1)
      a0 b0 db0 1 0 (initial_tma_descriptor_pointer p thread _ a0Maps 0 1) rfl
      (initial_copy_barrier_pointer p thread _ 0 1)
    have event2:=fixed_copy_object_events p initial a b pre thread O (initialTmaSpec 1 0)
      _ a1 da1 0 1 (initial_tma_descriptor_pointer p thread _ b0Maps 1 0) rfl
      (initial_copy_barrier_pointer p thread _ 1 0)
    have event3:=fixed_copy_object_events p initial a b pre thread O (initialTmaSpec 1 1)
      a1 final db1 1 1 (initial_tma_descriptor_pointer p thread _ a1Maps 1 1) rfl
      (initial_copy_barrier_pointer p thread _ 1 1)
    have clock0 : a0.instruction=entry.instruction+2 := by
      simpa only [expectResult,MachineState.advance,Nat.add_assoc] using da0.instruction
    have clock1 : b0.instruction=entry.instruction+3 := by rw [db0.instruction,clock0]
    have clock2 : a1.instruction=entry.instruction+5 := by
      rw [da1.instruction]
      change b0.instruction+1+1=_
      rw [clock1]
    rw [event3,event2,object_events_expect,event1,event0,object_events_expect]
    simp [active,canonicalPrefillObjectEvents,copyObjectEvent,expectedObjectEvent,expectObjectAt,
      expectResult,MachineState.advance,clock0,clock1,clock2,List.append_assoc]
  · rw [same]
    simp [inactive]

#print axioms original_prefill_object_events
end HopperMatmulParam.Witness
