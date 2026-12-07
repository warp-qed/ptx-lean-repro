import Kernels.HopperMatmulParam.WitnessObjectProjectionProof
import Kernels.HopperMatmulParam.FixedTransferInputProof
namespace HopperMatmulParam.Witness
open PTX.Model
set_option maxHeartbeats 6000000
set_option maxRecDepth 32768

theorem copy_object_address
    (p : Params) (initial : InitialMemory) (thread : ThreadCoord (geometry p))
    (state : MachineState) (address : MemoryOperand) (stage : Fin 2) (bytes : Nat)
    (pointer : state.memoryPointer (geometry p) thread address=.ok (barrierPointer stage)) :
    state.mbarrierAddress (geometry p) thread (memory p initial)
      ⟨.sharedCTA,address,.release,.cluster,
        .completeTx (.immediate (.bits 32 (BitVec.ofNat 32 bytes)))⟩=
      .ok (objectAddress p thread stage) := by
  simp only [MachineState.mbarrierAddress,pointer,bind,pure,Except.bind,Except.pure]
  have access:=barrier_access_valid p initial thread stage
  dsimp only [barrierCheck] at access
  rw [access]
  simp [barrierAccess,MBarrierInstruction.targetOwnerValid,objectAddress,
    bind,pure,Except.bind,Except.pure]

/-- Fixed descriptor and actual barrier operands determine the completion
record. Neither map nor phase nor byte count is supplied by an Oracle. -/
theorem fixed_copy_object_events
    (p : Params) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (spec : Tma2DInstruction)
    (state next : MachineState) (transfer : TmaTransfer p initial thread O spec state next)
    (role stage : Fin 2)
    (descriptor : state.memoryPointer (geometry p) thread spec.tensorMap=
      .ok (p.parameterWindow.base+BitVec.ofNat 64 (128*role.val)))
    (barrierSpace : spec.barrierSpace=.sharedCTA)
    (barrierPointer : state.memoryPointer (geometry p) thread spec.barrier=
      .ok (HopperMatmulParam.barrierPointer stage)) :
    objectEvents next.events=objectEvents state.events++
      [⟨.asynchronous ((geometry p).threadId thread) state.instruction 0 (2*(inputMap p role).elements+1),
        .mbarrier ⟨objectAddress p thread stage,.release,.cluster,
          .update (.completeTx (inputMap p role).transferBytes) none⟩⟩] := by
  obtain ⟨x,y,destination,barrier,readEvent,effects,query,hx,hy,hd,hb,read,data,events,queries⟩:=
    TmaTransfer.fixed_descriptor_data p initial a b pre thread O spec state next transfer role descriptor
  have actualAddress:=copy_object_address p initial thread state spec.barrier stage
    (inputMap p role).transferBytes barrierPointer
  rw [barrierSpace] at hb
  have barrierEq:=Except.ok.inj (hb.symm.trans actualAddress)
  subst barrier
  obtain ⟨raw,access,pointer,value,descriptorEq⟩:=
    MachineState.tensorMapRead_event_provenance state (geometry p) thread (memory p initial)
      spec (inputMap p role) readEvent read
  have empty:=object_events_empty_memory effects
    (MachineState.tma2DElements_effect_memory state (geometry p) thread (memory p initial) O
      spec (inputMap p role) x.toInt y.toInt destination query effects data)
  rw [events,object_events_append]
  simp only [tma2DEvents,object_events_append,empty]
  simp [objectEvents,objectEvent?,descriptorEq]

#print axioms copy_object_address
#print axioms fixed_copy_object_events
end HopperMatmulParam.Witness
