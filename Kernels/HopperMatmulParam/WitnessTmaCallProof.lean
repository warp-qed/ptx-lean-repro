import Kernels.HopperMatmulParam.WitnessDescriptorAccessProof
import Kernels.HopperMatmulParam.TmaCompletionAddressProof
namespace HopperMatmulParam.Witness
open PTX.Model
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

/-- Exact constructor notation for the unchanged common evaluator result. -/
def transferResult (p : Params) (thread : ThreadCoord (geometry p)) (state : MachineState)
    (stage : Fin 2) (map : TensorMap2D) (descriptor : Event SymbolicByte)
    (query : Nat) (effects : List (Event SymbolicByte)) : MachineState :=
  let emitted:=tma2DEvents ((geometry p).threadId thread) state.instruction (objectAddress p thread stage) map descriptor effects
  ({state with query:=query,events:=state.events++emitted}).advance

/-- Assemble the real TMA instruction from successful descriptor/data
evaluations, retaining all original format/address/scope/cache checks.
The premises are forward construction obligations, not additions to Pre. -/
theorem actual_tma_from_pieces
    (p : Params) (initial : InitialMemory) (thread : ThreadCoord (geometry p)) (state : MachineState)
    (O : Oracle) (spec : Tma2DInstruction) (stage : Fin 2) (map : TensorMap2D)
    (x : BitVec 32) (destination : BitVec 64) (descriptor : Event SymbolicByte)
    (query firstDataQuery : Nat) (effects : List (Event SymbolicByte))
    (mapInput : ∀ raw,state.memoryPointer (geometry p) thread spec.tensorMap=.ok raw →
      MachineState.readTensorMapInput (memory p initial) ((geometry p).threadId thread)
        O state.query .generic raw=.ok (map,firstDataQuery))
    (supported : map.element.transportSupported=true) (valid : map.valid)
    (xRead : state.operand (geometry p) thread spec.x=.ok (.bits 32 x))
    (yRead : state.operand (geometry p) thread spec.y=.ok (.bits 32 0))
    (coordinate : x.toInt%(16/map.element.bytes)=0)
    (space : spec.destinationSpace=.sharedCTA) (barrierSpace : spec.barrierSpace=.sharedCTA)
    (cache : spec.cachePolicy=none)
    (destinationRead : state.memoryPointer (geometry p) thread spec.destination=.ok destination)
    (small : destination.toNat<2^32) (aligned : destination.toNat%128=0)
    (barrierRead : state.mbarrierAddress (geometry p) thread (memory p initial)
      ⟨spec.barrierSpace,spec.barrier,.release,.cluster,
        .completeTx (.immediate (.bits 32 (BitVec.ofNat 32 map.transferBytes)))⟩=
        .ok (objectAddress p thread stage))
    (descriptorRead : state.tensorMapRead (geometry p) thread (memory p initial) spec map=.ok descriptor)
    (elementData : state.tma2DElements (geometry p) thread (memory p initial) O spec map
      x.toInt 0 destination firstDataQuery=.ok (query,effects)) :
    state.evalTma2D (geometry p) thread (memory p initial) O spec=
      .ok (transferResult p thread state stage map descriptor query effects) := by
  obtain ⟨raw,access,pointer,read,descriptorShape⟩:=
    MachineState.tensorMapRead_event_provenance state (geometry p) thread (memory p initial)
      spec map descriptor descriptorRead
  have actualInput:=mapInput raw pointer
  have barrierHere:=barrierRead
  simp only [barrierSpace] at barrierHere
  have resolved : (memory p initial).addressing.resolve ((geometry p).threadId thread) .sharedCTA destination=
      some ⟨.shared ((geometry p).threadId thread).cta,destination⟩:=by
    simp [memory,AddressModel.resolve,AddressModel.directTarget,AddressWidths.forSpace,
      truncate32_fixed destination small]
  simp [MachineState.evalTma2D,pointer,actualInput,supported,valid,
    xRead,yRead,MachineState.bits,coordinate,space,barrierSpace,cache,destinationRead,
    aligned,resolved,barrierHere,descriptorRead,elementData,transferResult,objectAddress,
    bind,pure,Except.bind,Except.pure]

#print axioms actual_tma_from_pieces
end HopperMatmulParam.Witness
