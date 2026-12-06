import Kernels.HopperMatmul.PrefillDispatchProof
import Kernels.HopperMatmul.ExpectProof
namespace HopperMatmul
open PTX.Model
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768

def tileOffset (stage role : Fin 2) : Nat :=
  if role.val=0 then 2048*stage.val else 4096+256*stage.val

def initialTmaSpec (stage role : Fin 2) : Tma2DInstruction :=
  ⟨⟨.register (20+role.val),0⟩,
    .immediate (.bits 32 (BitVec.ofNat 32 (16*stage.val))),
    .immediate (.bits 32 0),
    ⟨.immediate (.bits 64 (BitVec.ofNat 64 (tileOffset stage role))),0⟩,.sharedCTA,
    ⟨.immediate (.bits 64 (barrierPointer stage)),0⟩,.sharedCTA,none⟩

theorem initial_tma_source (stage role : Fin 2) :
    program[13+3*stage.val+role.val]?=some ⟨none,.tma2D (initialTmaSpec stage role)⟩ := by
  fin_cases stage <;> fin_cases role <;> rfl

structure TmaTransfer (p : Params) (thread : ThreadCoord (geometry p))
    (O : Oracle) (spec : Tma2DInstruction) (s next : MachineState) : Prop where
  evaluation : s.evalTma2D (geometry p) thread (memory p) O spec=.ok next
  checkedInputs : ∃ map x y,
    MachineState.readTensorMap2D O s.query=.ok map ∧
    map.element.transportSupported=true ∧ map.valid ∧
    (s.operand (geometry p) thread spec.x >>= MachineState.bits 32)=.ok x ∧
    (s.operand (geometry p) thread spec.y >>= MachineState.bits 32)=.ok y ∧
    x.toInt%(16/map.element.bytes)=0
  data : ∃ (map : TensorMap2D) (x y : BitVec 32) (destination : BitVec 64)
      (barrier : ByteAddress) (descriptor : Event SymbolicByte)
      (effects : List (Event SymbolicByte)) (query : Nat),
    MachineState.readTensorMap2D O s.query=.ok map ∧
    (s.operand (geometry p) thread spec.x >>= MachineState.bits 32)=.ok x ∧
    (s.operand (geometry p) thread spec.y >>= MachineState.bits 32)=.ok y ∧
    s.memoryPointer (geometry p) thread spec.destination=.ok destination ∧
    s.mbarrierAddress (geometry p) thread (memory p)
      ⟨spec.barrierSpace,spec.barrier,.release,.cluster,
        .completeTx (.immediate (.bits 32 (BitVec.ofNat 32 map.transferBytes)))⟩=.ok barrier ∧
    s.tensorMapRead (geometry p) thread (memory p) spec map=.ok descriptor ∧
    s.tma2DElements (geometry p) thread (memory p) O spec map x.toInt y.toInt destination=
      .ok (query,effects) ∧
    next.events=s.events++tma2DEvents ((geometry p).threadId thread) s.instruction
      barrier map descriptor effects ∧ next.query=query
  pc : next.pc=s.pc+1
  instruction : next.instruction=s.instruction+1
  registers : next.registers=s.registers
  status : next.status=s.status

theorem tma_transfer_of_eval (p : Params) (thread : ThreadCoord (geometry p))
    (O : Oracle) (spec : Tma2DInstruction) (s next : MachineState)
    (evaluation : s.evalTma2D (geometry p) thread (memory p) O spec=.ok next) :
    TmaTransfer p thread O spec s next := by
  have frame:=MachineState.evalTma2D_control_frame s next (geometry p) thread (memory p) O spec evaluation
  refine ⟨evaluation,?_,?_,frame.1,frame.2.1,frame.2.2.1,frame.2.2.2⟩
  · obtain ⟨map,x,y,firstQuery,⟨address,pointer,input⟩,transport,valid,hx,hy,aligned⟩:=
      MachineState.evalTma2D_checked_inputs s next (geometry p) thread (memory p) O spec evaluation
    have ordinary:=MachineState.readTensorMapInput_ordinary_success (memory p)
      ((geometry p).threadId thread) O s.query .generic address map firstQuery (by rfl) input
    exact ⟨map,x,y,ordinary.1,transport,valid,hx,hy,aligned⟩
  · obtain ⟨map,x,y,destination,barrier,descriptor,effects,query,firstQuery,
        ⟨address,pointer,input⟩,hx,hy,hd,hb,descriptorRead,elements,events,queries⟩:=
      MachineState.evalTma2D_inputs_and_data_provenance s next (geometry p) thread (memory p) O spec evaluation
    obtain ⟨ordinary,seed⟩:=MachineState.readTensorMapInput_ordinary_success (memory p)
      ((geometry p).threadId thread) O s.query .generic address map firstQuery (by rfl) input
    rw [seed] at elements
    exact ⟨map,x,y,destination,barrier,descriptor,effects,query,
      ordinary,hx,hy,hd,hb,descriptorRead,elements,events,queries⟩

/-- Every completed actual execution reaching one of the four initial TMA
sites has the full data/descriptor/completion events of that actual evaluator.
Neither a desired map nor a desired payload is assumed. -/
theorem complete_initial_tma (p : Params) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (steps index : Nat)
    (complete : (runState p profile thread O steps).status=.exited)
    (stage role : Fin 2) (s : MachineState)
    (reached : runState p profile thread O index=s)
    (pc : s.pc=13+3*stage.val+role.val) (running : s.status=.running) :
    ∃ next,runState p profile thread O (index+1)=next ∧
      TmaTransfer p thread O (initialTmaSpec stage role) s next := by
  have hr : (runState p profile thread O index).status=.running := reached ▸ running
  have before:=MachineState.running_index_before_exit program (geometry p) thread profile (memory p)
    O steps index complete hr
  obtain ⟨next,evaluation,runNext⟩:=MachineState.run_unconditional_opcode_success_of_exit
    program (geometry p) thread profile (memory p) O steps index (.tma2D (initialTmaSpec stage role))
    complete before hr (by
      change program[(runState p profile thread O index).pc]?=_
      rw [reached,pc]
      exact initial_tma_source stage role)
  change (runState p profile thread O index).evalTma2D (geometry p) thread (memory p) O
    (initialTmaSpec stage role)=.ok next at evaluation
  rw [reached] at evaluation
  exact ⟨next,runNext,tma_transfer_of_eval p thread O _ s next evaluation⟩

#print axioms initial_tma_source
#print axioms tma_transfer_of_eval
#print axioms complete_initial_tma
end HopperMatmul
