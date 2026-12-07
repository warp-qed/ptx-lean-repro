import Kernels.HopperMatmulParam.WitnessComputeFrameProof
import Kernels.HopperMatmulParam.RefillPointerDataProof
namespace HopperMatmulParam.Witness
open PTX.Model
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

/-- Construct the actual refill evaluator for an original input slice. The
source controller must supply its real x,destination,barrier and map registers.
No expected completion or global memory legality is assumed by evaluation. -/
theorem refill_original_tma_exists
    (p : Params) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (thread : ThreadCoord (geometry p)) (state : MachineState) (O : Oracle)
    (counter : BitVec 32) (slice : Fin p.slices.toNat) (role : Fin 2)
    (mapRegister : state.registers (20+role.val)=some (.bits 64 (p.parameterWindow.base+BitVec.ofNat 64 (128*role.val))))
    (xRegister : state.registers 10=some (.bits 32 (BitVec.ofNat 32 (16*slice.val))))
    (destinationRegister : state.registers (11+role.val)=some (.bits 32 (stageDataWord counter role)))
    (barrierRegister : state.registers 13=some (.bits 32 (barrierWord counter)))
    (payload : Fin (roleElementCount role) → EncodedScalar)
    (two : ∀ element,(payload element).size=2)
    (answers : ∀ element,O (state.query+element.val)=
      .bytes (payload element).size (payload element).bytes) :
    ∃ next,TmaTransfer p initial thread O (refillTmaSpec role) state next ∧
      next.query=state.query+roleElementCount role:=by
  let stage:=stageIndex counter
  have pointer : state.memoryPointer (geometry p) thread (refillTmaSpec role).tensorMap=
      .ok (p.parameterWindow.base+BitVec.ofNat 64 (128*role.val)):=by
    simp [refillTmaSpec,MachineState.memoryPointer,MachineState.pointerBits,MachineState.operand,
      mapRegister,bind,pure,Except.bind,Except.pure]
  obtain ⟨descriptor,descriptorRead⟩:=actual_descriptor_read p initial a b pre thread state
    (refillTmaSpec role) role (inputMap p role) pointer
  obtain ⟨effects,elementData⟩:=original_tma_elements_exist p initial a b pre thread state O
    (refillTmaSpec role) rfl slice stage role payload two answers
  have valid : (inputMap p role).valid:=by
    fin_cases role
    · exact a_map_valid p initial a b pre
    · exact b_map_valid p initial a b pre
  have supported : (inputMap p role).element.transportSupported=true:=by
    fin_cases role <;> rfl
  have signed:=signed_tile_coordinate p initial a b pre slice.val slice.isLt
  have coordinate : (BitVec.ofNat 32 (16*slice.val)).toInt%
      (16/(inputMap p role).element.bytes)=0:=by
    rw [signed]
    have half : (inputMap p role).element.bytes=2:=by fin_cases role <;> rfl
    rw [half]
    omega
  have small : (BitVec.ofNat 64 (tileOffset stage role)).toNat<2^32:=by
    exact (by decide : ∀ stage role : Fin 2,(BitVec.ofNat 64 (tileOffset stage role)).toNat<2^32) stage role
  have aligned : (BitVec.ofNat 64 (tileOffset stage role)).toNat%128=0:=by
    exact (by decide : ∀ stage role : Fin 2,(BitVec.ofNat 64 (tileOffset stage role)).toNat%128=0) stage role
  have elements : state.tma2DElements (geometry p) thread (memory p initial) O
      (refillTmaSpec role) (inputMap p role)
      (BitVec.ofNat 32 (16*slice.val)).toInt 0 (BitVec.ofNat 64 (tileOffset stage role)) state.query=
      .ok (state.query+roleElementCount role,effects):=by
    simpa only [signed] using elementData
  have xRead : state.operand (geometry p) thread (refillTmaSpec role).x=
      .ok (.bits 32 (BitVec.ofNat 32 (16*slice.val))):=by
    simp [refillTmaSpec,MachineState.operand,xRegister,pure,Except.pure]
  have evaluated:=actual_tma_from_pieces p initial thread state O (refillTmaSpec role) stage
    (inputMap p role) (BitVec.ofNat 32 (16*slice.val))
    (BitVec.ofNat 64 (tileOffset stage role)) descriptor
    (state.query+roleElementCount role) state.query effects
    (by
      intro raw actualPointer
      have same:=Except.ok.inj (actualPointer.symm.trans pointer)
      subst raw
      exact fixed_descriptor_input p initial a b pre thread O state.query role) supported valid
    xRead rfl coordinate rfl rfl rfl
    (refill_tma_destination p thread state counter role destinationRegister) small aligned
    (refill_tma_completion_address p initial thread state counter role (inputMap p role) barrierRegister)
    descriptorRead elements
  refine ⟨_,tma_transfer_of_eval p initial thread O _ state _ evaluated,?_⟩
  rfl

/-- Execute the exact expect-tx,A,B source triple once its two real transfer
evaluations are constructed. This is the forward counterpart of extraction
from Complete,using the unchanged general TMA and mbarrier backend. -/
theorem refill_pair_forward
    (p : Params) (profile : MachineProfile) (initial : InitialMemory) (thread : ThreadCoord (geometry p))
    (O : Oracle) (counter : BitVec 32) (state aState final : MachineState) (index : Nat)
    (reached : runState p profile initial thread O index=state)
    (pc : state.pc=48) (running : state.status=.running)
    (barrier : state.registers 13=some (.bits 32 (barrierWord counter)))
    (dataA : TmaTransfer p initial thread O (refillTmaSpec 0) (expectResult p thread (stageIndex counter) state) aState)
    (dataB : TmaTransfer p initial thread O (refillTmaSpec 1) aState final) :
    runState p profile initial thread O (index+3)=final ∧ final.pc=51 ∧
      final.status=.running ∧ final.registers=state.registers ∧ final.instruction=state.instruction+3:=by
  let first:=expectResult p thread (stageIndex counter) state
  have expectRun:=MachineState.run_step_of_eval program (geometry p) thread profile (memory p initial) O index
    state first (.mbarrier refillExpectSpec) reached running
    (by rw [pc];exact refill_expect_source) (actual_refill_expect p initial thread O counter state barrier)
  change runState p profile initial thread O (index+1)=_ at expectRun
  have frame:=expect_frame p thread (stageIndex counter) state
  have aPC : first.pc=49+0:=by rw [frame.1,pc]
  have aRun:=MachineState.run_step_of_eval program (geometry p) thread profile (memory p initial) O (index+1)
    first aState (.tma2D (refillTmaSpec 0)) expectRun (frame.2.1.trans running)
    (by rw [aPC];exact refill_tma_source 0) dataA.evaluation
  change runState p profile initial thread O (index+2)=_ at aRun
  have bPC : aState.pc=49+1:=by rw [dataA.pc,frame.1,pc]
  have finalRun:=MachineState.run_step_of_eval program (geometry p) thread profile (memory p initial) O (index+2)
    aState final (.tma2D (refillTmaSpec 1)) aRun (dataA.status.trans (frame.2.1.trans running))
    (by rw [bPC];exact refill_tma_source 1) dataB.evaluation
  change runState p profile initial thread O (index+3)=_ at finalRun
  refine ⟨finalRun,?_,dataB.status.trans (dataA.status.trans (frame.2.1.trans running)),?_,?_⟩
  · rw [dataB.pc,dataA.pc,frame.1,pc]
  · exact dataB.registers.trans (dataA.registers.trans frame.2.2.1)
  · rw [dataB.instruction,dataA.instruction,frame.2.2.2.1]

#print axioms refill_original_tma_exists
#print axioms refill_pair_forward
end HopperMatmulParam.Witness
