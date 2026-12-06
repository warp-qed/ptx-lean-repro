import Kernels.HopperMatmulParam.ObjectAddressProof
namespace HopperMatmulParam
open PTX.Model
set_option maxHeartbeats 3000000
set_option maxRecDepth 32768

def expectSpec (stage : Fin 2) : MBarrierInstruction :=
  ⟨.sharedCTA,⟨.immediate (.bits 64 (barrierPointer stage)),0⟩,.release,.cta,
    .arrive (.immediate (.bits 32 1)) false (some (.immediate (.bits 32 2304))) false none⟩

def expectResult (p : Params) (thread : ThreadCoord (geometry p))
    (stage : Fin 2) (s : MachineState) : MachineState :=
  {s.advance with events:=s.events++
    [⟨.program ⟨(geometry p).threadId thread,s.instruction,0,0⟩,
      .mbarrier ⟨objectAddress p thread stage,.release,.cta,
        .update (.arrive 1 false 2304 false) none⟩⟩]}

theorem expect_source_fetch (stage : Fin 2) :
    program[12+3*stage.val]?=some ⟨none,.mbarrier (expectSpec stage)⟩ := by
  fin_cases stage <;> rfl

theorem expect_form (stage : Fin 2) : (expectSpec stage).formValid := by
  simp [expectSpec,MBarrierInstruction.formValid]

theorem actual_expect_address (p : Params) (initial : InitialMemory) (thread : ThreadCoord (geometry p))
    (stage : Fin 2) (s : MachineState) :
    s.mbarrierAddress (geometry p) thread (memory p initial) (expectSpec stage)=
      .ok (objectAddress p thread stage) := by
  apply actual_object_address p initial thread stage s (expectSpec stage) rfl
  · change Except.ok ((barrierPointer stage).setWidth 64+0)=_
    simp
  · simp [expectSpec,MBarrierInstruction.targetOwnerValid]

theorem actual_expect (p : Params) (initial : InitialMemory) (thread : ThreadCoord (geometry p)) (O : Oracle)
    (stage : Fin 2) (s : MachineState) :
    s.evalMBarrier (geometry p) thread (memory p initial) O (expectSpec stage)=
      .ok (expectResult p thread stage s) := by
  have address:=actual_expect_address p initial thread stage s
  have formBool:=decide_eq_true (expect_form stage)
  have token : (expectSpec stage).tokenTargetValid ((geometry p).threadId thread)
      (objectAddress p thread stage) := Or.inl rfl
  have tokenBool:=decide_eq_true token
  simp only [MachineState.evalMBarrier,formBool,Bool.not_true,Bool.false_eq_true,reduceIte,
    bind,Except.bind,pure,Except.pure]
  rw [address]
  simp only [bind,Except.bind,pure,Except.pure,tokenBool,
    Bool.not_true,Bool.false_eq_true,reduceIte]
  dsimp only [expectSpec,MachineState.uint32Operand,MachineState.operand,MachineState.bits,
    bind,Except.bind,pure,Except.pure]
  rfl

#print axioms expect_source_fetch
#print axioms expect_form
#print axioms actual_expect_address
#print axioms actual_expect
end HopperMatmulParam
