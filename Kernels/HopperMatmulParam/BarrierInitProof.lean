import Kernels.HopperMatmulParam.BarrierAddressProof
namespace HopperMatmulParam
open PTX.Model
set_option maxHeartbeats 3000000
set_option maxRecDepth 32768

def initSpec (stage : Fin 2) : MBarrierInstruction :=
  ⟨.sharedCTA,⟨.immediate (.bits 64 (barrierPointer stage)),0⟩,.relaxed,.cta,
    .initialize .v0 (.immediate (.bits 32 1))⟩

def objectAddress (p : Params) (thread : ThreadCoord (geometry p))
    (stage : Fin 2) : ByteAddress :=
  ⟨.shared ((geometry p).threadId thread).cta,barrierPointer stage⟩

def initResult (p : Params) (thread : ThreadCoord (geometry p))
    (stage : Fin 2) (s : MachineState) : MachineState :=
  {s.advance with events:=s.events++
    [⟨.program ⟨(geometry p).threadId thread,s.instruction,0,0⟩,
      .mbarrier ⟨objectAddress p thread stage,.relaxed,.cta,.initialize .v0 1⟩⟩]}

theorem init_source_fetch (stage : Fin 2) :
    program[7+stage.val]?=some ⟨none,.mbarrier (initSpec stage)⟩ := by
  fin_cases stage <;> rfl

theorem init_spec_form (stage : Fin 2) : (initSpec stage).formValid := by
  simp [initSpec,MBarrierInstruction.formValid]

theorem actual_init_object_address (p : Params) (initial : InitialMemory) (thread : ThreadCoord (geometry p))
    (stage : Fin 2) (s : MachineState) :
    s.mbarrierAddress (geometry p) thread (memory p initial) (initSpec stage)=
      .ok (objectAddress p thread stage) := by
  have pointer : s.memoryPointer (geometry p) thread (initSpec stage).address=
      .ok (barrierPointer stage) := by
    change Except.ok ((barrierPointer stage).setWidth 64+0)=_
    simp
  have owner : (initSpec stage).targetOwnerValid ((geometry p).threadId thread)
      ((geometry p).threadId thread).cta := by
    simp [initSpec,MBarrierInstruction.targetOwnerValid]
  have ownerBool:=decide_eq_true owner
  unfold MachineState.mbarrierAddress
  rw [pointer]
  change
    (do
      let access←MachineState.makeMemoryAccess (memory p initial) ((geometry p).threadId thread)
        .sharedCTA (barrierPointer stage) barrierCheck 8
      match access.footprint.space with
      | .shared owner=>
        if !decide ((initSpec stage).targetOwnerValid ((geometry p).threadId thread) owner) then
          throw (.memory "mbarrier object owner is invalid for this instruction")
        return ⟨access.footprint.space,access.footprint.base⟩
      | _=>throw (.memory "mbarrier object requires shared memory") :
        Except MachineFault ByteAddress)=
      .ok (objectAddress p thread stage)
  rw [barrier_access_valid]
  simp only [barrierAccess,ownerBool,Bool.not_true,Bool.false_eq_true,reduceIte,
    bind,pure,Except.bind,Except.pure]
  rfl

theorem actual_init (p : Params) (initial : InitialMemory) (thread : ThreadCoord (geometry p)) (O : Oracle)
    (stage : Fin 2) (s : MachineState) :
    s.evalMBarrier (geometry p) thread (memory p initial) O (initSpec stage)=
      .ok (initResult p thread stage s) := by
  have address:=actual_init_object_address p initial thread stage s
  have formBool:=decide_eq_true (init_spec_form stage)
  have token : (initSpec stage).tokenTargetValid ((geometry p).threadId thread)
      (objectAddress p thread stage) := trivial
  have tokenBool:=decide_eq_true token
  have recordValid : (⟨objectAddress p thread stage,.relaxed,.cta,.initialize .v0 1⟩ :
      MBarrierRecord).qualifiersValid := by
    constructor
    · exact Or.inl rfl
    · rfl
  have recordBool:=decide_eq_true recordValid
  simp only [MachineState.evalMBarrier,formBool,Bool.not_true,Bool.false_eq_true,reduceIte,
    bind,Except.bind,pure,Except.pure]
  rw [address]
  simp only [bind,Except.bind,pure,Except.pure,tokenBool,
    Bool.not_true,Bool.false_eq_true,reduceIte]
  dsimp only [initSpec,MachineState.uint32Operand,MachineState.operand,MachineState.bits,
    bind,Except.bind,pure,Except.pure]
  simp only [recordBool,Bool.not_true,Bool.false_eq_true,reduceIte]
  rfl

#print axioms init_source_fetch
#print axioms init_spec_form
#print axioms actual_init_object_address
#print axioms actual_init
end HopperMatmulParam
