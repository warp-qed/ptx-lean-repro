import Kernels.HopperMatmulParam.BarrierInitProof
namespace HopperMatmulParam
open PTX.Model
theorem actual_object_address (p : Params) (initial : InitialMemory) (thread : ThreadCoord (geometry p))
    (stage : Fin 2) (s : MachineState) (spec : MBarrierInstruction)
    (space : spec.space=.sharedCTA)
    (pointer : s.memoryPointer (geometry p) thread spec.address=.ok (barrierPointer stage))
    (owner : spec.targetOwnerValid ((geometry p).threadId thread)
      ((geometry p).threadId thread).cta) :
    s.mbarrierAddress (geometry p) thread (memory p initial) spec=
      .ok (objectAddress p thread stage) := by
  have ownerBool:=decide_eq_true owner
  unfold MachineState.mbarrierAddress
  rw [pointer,space]
  change
    (do
      let access←MachineState.makeMemoryAccess (memory p initial) ((geometry p).threadId thread)
        .sharedCTA (barrierPointer stage) barrierCheck 8
      match access.footprint.space with
      | .shared owner=>
        if !decide (spec.targetOwnerValid ((geometry p).threadId thread) owner) then
          throw (.memory "mbarrier object owner is invalid for this instruction")
        return ⟨access.footprint.space,access.footprint.base⟩
      | _=>throw (.memory "mbarrier object requires shared memory") :
        Except MachineFault ByteAddress)=
      .ok (objectAddress p thread stage)
  rw [barrier_access_valid]
  simp only [barrierAccess,ownerBool,Bool.not_true,Bool.false_eq_true,reduceIte,
    bind,pure,Except.bind,Except.pure]
  rfl

#print axioms actual_object_address
end HopperMatmulParam
