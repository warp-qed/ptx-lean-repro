import Kernels.HopperMatmulParam.MapRegisterFrameProof
namespace HopperMatmulParam
open PTX.Model
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768

/-- Refill descriptor pointers follow from stable source registers and the
actual by-value entry. No memory law, queried descriptor or result is assumed. -/
theorem IterationSnapshot.refill_descriptor_pointers
    (p : Params) (initial : InitialMemory) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (oracle : Oracle) (index : Nat)
    (counter tripCount : BitVec 32) (producer : Bool) (entry : MachineState)
    (snapshot : IterationSnapshot p initial profile thread oracle index counter tripCount producer entry)
    (registers : DescriptorRegisters p entry) (first second : MachineState)
    (firstEq : first=expectResult p thread (stageIndex counter)
      (refillDispatch counter tripCount producer snapshot.computed.final))
    (da : TmaTransfer p initial thread oracle (refillTmaSpec 0) first second) :
    first.memoryPointer (geometry p) thread (refillTmaSpec 0).tensorMap=
      .ok (p.parameterWindow.base+BitVec.ofNat 64 0) ∧
    second.memoryPointer (geometry p) thread (refillTmaSpec 1).tensorMap=
      .ok (p.parameterWindow.base+BitVec.ofNat 64 128):=by
  have firstKnown : DescriptorRegisters p first:=by
    intro role
    have roleBound:=role.isLt
    rw [firstEq]
    change (refillDispatch counter tripCount producer snapshot.computed.final).registers (20+role.val)=_
    exact (refill_dispatch_register_frame counter tripCount producer snapshot.computed.final
      (20+role.val) (by change 20+role.val≠2;omega) (by change 20+role.val≠9;omega)
      (by change 20+role.val≠10;omega)).trans
      ((snapshot.computed.map_register role).trans (registers role))
  have secondKnown:=DescriptorRegisters.of_registers firstKnown da.registers
  exact ⟨refill_tma_descriptor_pointer p thread first firstKnown 0,
    refill_tma_descriptor_pointer p thread second secondKnown 1⟩

#print axioms IterationSnapshot.refill_descriptor_pointers
end HopperMatmulParam
