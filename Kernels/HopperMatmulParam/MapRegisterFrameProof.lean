import Kernels.HopperMatmulParam.DescriptorRegisterProof
namespace HopperMatmulParam
open PTX.Model
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768

/-- Source map registers survive every actual WGMMA computation, finite
poll loop, refill dispatch and loop backedge. This follows the existing
interpreter snapshots and does not constrain Oracle answers. -/
theorem ComputeSnapshot.map_register {p : Params} {initial : InitialMemory} {thread : ThreadCoord (geometry p)}
    {O : Oracle} {counter : BitVec 32} {entry : MachineState}
    (snapshot : ComputeSnapshot p initial thread O counter entry) (role : Fin 2) :
    snapshot.final.registers (20+role.val)=entry.registers (20+role.val) := by
  have small : 20+role.val<30:=by omega
  have matrixFrame : snapshot.issued.registers (20+role.val)=
      (descriptorPrefix counter snapshot.waited 5).registers (20+role.val):=by
    rw [snapshot.valid.nextState]
    exact (multiply_data_frame p thread _ snapshot.data).2.2 ⟨20+role.val,small⟩
  have n23 : 20+role.val≠23:=by omega
  have n24 : 20+role.val≠24:=by omega
  have n25 : 20+role.val≠25:=by omega
  have n1 : 20+role.val≠1:=by omega
  have descriptorFrame:=descriptor_register_frame counter snapshot.waited (20+role.val) n23 n24 n25
  have pollFrame:=snapshot.trace.register_frame (20+role.val) n1
  have stageFrame : (stagePrefix counter entry 8).registers (20+role.val)=entry.registers (20+role.val):=by
    fin_cases role
    · exact stage_stable_register counter entry 3
    · exact stage_stable_register counter entry 4
  change snapshot.issued.registers (20+role.val)=_
  exact matrixFrame.trans (descriptorFrame.trans (pollFrame.trans stageFrame))

theorem IterationSnapshot.map_register {p : Params} {initial : InitialMemory} {profile : MachineProfile}
    {thread : ThreadCoord (geometry p)} {O : Oracle} {index : Nat}
    {counter tripCount : BitVec 32} {producer : Bool} {entry : MachineState}
    (snapshot : IterationSnapshot p initial profile thread O index counter tripCount producer entry) (role : Fin 2) :
    snapshot.final.registers (20+role.val)=entry.registers (20+role.val) := by
  have n6 : 20+role.val≠6:=by omega
  have n3 : 20+role.val≠3:=by omega
  have n2 : 20+role.val≠2:=by omega
  have n9 : 20+role.val≠9:=by omega
  have n10 : 20+role.val≠10:=by omega
  have back:=loop_backedge_register_frame counter tripCount snapshot.refilled (20+role.val) n6 n3
  have dispatch:=refill_dispatch_register_frame counter tripCount producer snapshot.computed.final
    (20+role.val) n2 n9 n10
  exact back.trans ((congrFun snapshot.refillRegisters (20+role.val)).trans
    (dispatch.trans (snapshot.computed.map_register role)))

#print axioms ComputeSnapshot.map_register
#print axioms IterationSnapshot.map_register
end HopperMatmulParam
