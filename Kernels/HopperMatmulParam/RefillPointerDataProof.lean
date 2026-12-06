import Kernels.HopperMatmulParam.MapRegisterFrameProof
namespace HopperMatmulParam
open PTX.Model
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768

def stageDataWord (counter : BitVec 32) (role : Fin 2) : BitVec 32 :=
  if role.val=0 then aStageWord counter else bStageWord counter

theorem stage_data_pointer (counter : BitVec 32) (role : Fin 2) :
    (stageDataWord counter role).setWidth 64=
      BitVec.ofNat 64 (tileOffset (stageIndex counter) role) := by
  fin_cases role
  · exact (stage_pointers counter).1.trans (a_buffer_start_bytes (stageIndex counter))
  · exact (stage_pointers counter).2.1.trans (b_buffer_start_bytes (stageIndex counter))

theorem ComputeSnapshot.tma_pointer_register {p : Params} {initial : InitialMemory} {thread : ThreadCoord (geometry p)}
    {O : Oracle} {counter : BitVec 32} {entry : MachineState}
    (snapshot : ComputeSnapshot p initial thread O counter entry) (role : Fin 2) :
    snapshot.final.registers (11+role.val)=some (.bits 32 (stageDataWord counter role)) := by
  have small : 11+role.val<30:=by omega
  have n23 : 11+role.val≠23:=by omega
  have n24 : 11+role.val≠24:=by omega
  have n25 : 11+role.val≠25:=by omega
  have n1 : 11+role.val≠1:=by omega
  have matrixFrame : snapshot.issued.registers (11+role.val)=
      (descriptorPrefix counter snapshot.waited 5).registers (11+role.val):=by
    rw [snapshot.valid.nextState]
    exact (multiply_data_frame p thread _ snapshot.data).2.2 ⟨11+role.val,small⟩
  have descriptorFrame:=descriptor_register_frame counter snapshot.waited (11+role.val) n23 n24 n25
  have pollFrame:=snapshot.trace.register_frame (11+role.val) n1
  have initialized : (stagePrefix counter entry 8).registers (11+role.val)=
      some (.bits 32 (stageDataWord counter role)):=by
    fin_cases role
    · exact (stage_registers counter entry).2.2.1
    · exact (stage_registers counter entry).2.2.2.1
  change snapshot.issued.registers (11+role.val)=_
  exact matrixFrame.trans (descriptorFrame.trans (pollFrame.trans initialized))

theorem refill_dispatch_pointer_register (counter tripCount : BitVec 32) (producer : Bool)
    (state : MachineState) (role : Fin 2) :
    (refillDispatch counter tripCount producer state).registers (11+role.val)=state.registers (11+role.val) := by
  have n2 : 11+role.val≠2:=by omega
  have n9 : 11+role.val≠9:=by omega
  have n10 : 11+role.val≠10:=by omega
  exact refill_dispatch_register_frame counter tripCount producer state (11+role.val) n2 n9 n10

theorem refill_tma_destination (p : Params) (thread : ThreadCoord (geometry p))
    (state : MachineState) (counter : BitVec 32) (role : Fin 2)
    (register : state.registers (11+role.val)=some (.bits 32 (stageDataWord counter role))) :
    state.memoryPointer (geometry p) thread (refillTmaSpec role).destination=
      .ok (BitVec.ofNat 64 (tileOffset (stageIndex counter) role)) := by
  simp [refillTmaSpec,MachineState.memoryPointer,MachineState.operand,MachineState.pointerBits,
    register,stage_data_pointer,bind,pure,Except.bind,Except.pure]

#print axioms stage_data_pointer
#print axioms ComputeSnapshot.tma_pointer_register
#print axioms refill_dispatch_pointer_register
#print axioms refill_tma_destination
end HopperMatmulParam
