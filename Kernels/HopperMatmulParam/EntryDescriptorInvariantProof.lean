import Kernels.HopperMatmulParam.DescriptorRegisterProof
import Kernels.HopperMatmulParam.EntrySnapshotProof
namespace HopperMatmulParam
open PTX.Model
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768

theorem EntrySnapshot.ready_descriptor_registers (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (thread : ThreadCoord (geometry p)) (oracle : Oracle)
    (snapshot : EntrySnapshot p initial profile thread oracle) : DescriptorRegisters p snapshot.ready:=by
  have fixed:=actual_fixed_entry p profile initial a b pre thread oracle
  change runState p profile initial thread oracle 4=fixedEntry p thread at fixed
  intro role
  have input : 20+role.val=4 ∨ 20+role.val=20 ∨ 20+role.val=21 ∨ 20+role.val=22:=by
    fin_cases role <;> simp
  have frame:=(loop_ready_preserves_input p thread snapshot.prefill (20+role.val) input).trans
    ((congrFun snapshot.prefillData.registers (20+role.val)).trans
      (prefill_entry_input p thread (runState p profile initial thread oracle 4) (20+role.val) input))
  rw [fixed] at frame
  exact frame.trans (fixed_entry_descriptor_registers p thread role)

#print axioms EntrySnapshot.ready_descriptor_registers
end HopperMatmulParam
