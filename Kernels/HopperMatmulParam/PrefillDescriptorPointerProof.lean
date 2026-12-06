import Kernels.HopperMatmulParam.DescriptorRegisterProof
import Kernels.HopperMatmulParam.EntrySnapshotProof
namespace HopperMatmulParam
open PTX.Model
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768

theorem EntrySnapshot.prefill_descriptor_pointers
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (thread : ThreadCoord (geometry p)) (oracle : Oracle)
    (snapshot : EntrySnapshot p initial profile thread oracle)
    (a0 b0 a1 : MachineState)
    (da0 : TmaTransfer p initial thread oracle (initialTmaSpec 0 0)
      (expectResult p thread 0 (prefillEntry p thread (runState p profile initial thread oracle 4))) a0)
    (db0 : TmaTransfer p initial thread oracle (initialTmaSpec 0 1) a0 b0)
    (da1 : TmaTransfer p initial thread oracle (initialTmaSpec 1 0) (expectResult p thread 1 b0) a1)
    (db1 : TmaTransfer p initial thread oracle (initialTmaSpec 1 1) a1 snapshot.prefill) :
    (expectResult p thread 0 (prefillEntry p thread (runState p profile initial thread oracle 4))).memoryPointer
      (geometry p) thread (initialTmaSpec 0 0).tensorMap=.ok (p.parameterWindow.base+BitVec.ofNat 64 0) ∧
    a0.memoryPointer (geometry p) thread (initialTmaSpec 0 1).tensorMap=.ok (p.parameterWindow.base+BitVec.ofNat 64 128) ∧
    (expectResult p thread 1 b0).memoryPointer (geometry p) thread (initialTmaSpec 1 0).tensorMap=.ok (p.parameterWindow.base+BitVec.ofNat 64 0) ∧
    a1.memoryPointer (geometry p) thread (initialTmaSpec 1 1).tensorMap=.ok (p.parameterWindow.base+BitVec.ofNat 64 128):=by
  have fixed:=actual_fixed_entry p profile initial a b pre thread oracle
  change runState p profile initial thread oracle 4=fixedEntry p thread at fixed
  have known : DescriptorRegisters p
      (prefillEntry p thread (runState p profile initial thread oracle 4)):=by
    rw [fixed];exact prefill_entry_descriptor_registers p thread
  have a0Known:=DescriptorRegisters.of_registers known da0.registers
  have b0Known:=DescriptorRegisters.of_registers a0Known db0.registers
  have a1Known:=DescriptorRegisters.of_registers b0Known da1.registers
  exact ⟨initial_tma_descriptor_pointer p thread _ known 0 0,
    initial_tma_descriptor_pointer p thread _ a0Known 0 1,
    initial_tma_descriptor_pointer p thread _ b0Known 1 0,
    initial_tma_descriptor_pointer p thread _ a1Known 1 1⟩

#print axioms EntrySnapshot.prefill_descriptor_pointers
end HopperMatmulParam
