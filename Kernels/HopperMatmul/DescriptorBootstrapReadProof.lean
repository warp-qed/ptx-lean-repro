import Kernels.HopperMatmul.DescriptorBootstrapWriteExecutionProof
import Kernels.HopperMatmul.WgmmaRecordOperandsProof
import Common.PTX.WgmmaSharedReadRules
namespace HopperMatmul.DescriptorBootstrap
open PTX.Model
set_option maxRecDepth 32768
set_option maxHeartbeats 8000000

/-- The first multiply of lane8 actually emits a two-byte B read at4098.
The input is asynchronous; no program-order point is invented for it. -/
theorem first_compute_B_read
    (O : Oracle) (entry : MachineState)
    (snapshot : ComputeSnapshot params (coord params 8) O 0 entry) :
    ∃ access : MemoryAccess SymbolicByte,
      access.footprint.space=.shared ((geometry params).threadId (coord params 8)).cta ∧
      access.footprint.base=4098 ∧ access.footprint.size=2 ∧
      MachineState.wgmmaReadEvent ((geometry params).threadId (coord params 8))
        (descriptorPrefix 0 snapshot.waited 5).instruction 8 access∈snapshot.issued.events:=by
  let state:=descriptorPrefix (0:BitVec 32) snapshot.waited 5
  let access:=(snapshot.data.b 0).1
  have descriptor : (⟨snapshot.data.rawB⟩ : WgmmaDescriptor)=tileDescriptor (bBufferStart (stageIndex 0)):=
    snapshot.record_layout.2.1
  have read:=snapshot.valid.bReads 0
  change MachineState.wgmmaSharedRead (memory params) ((geometry params).threadId (coord params 8)) O
    (snapshot.data.a.query+0) .f16 ⟨snapshot.data.rawB⟩ false
    (wgmma64B multiplySpec.n (wgmmaThreadLane ((geometry params).threadId (coord params 8))) 0).column.val
    (wgmma64B multiplySpec.n (wgmmaThreadLane ((geometry params).threadId (coord params 8))) 0).row.val=
    .ok (access,(snapshot.data.b 0).2) at read
  rw [descriptor] at read
  have raw : wgmmaOperandByteAddress (tileDescriptor (bBufferStart (stageIndex 0))) .b16
      (wgmmaMajorFromTranspose false)
      (wgmma64B multiplySpec.n (wgmmaThreadLane ((geometry params).threadId (coord params 8))) 0).column.val
      (wgmma64B multiplySpec.n (wgmmaThreadLane ((geometry params).threadId (coord params 8))) 0).row.val=4098:=by decide
  have made:=MachineState.wgmmaSharedRead_actual_access _ _ _ _ _ _ _ _ _ _ _ read
  rw [raw] at made
  obtain ⟨address,resolved,space,base,size,rest⟩:=MachineState.makeMemoryAccess_sound _ _ _ _ _ _ _ made
  change some (⟨.shared ((geometry params).threadId (coord params 8)).cta,(4098:BitVec 64)⟩ : ByteAddress)=some address at resolved
  have addressEq:=Option.some.inj resolved
  refine ⟨access,space.trans (congrArg ByteAddress.space addressEq.symm),
    base.trans (congrArg ByteAddress.offset addressEq.symm),size,?_⟩
  rw [snapshot.valid.nextState,snapshot.data.emitted_events]
  apply List.mem_append_right
  change _∈snapshot.data.bEvents state (geometry params) (coord params 8)
  apply List.mem_map.mpr
  exact ⟨0,List.mem_finRange _,rfl⟩
#print axioms first_compute_B_read
end HopperMatmul.DescriptorBootstrap
