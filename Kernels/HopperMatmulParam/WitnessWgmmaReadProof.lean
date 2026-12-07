import Kernels.HopperMatmulParam.WitnessBufferAccessProof
import Kernels.HopperMatmulParam.WgmmaRecordOperandsProof
namespace HopperMatmulParam.Witness
open PTX.Model
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

/-- Construct an actual half shared read for a lane's A fragment through the
existing descriptor decoder, swizzle and allocation checks. Correct matrix
values and visibility are separate global-witness obligations. -/
theorem a_wgmma_shared_read_exists
    (p : Params) (initial : InitialMemory) (thread : ThreadCoord (geometry p)) (O : Oracle) (query : Nat)
    (counter : BitVec 32) (lane : Fin 128) (element : Fin 8) (value : ℝ)
    (answer : O query=.scalar (.real .f16 value)) :
    ∃ access : MemoryAccess SymbolicByte,
      MachineState.wgmmaSharedRead (memory p initial) ((geometry p).threadId thread) O query .f16
        (tileDescriptor (aBufferStart (stageIndex counter))) false
        (wgmma64A lane element).row.val (wgmma64A lane element).column.val=.ok (access,value):=by
  let position:=wgmma64A lane element
  let index : Fin 1024:=⟨position.row.val*16+position.column.val,by
    have row:=position.row.isLt
    have column:=position.column.isLt
    omega⟩
  let payload : EncodedScalar:=⟨2,by decide,realBytes .f16 value⟩
  obtain ⟨access,made⟩:=a_shared_access_exists p initial thread (stageIndex counter) index payload rfl
  have madeRead : MachineState.makeMemoryAccess (memory p initial) ((geometry p).threadId thread) .sharedCTA
      (wgmmaOperandByteAddress (tileDescriptor (aBufferStart (stageIndex counter))) .b16 .k
        position.row.val position.column.val) payload 2=.ok access:=by
    rw [a_operand_tma_address p counter lane element]
    exact made
  refine ⟨access,?_⟩
  simp [MachineState.wgmmaSharedRead,MachineState.readOracle,MachineState.real,answer,
    wgmmaMajorFromTranspose,bind,pure,Except.bind,Except.pure,Except.mapError]
  exact congrArg (fun result : Except MachineFault (MemoryAccess SymbolicByte)=>
    result.map (fun got=>(got,value))) madeRead

/-- The same actual access construction for the single B fragment supplied
by each thread of the m64n8k16 group. -/
theorem b_wgmma_shared_read_exists
    (p : Params) (initial : InitialMemory) (thread : ThreadCoord (geometry p)) (O : Oracle) (query : Nat)
    (counter : BitVec 32) (lane : Fin 128) (element : Fin 1) (value : ℝ)
    (answer : O query=.scalar (.real .f16 value)) :
    ∃ access : MemoryAccess SymbolicByte,
      MachineState.wgmmaSharedRead (memory p initial) ((geometry p).threadId thread) O query .f16
        (tileDescriptor (bBufferStart (stageIndex counter))) false
        (wgmma64B multiplySpec.n lane element).column.val
        (wgmma64B multiplySpec.n lane element).row.val=.ok (access,value):=by
  let position:=wgmma64B multiplySpec.n lane element
  let index : Fin 128:=⟨position.column.val*16+position.row.val,by
    have row:=position.row.isLt
    have column : position.column.val<8:=position.column.isLt
    omega⟩
  let payload : EncodedScalar:=⟨2,by decide,realBytes .f16 value⟩
  obtain ⟨access,made⟩:=b_shared_access_exists p initial thread (stageIndex counter) index payload rfl
  have madeRead : MachineState.makeMemoryAccess (memory p initial) ((geometry p).threadId thread) .sharedCTA
      (wgmmaOperandByteAddress (tileDescriptor (bBufferStart (stageIndex counter))) .b16 .k
        position.column.val position.row.val) payload 2=.ok access:=by
    rw [b_operand_tma_address p counter lane element]
    exact made
  refine ⟨access,?_⟩
  simp [MachineState.wgmmaSharedRead,MachineState.readOracle,MachineState.real,answer,
    wgmmaMajorFromTranspose,bind,pure,Except.bind,Except.pure,Except.mapError]
  exact congrArg (fun result : Except MachineFault (MemoryAccess SymbolicByte)=>
    result.map (fun got=>(got,value))) madeRead

#print axioms a_wgmma_shared_read_exists
#print axioms b_wgmma_shared_read_exists
end HopperMatmulParam.Witness
