import Kernels.HopperMatmulParam.WgmmaMemoryObligationsProof
import Common.Proof.Execution.Collectives.WgmmaOperandRecordRules
import Kernels.HopperMatmulParam.TensorMapProof
import Kernels.HopperMatmulParam.SharedBoundsProof
namespace HopperMatmulParam
open PTX.Model
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768

theorem ComputeSnapshot.record_layout {p : Params} {initial : InitialMemory} {thread : ThreadCoord (geometry p)}
    {O : Oracle} {counter : BitVec 32} {entry : MachineState}
    (snapshot : ComputeSnapshot p initial thread O counter entry) :
    (snapshot.data.record (descriptorPrefix counter snapshot.waited 5)).aStorage=
        .shared (tileDescriptor (aBufferStart (stageIndex counter))) false ∧
      (snapshot.data.record (descriptorPrefix counter snapshot.waited 5)).bDescriptor=
        tileDescriptor (bBufferStart (stageIndex counter)) ∧
      (snapshot.data.record (descriptorPrefix counter snapshot.waited 5)).format=.f16 ∧
      (snapshot.data.record (descriptorPrefix counter snapshot.waited 5)).transposeB=false ∧
      (snapshot.data.record (descriptorPrefix counter snapshot.waited 5)).accumulate=true := by
  obtain ⟨aRegister,bRegister⟩:=descriptor_registers counter snapshot.waited
  rw [(actual_descriptor_words counter).1] at aRegister
  rw [(actual_descriptor_words counter).2] at bRegister
  have aStorage:=snapshot.data.shared_a_storage (descriptorPrefix counter snapshot.waited 5)
    snapshot.issued (geometry p) thread (memory p initial) O snapshot.valid 23 false
    (tileDescriptor (aBufferStart (stageIndex counter))).raw rfl aRegister
  have bDescriptor:=snapshot.data.b_descriptor (descriptorPrefix counter snapshot.waited 5)
    snapshot.issued (geometry p) thread (memory p initial) O snapshot.valid
    (tileDescriptor (bBufferStart (stageIndex counter))).raw bRegister
  have accumulating:=snapshot.valid.scaleD
  change Except.ok true=Except.ok snapshot.data.accumulate at accumulating
  exact ⟨aStorage,bDescriptor,rfl,rfl,(Except.ok.inj accumulating).symm⟩

theorem ComputeSnapshot.input_accumulator_frame {p : Params} {initial : InitialMemory} {thread : ThreadCoord (geometry p)}
    {O : Oracle} {counter : BitVec 32} {entry : MachineState}
    (snapshot : ComputeSnapshot p initial thread O counter entry) (element : Fin 4) :
    (descriptorPrefix counter snapshot.waited 5).registers (30+element.val)=entry.registers (30+element.val) := by
  have n23 : (30+element.val:Nat)≠23 := by omega
  have n24 : (30+element.val:Nat)≠24 := by omega
  have n25 : (30+element.val:Nat)≠25 := by omega
  have n1 : (30+element.val:Nat)≠1 := by omega
  exact (descriptor_register_frame counter snapshot.waited (30+element.val) n23 n24 n25).trans
    ((snapshot.trace.register_frame (30+element.val) n1).trans (stage_preserves_accumulators counter entry element))

/-- The C contribution is the real accumulator from the loop entry; neither
an arbitrary mathematical C input nor a supplied expected output is used. -/
theorem ComputeSnapshot.record_accumulator {p : Params} {initial : InitialMemory} {thread : ThreadCoord (geometry p)}
    {O : Oracle} {counter : BitVec 32} {entry : MachineState}
    (snapshot : ComputeSnapshot p initial thread O counter entry) (values : Fin 4 → ℝ)
    (registers : ∀ element,entry.registers (30+element.val)=some (.real .f32 (values element))) :
    snapshot.data.accumulator=values := by
  have accumulating : snapshot.data.accumulate=true := snapshot.record_layout.2.2.2.2
  have readValues:=snapshot.valid.accumulatorReads
  rw [accumulating] at readValues
  simp only [ite_true] at readValues
  have each:=traverseFin_success _ _ snapshot.data.accumulator readValues
  funext element
  change Fin 4 at element
  have read:=each element
  rw [multiply_destination element] at read
  simp only [MachineState.operand,snapshot.input_accumulator_frame element,
    registers element,pure,Except.pure,bind,Except.bind,MachineState.real,↓reduceIte,Except.ok.injEq] at read
  exact read.symm

theorem a_operand_tma_address (p : Params) (counter : BitVec 32) (lane : Fin 128) (element : Fin 8) :
    wgmmaOperandByteAddress (tileDescriptor (aBufferStart (stageIndex counter))) .b16 .k
      (wgmma64A lane element).row.val (wgmma64A lane element).column.val =
    (aMap p).sharedByte (descriptorDecodeBytes (aBufferStart (stageIndex counter)))
      ((wgmma64A lane element).row.val*16+(wgmma64A lane element).column.val) :=
  tma_wgmma_tile_address _ p.a (inner p) 64 _ _

theorem b_operand_tma_address (p : Params) (counter : BitVec 32) (lane : Fin 128) (piece : Fin 1) :
    wgmmaOperandByteAddress (tileDescriptor (bBufferStart (stageIndex counter))) .b16 .k
      (wgmma64B multiplySpec.n lane piece).column.val (wgmma64B multiplySpec.n lane piece).row.val =
    (bMap p).sharedByte (descriptorDecodeBytes (bBufferStart (stageIndex counter)))
      ((wgmma64B multiplySpec.n lane piece).column.val*16+(wgmma64B multiplySpec.n lane piece).row.val) :=
  tma_wgmma_tile_address _ p.b (inner p) 8 _ _

#print axioms ComputeSnapshot.record_layout
#print axioms ComputeSnapshot.input_accumulator_frame
#print axioms ComputeSnapshot.record_accumulator
#print axioms a_operand_tma_address
#print axioms b_operand_tma_address
end HopperMatmulParam
