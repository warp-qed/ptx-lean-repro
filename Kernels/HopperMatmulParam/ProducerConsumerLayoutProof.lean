import Kernels.HopperMatmulParam.WgmmaGraphOperandLayoutProof
import Common.Proof.Correspondence.WgmmaTmaLayoutCorrespondence

namespace HopperMatmulParam
open PTX.Model

/-- Actual original-Pre completed runs use the row-major TMA producer
layout certified by the common bridge for both actual operand descriptors.
This does not add a layout/phase premise to the original Kernel Pre. -/
theorem graph_wgmma_tma_producer_layout
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (matrixA : Matrix 64 (inner p)) (matrixB : Matrix (inner p) 8)
    (pre : Pre p initial matrixA matrixB)
    (e : ObservedExecution (kernel p profile initial)) (w : ConsistencyWitness)
    (complete : e.execution.Complete) (operation : Nat) (point : ProgramPoint)
    (n : WgmmaN) (record : WgmmaIssueRecord n)
    (found : (w.graph e).wgmmaIssue? operation = some (point, ⟨n, record⟩)) :
    ∃ stage : Fin 2,
      record.aStorage = .shared (tileDescriptor (aBufferStart stage)) false ∧
      record.bDescriptor = tileDescriptor (bBufferStart stage) ∧
      ∀ row column,
        wgmmaOperandByteAddress (tileDescriptor (aBufferStart stage)) .b16 .k row column =
          (aMap p).sharedByte (descriptorDecodeBytes (aBufferStart stage)) (row * 16 + column) ∧
        wgmmaOperandByteAddress (tileDescriptor (bBufferStart stage)) .b16 .k row column =
          (bMap p).sharedByte (descriptorDecodeBytes (bBufferStart stage)) (row * 16 + column) := by
  obtain ⟨stage, left, right, _⟩ :=
    graph_wgmma_operand_layout p profile initial matrixA matrixB pre e w complete operation point n record found
  have address (start : BitVec 14) (base : BitVec 64) (reduction rows row column : Nat) :
      wgmmaOperandByteAddress (tileDescriptor start) .b16 .k row column =
        (tileMap base reduction rows).sharedByte (descriptorDecodeBytes start) (row * 16 + column) := by
    have bridge := wgmma_tma_row_major_address (tileDescriptor start) (tileMap base reduction rows)
      (by rfl) (by simp [tileDescriptor, wgmma_descriptor_fields_roundtrip,
        WgmmaDescriptorFields.swizzle, tileMap]) (by change Swizzle16Mode.b32 ≠ .none; decide) (by rfl)
      (by simp [tileDescriptor, WgmmaDescriptor.strideBytes, wgmma_descriptor_fields_roundtrip,
        descriptorDecodeBytes, Swizzle16Mode.widthBytes, tileMap])
      (by simp [tileDescriptor, wgmma_descriptor_fields_roundtrip, tileMap,
        wgmmaEncodedPatternOrigin]) row column
    simpa only [tileDescriptor, WgmmaDescriptor.startBytes, wgmma_descriptor_fields_roundtrip,
      tileMap] using bridge
  exact ⟨stage, left, right, fun row column =>
    ⟨address (aBufferStart stage) p.a (inner p) 64 row column,
      address (bBufferStart stage) p.b (inner p) 8 row column⟩⟩

#print axioms graph_wgmma_tma_producer_layout
end HopperMatmulParam
