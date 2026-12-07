import Kernels.HopperMatmulParam.WitnessWgmmaRecordPropertyProof
import Kernels.HopperMatmulParam.ComputeActualInputBindingProof
import Kernels.HopperMatmulParam.WgmmaInputAddressResolutionProof
namespace HopperMatmulParam.Witness
open PTX.Model
set_option maxHeartbeats 6000000
set_option maxRecDepth 32768

def MatrixWgmmaInputBindings (g : ExecutionGraph SymbolicByte) (point : ProgramPoint)
    (record : WgmmaIssueRecord multiplySpec.n) : Prop :=
  (∃ issue, g.asyncIssue? issue = some
    (⟨point.thread,point.instruction,1,0⟩,⟨⟨point.thread,point.instruction,0⟩,.group .wgmma⟩)) ∧
  (∀ descriptor transpose, record.aStorage = .shared descriptor transpose →
    ∀ element, ∃ read, g.wgmmaInputRead point element.val
      (wgmmaOperandByteAddress descriptor .b16 (wgmmaMajorFromTranspose transpose)
        (wgmma64A (wgmmaThreadLane point.thread) element).row.val
        (wgmma64A (wgmmaThreadLane point.thread) element).column.val)
      record.format (record.a element) read) ∧
  (∀ piece, ∃ read, g.wgmmaInputRead point (8+piece.val)
      (wgmmaOperandByteAddress record.bDescriptor .b16 (wgmmaMajorFromTranspose record.transposeB)
        (wgmma64B multiplySpec.n (wgmmaThreadLane point.thread) piece).column.val
        (wgmma64B multiplySpec.n (wgmmaThreadLane point.thread) piece).row.val)
      record.format (record.b piece) read)

theorem matrix_wgmma_record_input_bindings
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (w : ConsistencyWitness) (thread : ThreadCoord (geometry p)) (tile : Fin p.slices.toNat) :
    MatrixWgmmaInputBindings (w.graph (matrixObserved p profile initial a b pre))
      ((matrixWgmmaSequence p profile initial a b pre w thread).point tile)
      (matrixWgmmaRecord p profile initial a b pre w thread tile) := by
  apply matrix_wgmma_record_property p profile initial a b pre w
    (MatrixWgmmaInputBindings (w.graph (matrixObserved p profile initial a b pre)))
  intro actualThread start counter entry snapshot run pc running
  have admitted := kernel_admitted p profile initial
  have complete := matrix_observed_complete p profile initial a b pre
  refine ⟨compute_actual_wgmma_async_issue p profile initial _ w admitted complete
      actualThread start counter entry snapshot run pc running,?_,?_⟩
  · intro descriptor transpose storage element
    have layout := snapshot.record_layout
    have pair := WgmmaAStorage.shared.inj (layout.1.symm.trans storage)
    have descEq := pair.1
    have transposeEq := pair.2
    subst descriptor
    subst transpose
    exact compute_actual_shared_a_binding p profile initial _ w admitted complete
      actualThread start counter entry snapshot run pc running _ false storage element
      (a_operand_address_resolves p initial actualThread counter element)
  · intro piece
    apply compute_actual_shared_b_binding p profile initial _ w admitted complete
      actualThread start counter entry snapshot run pc running piece
    rw [snapshot.record_layout.2.1]
    exact b_operand_address_resolves p initial actualThread counter piece

#print axioms matrix_wgmma_record_input_bindings
end HopperMatmulParam.Witness
