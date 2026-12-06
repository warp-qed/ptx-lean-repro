import Kernels.HopperMatmul.DescriptorBootstrapWgmmaIssueBindingProof
import Kernels.HopperMatmul.WgmmaActualReadAddressProof
namespace HopperMatmul.DescriptorBootstrap
open PTX.Model
set_option maxHeartbeats 8000000
set_option maxRecDepth 32768

section Actual
variable (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner params)) (b : Matrix (inner params) 8) (pre : Pre params initial a b)
    (answers : ThreadCoord (geometry params) → Witness.LoopAnswers)
    (two : ∀ thread slice role element,((answers thread).payload slice role element).size=2)
    (tail : ThreadCoord (geometry params) → Oracle)
    (e : ObservedExecution (kernel params profile initial))
    (same : e.execution=execution profile initial answers tail)
include pre two same

/-- All eight actual A input reads are bound to the original graph protocol.
Their values are the actual Oracle values; no matrix-value assumption occurs. -/
theorem investigation_wgmma_shared_a_binding (w : ConsistencyWitness) (id : Nat) (point : ProgramPoint)
    (n : WgmmaN) (record : WgmmaIssueRecord n) (descriptor : WgmmaDescriptor) (transpose : Bool)
    (found : (w.graph e).wgmmaIssue? id=some (point,⟨n,record⟩))
    (storage : record.aStorage=.shared descriptor transpose) (element : Fin 8) :
    ∃ read,(w.graph e).wgmmaInputRead point element.val
      (wgmmaOperandByteAddress descriptor .b16 (wgmmaMajorFromTranspose transpose)
        (wgmma64A (wgmmaThreadLane point.thread) element).row.val
        (wgmma64A (wgmmaThreadLane point.thread) element).column.val)
      record.format (record.a element) read:=by
  obtain ⟨sourceThread,stage,sourcePoint,layout,generation⟩:=
    investigation_wgmma_layout_data profile initial a b pre answers two tail e same w id point n record found
  have shape : n=0:=layout.1
  subst n
  obtain ⟨thread,state,next,data,pointEq,recordEq,valid,subset⟩:=
    investigation_wgmma_source_data profile initial a b pre answers two tail e same w id point 0 record found
  have actualRecord : record=data.record state:=eq_of_heq recordEq
  subst record
  have storageEq : WgmmaAStorage.shared descriptor transpose=
      .shared (tileDescriptor (aBufferStart stage)) false:=storage.symm.trans layout.2.2.2.1
  obtain ⟨descriptorEq,transposeEq⟩:=WgmmaAStorage.shared.inj storageEq
  obtain ⟨access,readSource,member⟩:=data.shared_a_actual state next (geometry params) thread (memory params)
    (e.execution.oracle thread) valid descriptor transpose storage element
  have small : (wgmmaOperandByteAddress descriptor .b16 (wgmmaMajorFromTranspose transpose)
      (wgmma64A (wgmmaThreadLane ((geometry params).threadId thread)) element).row.val
      (wgmma64A (wgmmaThreadLane ((geometry params).threadId thread)) element).column.val).toNat < 2^32:=by
    rw [descriptorEq,transposeEq]
    exact actual_wgmma_a_address_small params stage _ element
  have resolved:=actual_shared_operand_resolves params thread _ small
  obtain ⟨space,base,size,payload⟩:=MachineState.wgmmaSharedRead_fixed_address_sound (memory params)
    ((geometry params).threadId thread) (e.execution.oracle thread) (state.query+element.val)
    multiplySpec.format descriptor transpose _ _ access ((data.record state).a element)
    readSource resolved
  obtain ⟨read,here⟩:=List.mem_iff_getElem?.mp (subset member)
  have graphHere : (w.graph e).event? read=some
      (MachineState.wgmmaReadEvent ((geometry params).threadId thread) state.instruction element.val access):=here
  rw [pointEq]
  exact ⟨read,(w.graph e).wgmmaInputRead_of_event read _ element.val _ multiplySpec.format
    ((data.record state).a element) access graphHere space base size payload⟩

/-- Every B piece has its own actual input read at slot8+piece, including
its exact address, size and payload in the source's32-bit shared space. -/
theorem investigation_wgmma_shared_b_binding (w : ConsistencyWitness) (id : Nat) (point : ProgramPoint)
    (n : WgmmaN) (record : WgmmaIssueRecord n)
    (found : (w.graph e).wgmmaIssue? id=some (point,⟨n,record⟩)) (piece : Fin (n.val+1)) :
    ∃ read,(w.graph e).wgmmaInputRead point (8+piece.val)
      (wgmmaOperandByteAddress record.bDescriptor .b16 (wgmmaMajorFromTranspose record.transposeB)
        (wgmma64B n (wgmmaThreadLane point.thread) piece).column.val
        (wgmma64B n (wgmmaThreadLane point.thread) piece).row.val)
      record.format (record.b piece) read:=by
  obtain ⟨sourceThread,stage,sourcePoint,layout,generation⟩:=
    investigation_wgmma_layout_data profile initial a b pre answers two tail e same w id point n record found
  have shape : n=0:=layout.1
  subst n
  obtain ⟨thread,state,next,data,pointEq,recordEq,valid,subset⟩:=
    investigation_wgmma_source_data profile initial a b pre answers two tail e same w id point 0 record found
  have actualRecord : record=data.record state:=eq_of_heq recordEq
  subst record
  obtain ⟨readSource,member⟩:=data.shared_b_actual state next (geometry params) thread (memory params)
    (e.execution.oracle thread) valid piece
  have small : (wgmmaOperandByteAddress (data.record state).bDescriptor .b16 (wgmmaMajorFromTranspose multiplySpec.transposeB)
      (wgmma64B multiplySpec.n (wgmmaThreadLane ((geometry params).threadId thread)) piece).column.val
      (wgmma64B multiplySpec.n (wgmmaThreadLane ((geometry params).threadId thread)) piece).row.val).toNat < 2^32:=by
    rw [layout.2.2.2.2.1]
    exact actual_wgmma_b_address_small params stage _ piece
  have resolved:=actual_shared_operand_resolves params thread _ small
  obtain ⟨space,base,size,payload⟩:=MachineState.wgmmaSharedRead_fixed_address_sound (memory params)
    ((geometry params).threadId thread) (e.execution.oracle thread) (data.a.query+piece.val)
    multiplySpec.format (data.record state).bDescriptor multiplySpec.transposeB _ _ (data.b piece).1 (data.b piece).2
    readSource resolved
  obtain ⟨read,here⟩:=List.mem_iff_getElem?.mp (subset member)
  have graphHere : (w.graph e).event? read=some
      (MachineState.wgmmaReadEvent ((geometry params).threadId thread) state.instruction (8+piece.val) (data.b piece).1):=here
  rw [pointEq]
  exact ⟨read,(w.graph e).wgmmaInputRead_of_event read _ (8+piece.val) _ multiplySpec.format
    (data.b piece).2 (data.b piece).1 graphHere space base size payload⟩
end Actual

#print axioms investigation_wgmma_shared_a_binding
#print axioms investigation_wgmma_shared_b_binding
end HopperMatmul.DescriptorBootstrap
