import Kernels.HopperMatmulParam.SharedWgmmaReadSlotProof
import Kernels.HopperMatmulParam.SourceThreadStageLayoutProof
import Kernels.HopperMatmulParam.SourceCopyElementWitnessProof
namespace HopperMatmulParam
open PTX.Model
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768

/-- Every real shared input read is one of the actual A/B reads of this
source counter and uses this counter's descriptor stage. Existence of those
reads comes from the original WGMMA protocol; equality with the given read
uses its source-derived slot bound and original async-slot uniqueness. -/
theorem graph_shared_wgmma_input_cover
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (e : ObservedExecution (kernel p profile initial)) (w : ConsistencyWitness)
    (constraints : CandidateConstraints e w)
    (admitted : KernelAdmitted (kernel p profile initial)) (complete : e.execution.Complete)
    (thread : ThreadCoord (geometry p))
    (source : SourceThreadInventory p profile initial e thread)
    (counter : BitVec 32) (clock : Nat) (member : (counter,clock)∈source.log)
    (operation : Nat) (operationPoint : (w.graph e).programPoint operation=
      some ⟨(geometry p).threadId thread,clock-3,0,0⟩)
    (read : Nat) (readOf : (w.graph e).wgmmaReadOf operation read)
    (event : Event SymbolicByte) (here : (w.graph e).event? read=some event)
    (memoryOp : MemoryOperation SymbolicByte) (access : MemoryAccess SymbolicByte)
    (found : (w.graph e).memory? read=some memoryOp) (selected : memoryOp.read=some access)
    (byte : PhysicalByte) (value : SymbolicByte)
    (physical : access.atPhysical (memory p initial).layout byte value)
    (allocation : byte.allocation=6) :
    ∃ (role : Fin 2) (element slot : Nat) (readValue : ℝ),
      2*(element+1) ≤ roleTransferBytes role ∧
      (w.graph e).wgmmaInputRead ⟨(geometry p).threadId thread,clock-3,0,0⟩ slot
        ((inputMap p role).sharedByte (BitVec.ofNat 64 (tileOffset (stageIndex counter) role)) element)
          .f16 readValue read := by
  obtain ⟨record,issueHere,aLayout,bLayout,format,transpose⟩:=
    source_thread_operation_stage_layout p profile initial e w constraints admitted complete
      thread source counter clock member operation operationPoint
  let point : ProgramPoint:=⟨(geometry p).threadId thread,clock-3,0,0⟩
  obtain ⟨slot,bound,origin⟩:=graph_shared_wgmma_read_slot p profile initial a b pre e w complete
    operation point multiplySpec.n record issueHere read readOf event here memoryOp access found selected
      byte value physical allocation
  let lane:=wgmmaThreadLane ((geometry p).threadId thread)
  by_cases isA : slot < 8
  · let piece : Fin 8:=⟨slot,isA⟩
    obtain ⟨expected,expectedRead⟩:=constraints.wgmma.groups.sharedA operation point multiplySpec.n record
      (tileDescriptor (aBufferStart (stageIndex counter))) false issueHere aLayout piece
    have provenance:=expectedRead
    obtain ⟨expectedEvent,expectedOp,expectedAccess,expectedHere,expectedOrigin,rest⟩:=provenance
    have same:=constraints.asyncSlots read expected event expectedEvent point.thread point.instruction 0 slot
      here expectedHere origin expectedOrigin
    have actualRead:=expectedRead
    rw [←same] at actualRead
    let element:=(wgmma64A lane piece).row.val*16+(wgmma64A lane piece).column.val
    have elementBound : 2*(element+1) ≤ roleTransferBytes (0:Fin 2) := by
      have row:=(wgmma64A lane piece).row.isLt
      have column:=(wgmma64A lane piece).column.isLt
      change 2*(element+1) ≤ 2048
      dsimp only [element]
      omega
    have address:=a_operand_tma_address p counter lane piece
    rw [a_buffer_start_bytes] at address
    have addressEq : wgmmaOperandByteAddress (tileDescriptor (aBufferStart (stageIndex counter))) .b16 .k
        (wgmma64A lane piece).row.val (wgmma64A lane piece).column.val=
        (inputMap p (0:Fin 2)).sharedByte (BitVec.ofNat 64 (tileOffset (stageIndex counter) 0)) element := by
      simpa [inputMap,tileOffset,element] using address
    refine ⟨0,element,slot,record.a piece,elementBound,?_⟩
    simpa only [point,lane,format,wgmmaMajorFromTranspose,Bool.false_eq_true,reduceIte,addressEq] using actualRead
  · have slotEq : slot=8 := by omega
    subst slot
    let piece : Fin (multiplySpec.n.val+1):=0
    obtain ⟨expected,expectedRead⟩:=constraints.wgmma.groups.sharedB operation point multiplySpec.n record issueHere piece
    have provenance:=expectedRead
    obtain ⟨expectedEvent,expectedOp,expectedAccess,expectedHere,expectedOrigin,rest⟩:=provenance
    have same:=constraints.asyncSlots read expected event expectedEvent point.thread point.instruction 0 8
      here expectedHere origin expectedOrigin
    have actualRead:=expectedRead
    rw [←same] at actualRead
    let element:=(wgmma64B multiplySpec.n lane piece).column.val*16+(wgmma64B multiplySpec.n lane piece).row.val
    have elementBound : 2*(element+1) ≤ roleTransferBytes (1:Fin 2) := by
      have row:=(wgmma64B multiplySpec.n lane piece).row.isLt
      have column:=(wgmma64B multiplySpec.n lane piece).column.isLt
      change 2*(element+1) ≤ 256
      dsimp only [element]
      change (wgmma64B multiplySpec.n lane piece).column.val < 8 at column
      omega
    have address:=b_operand_tma_address p counter lane piece
    rw [b_buffer_start_bytes] at address
    have addressEq : wgmmaOperandByteAddress (tileDescriptor (bBufferStart (stageIndex counter))) .b16 .k
        (wgmma64B multiplySpec.n lane piece).column.val (wgmma64B multiplySpec.n lane piece).row.val=
        (inputMap p (1:Fin 2)).sharedByte (BitVec.ofNat 64 (tileOffset (stageIndex counter) 1)) element := by
      simpa [inputMap,tileOffset,element] using address
    refine ⟨1,element,8,record.b piece,elementBound,?_⟩
    simpa only [point,lane,piece,Fin.val_zero,Nat.add_zero,format,bLayout,transpose,wgmmaMajorFromTranspose,Bool.false_eq_true,
      reduceIte,addressEq] using actualRead

#print axioms graph_shared_wgmma_input_cover
end HopperMatmulParam
