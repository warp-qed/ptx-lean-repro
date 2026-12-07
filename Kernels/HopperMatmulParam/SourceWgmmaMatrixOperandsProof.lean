import Kernels.HopperMatmulParam.SourceCurrentRealValueProof
import Kernels.HopperMatmulParam.WgmmaOperationUntaintedProof
namespace HopperMatmulParam
open PTX.Model
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768

/-- All actual register fragments at one real source issue equal the
corresponding original input-matrix slice. Original Pre is unchanged. -/
theorem source_wgmma_record_matrix_values
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (e : ObservedExecution (kernel p profile initial)) (w : ConsistencyWitness)
    (constraints : CandidateConstraints e w)
    (admitted : KernelAdmitted (kernel p profile initial)) (complete : e.execution.Complete)
    (producerSnapshot : RawExecutionSnapshot p initial profile (coord p 0)
      (e.execution.oracle (coord p 0)) (e.execution.steps (coord p 0)))
    (copies : SourceCopyInventory p profile initial e w)
    (thread : ThreadCoord (geometry p))
    (snapshot : RawExecutionSnapshot p initial profile thread
      (e.execution.oracle thread) (e.execution.steps thread))
    (source : SourceThreadInventory p profile initial e thread)
    (counter : BitVec 32) (clock : Nat) (member : (counter,clock)∈source.log)
    (bound : counter.toNat < p.slices.toNat)
    (operation : Nat) (record : WgmmaIssueRecord multiplySpec.n)
    (found : (w.graph e).wgmmaIssue? operation=some
      (⟨(geometry p).threadId thread,clock-3,0,0⟩,⟨multiplySpec.n,record⟩)) :
    (∀ piece,record.a piece=a
      (wgmma64A (wgmmaThreadLane ((geometry p).threadId thread)) piece).row
      (tileReductionIndex p counter.toNat bound
        (wgmma64A (wgmmaThreadLane ((geometry p).threadId thread)) piece).column)) ∧
    (∀ piece,record.b piece=b
      (tileReductionIndex p counter.toNat bound
        (wgmma64B multiplySpec.n (wgmmaThreadLane ((geometry p).threadId thread)) piece).row)
      (wgmma64B multiplySpec.n (wgmmaThreadLane ((geometry p).threadId thread)) piece).column) := by
  let point : ProgramPoint:=⟨(geometry p).threadId thread,clock-3,0,0⟩
  have operationPoint:=(w.graph e).program_point_of_event operation _ point
    ((w.graph e).event_of_wgmma_issue operation point multiplySpec.n record found) rfl
  obtain ⟨actual,actualHere,aLayout,bLayout,format,transpose⟩:=
    source_thread_operation_stage_layout p profile initial e w constraints admitted complete
      thread source counter clock member operation operationPoint
  have records:=congrArg Prod.snd (Option.some.inj (found.symm.trans actualHere))
  have recordEq : record=actual := eq_of_heq (Sigma.mk.inj records).2
  subst actual
  have safe:=graph_wgmma_operation_inputs_untainted p profile initial a b pre e w constraints
    admitted complete operation point multiplySpec.n record found
  have issued:=constraints.wgmma.groups.issued operation point multiplySpec.n record found
  let lane:=wgmmaThreadLane ((geometry p).threadId thread)
  constructor
  · intro piece
    obtain ⟨site,siteMember,tile,role⟩:=source_copy_site_for_key p profile initial a b pre e w copies
      counter.toNat bound 0
    let position:=wgmma64A lane piece
    let element:=position.row.val*16+position.column.val
    have inside : 2*(element+1) ≤ roleTransferBytes site.2.1 := by
      rw [role]
      have row:=position.row.isLt
      have column:=position.column.isLt
      change 2*(element+1) ≤ 2048
      dsimp only [element]
      omega
    have stage : generationStage site.1=stageIndex counter := by
      apply Fin.ext
      change site.1%2=counter.toNat%2
      rw [tile]
    obtain ⟨read,input⟩:=constraints.wgmma.groups.sharedA operation point multiplySpec.n record
      (tileDescriptor (aBufferStart (stageIndex counter))) false found aLayout piece
    have readOf:=(w.graph e).wgmma_input_read_of operation point multiplySpec.n record found issued
      read piece.val _ _ _ input
    have address:=a_operand_tma_address p counter lane piece
    rw [a_buffer_start_bytes] at address
    have normalized : (w.graph e).wgmmaInputRead point piece.val
        ((inputMap p site.2.1).sharedByte (BitVec.ofNat 64
          (tileOffset (generationStage site.1) site.2.1)) element) .f16 (record.a piece) read := by
      simpa [point,lane,format,wgmmaMajorFromTranspose,role,stage,inputMap,tileOffset,element,position,address] using input
    have valueEq:=source_current_copy_real_value p profile initial a b pre e w constraints admitted
      complete producerSnapshot copies thread snapshot source counter clock member operation operationPoint
        read readOf (fun byte reading=>safe read byte readOf reading) site siteMember tile element inside
          piece.val (record.a piece) normalized
    have divide : element/16=position.row.val := by dsimp only [element];have h:=position.column.isLt;omega
    have modulo : element%16=position.column.val := by dsimp only [element];have h:=position.column.isLt;omega
    simpa [copyMatrixValue,role,tile,divide,modulo,position,lane] using valueEq
  · intro piece
    obtain ⟨site,siteMember,tile,role⟩:=source_copy_site_for_key p profile initial a b pre e w copies
      counter.toNat bound 1
    let position:=wgmma64B multiplySpec.n lane piece
    let element:=position.column.val*16+position.row.val
    have inside : 2*(element+1) ≤ roleTransferBytes site.2.1 := by
      rw [role]
      have row:=position.row.isLt
      have column:=position.column.isLt
      change position.column.val < 8 at column
      change 2*(element+1) ≤ 256
      dsimp only [element]
      omega
    have stage : generationStage site.1=stageIndex counter := by
      apply Fin.ext
      change site.1%2=counter.toNat%2
      rw [tile]
    obtain ⟨read,input⟩:=constraints.wgmma.groups.sharedB operation point multiplySpec.n record found piece
    have readOf:=(w.graph e).wgmma_input_read_of operation point multiplySpec.n record found issued
      read (8+piece.val) _ _ _ input
    have address:=b_operand_tma_address p counter lane piece
    rw [b_buffer_start_bytes] at address
    have normalized : (w.graph e).wgmmaInputRead point (8+piece.val)
        ((inputMap p site.2.1).sharedByte (BitVec.ofNat 64
          (tileOffset (generationStage site.1) site.2.1)) element) .f16 (record.b piece) read := by
      simpa [point,lane,format,bLayout,transpose,wgmmaMajorFromTranspose,role,stage,inputMap,
        tileOffset,element,position,address] using input
    have valueEq:=source_current_copy_real_value p profile initial a b pre e w constraints admitted
      complete producerSnapshot copies thread snapshot source counter clock member operation operationPoint
        read readOf (fun byte reading=>safe read byte readOf reading) site siteMember tile element inside
          (8+piece.val) (record.b piece) normalized
    have divide : element/16=position.column.val := by dsimp only [element];have h:=position.row.isLt;omega
    have modulo : element%16=position.row.val := by dsimp only [element];have h:=position.row.isLt;omega
    convert valueEq using 1 <;> simp [copyMatrixValue,role,tile,divide,modulo,position,lane]
    all_goals congr 1

#print axioms source_wgmma_record_matrix_values
end HopperMatmulParam
