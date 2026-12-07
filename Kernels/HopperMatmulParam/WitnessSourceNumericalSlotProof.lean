import Kernels.HopperMatmulParam.WitnessInputCopyValueProof
namespace HopperMatmulParam.Witness
open PTX.Model
set_option maxHeartbeats 8000000
set_option maxRecDepth 32768

/-- Identify a real read by its original async slot, and recover its
numerical current-copy input without assuming any memory-value axiom. -/
theorem source_numerical_slot_input
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (e : ObservedExecution (kernel p profile initial)) (w : ConsistencyWitness)
    (constraints : SourceCausalProofFacts e w)
    (admitted : KernelAdmitted (kernel p profile initial)) (complete : e.execution.Complete)
    (copies : SourceCopyInventory p profile initial e w)
    (thread : ThreadCoord (geometry p)) (source : SourceThreadInventory p profile initial e thread)
    (counter : BitVec 32) (clock : Nat) (member : (counter,clock)∈source.log)
    (before : counter.toNat < p.slices.toNat)
    (operation : Nat) (record : WgmmaIssueRecord multiplySpec.n)
    (found : (w.graph e).wgmmaIssue? operation=some
      (⟨(geometry p).threadId thread,clock-3,0,0⟩,⟨multiplySpec.n,record⟩))
    (aValues : record.a=(matrixAnswers p initial a b thread).a counter.toNat)
    (bValues : record.b=(matrixAnswers p initial a b thread).b counter.toNat)
    (read slot : Nat) (bound : slot < 9) (event : Event SymbolicByte)
    (here : (w.graph e).event? read=some event)
    (origin : event.origin=.asynchronous ((geometry p).threadId thread) (clock-3) 0 slot) :
    ∃ (site : SourceCopySite) (element : Nat)
      (inside : 2*(element+1) ≤ roleTransferBytes site.2.1) (value : ℝ),
      ∃ siteMember : site∈generationCopySiteLog p (coord p 0) p.slices copies.log,
      site.1=counter.toNat ∧
      (w.graph e).wgmmaInputRead ⟨(geometry p).threadId thread,clock-3,0,0⟩ slot
        ((inputMap p site.2.1).sharedByte (BitVec.ofNat 64
          (tileOffset (generationStage site.1) site.2.1)) element) .f16 value read ∧
      value=copyMatrixValue p a b site
        (source_copy_site_tile_bound p profile initial a b pre e w copies site siteMember) element inside := by
  have operationPoint := (w.graph e).program_point_of_event operation _ _
    ((w.graph e).event_of_wgmma_issue operation _ multiplySpec.n record found) rfl
  obtain ⟨actual,actualHere,aLayout,bLayout,format,transpose⟩ :=
    source_thread_operation_stage_layout_of_causal_facts p profile initial e w constraints admitted complete
      thread source counter clock member operation operationPoint
  have recordEq : actual=record :=
    eq_of_heq (Sigma.mk.inj (congrArg Prod.snd (Option.some.inj (actualHere.symm.trans found)))).2
  subst actual
  have issueHere := found
  let point : ProgramPoint := ⟨(geometry p).threadId thread,clock-3,0,0⟩
  let lane:=wgmmaThreadLane ((geometry p).threadId thread)
  by_cases isA : slot < 8
  · let piece : Fin 8:=⟨slot,isA⟩
    obtain ⟨expected,expectedRead⟩:=constraints.wgmma.groups.sharedA operation point multiplySpec.n record
      (tileDescriptor (aBufferStart (stageIndex counter))) false issueHere aLayout piece
    have provenance:=expectedRead
    obtain ⟨expectedEvent,expectedOp,expectedAccess,expectedHere,expectedOrigin,rest⟩:=provenance
    have same:=(graph_source_unique_async_origins p profile initial a b pre e complete w) read expected event expectedEvent point.thread point.instruction 0 slot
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
    have actualInput : (w.graph e).wgmmaInputRead point slot
        ((inputMap p (0:Fin 2)).sharedByte (BitVec.ofNat 64 (tileOffset (stageIndex counter) 0)) element)
        .f16 (record.a piece) read := by
      simpa only [point,lane,format,wgmmaMajorFromTranspose,Bool.false_eq_true,reduceIte,addressEq] using actualRead
    obtain ⟨site,siteMember,tileEq,roleEq⟩ := source_copy_site_for_key p profile initial a b pre e w
      copies counter.toNat before 0
    have siteBound := source_copy_site_tile_bound p profile initial a b pre e w copies site siteMember
    have inside : 2*(element+1) ≤ roleTransferBytes site.2.1 := by rw [roleEq];exact elementBound
    have stageEq : generationStage site.1=stageIndex counter := by
      apply Fin.ext
      change site.1%2=counter.toNat%2
      rw [tileEq]
    have valueEq : record.a piece=copyMatrixValue p a b site siteBound element inside :=
      (congrFun aValues piece).trans
        (matrix_a_input_copy_value p initial a b thread counter before piece site siteBound tileEq roleEq inside)
    refine ⟨site,element,inside,record.a piece,siteMember,tileEq,?_,valueEq⟩
    simpa only [roleEq,stageEq] using actualInput
  · have slotEq : slot=8 := by omega
    subst slot
    let piece : Fin (multiplySpec.n.val+1):=0
    obtain ⟨expected,expectedRead⟩:=constraints.wgmma.groups.sharedB operation point multiplySpec.n record issueHere piece
    have provenance:=expectedRead
    obtain ⟨expectedEvent,expectedOp,expectedAccess,expectedHere,expectedOrigin,rest⟩:=provenance
    have same:=(graph_source_unique_async_origins p profile initial a b pre e complete w) read expected event expectedEvent point.thread point.instruction 0 8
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
    have actualInput : (w.graph e).wgmmaInputRead point 8
        ((inputMap p (1:Fin 2)).sharedByte (BitVec.ofNat 64 (tileOffset (stageIndex counter) 1)) element)
        .f16 (record.b piece) read := by
      simpa only [point,lane,piece,Fin.val_zero,Nat.add_zero,format,bLayout,transpose,wgmmaMajorFromTranspose,
        Bool.false_eq_true,reduceIte,addressEq] using actualRead
    obtain ⟨site,siteMember,tileEq,roleEq⟩ := source_copy_site_for_key p profile initial a b pre e w
      copies counter.toNat before 1
    have siteBound := source_copy_site_tile_bound p profile initial a b pre e w copies site siteMember
    have inside : 2*(element+1) ≤ roleTransferBytes site.2.1 := by rw [roleEq];exact elementBound
    have stageEq : generationStage site.1=stageIndex counter := by
      apply Fin.ext
      change site.1%2=counter.toNat%2
      rw [tileEq]
    have valueEq : record.b piece=copyMatrixValue p a b site siteBound element inside :=
      (congrFun bValues piece).trans
        (matrix_b_input_copy_value p initial a b thread counter before piece site siteBound tileEq roleEq inside)
    refine ⟨site,element,inside,record.b piece,siteMember,tileEq,?_,valueEq⟩
    simpa only [roleEq,stageEq] using actualInput

#print axioms source_numerical_slot_input
end HopperMatmulParam.Witness
