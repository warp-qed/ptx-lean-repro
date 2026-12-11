import Common.Proof.Execution.State.TensorMapReplaceDataRules
import Common.Proof.Execution.Collectives.BulkUnifiedFrameRules
import Common.Proof.Execution.Trace.InstructionClockRules
import Common.Proof.Execution.State.AtomicDataRules
import Common.Proof.Execution.Collectives.MmaDataRules
import Common.Proof.Execution.Collectives.LdMatrixDataRules
import Common.Proof.Execution.Trace.RunEventRules
import Common.Proof.Execution.State.CvtaParamRules
namespace PTX.Model.MachineState
set_option maxHeartbeats 6000000
set_option maxRecDepth 32768

private theorem opcodeClock_bind_success {α β : Type} (input : Except MachineFault α)
    (action : α → Except MachineFault β) (value : β) (h : (input >>= action)=.ok value) :
    ∃ result,input=.ok result ∧ action result=.ok value := by
  cases input with
  | error fault=>cases h
  | ok result=>exact ⟨result,rfl,h⟩
private theorem opcodeClock_error_bind {α β : Type} (fault : MachineFault) (f : α → Except MachineFault β) :
    (Except.error fault >>= f)=.error fault := rfl
private theorem opcodeClock_throw {α : Type} (fault : MachineFault) :
    (throw fault : Except MachineFault α)=.error fault := rfl

/-- One retired dynamic instruction per successful admitted opcode, including
collectives and asynchronous issues. No Oracle or completion rule is altered. -/
theorem evalOpcode_instruction (s next : MachineState) (geometry : LaunchGeometry)
    (thread : ThreadCoord geometry) (profile : MachineProfile) (environment : MemoryEnvironment)
    (oracle : Oracle) (opcode : Opcode) (length : Nat)
    (supported : foundationOpcodeReason length opcode=none)
    (h : s.evalOpcode geometry thread profile environment oracle opcode=.ok next) :
    next.instruction=s.instruction+1 := by
  cases opcode with
  | scalar op=>exact (evalScalar_control_frame s next geometry thread profile oracle op h).2.1
  | cvtaParam spec=>exact (evalCvtaParam_control_frame s next geometry thread environment spec h).2.1
  | addressConversion spec=>exact (evalAddressConversion_control_frame s next geometry thread environment spec h).2.1
  | realConversion spec=>exact (evalRealConversion_control_frame s next geometry thread spec h).2.1
  | load spec=>
    obtain ⟨_,_,_,instruction,_⟩:=evalLoad_state_frame s next geometry thread environment oracle spec h
    exact instruction
  | store spec=>exact (evalStore_state_frame s next geometry thread environment spec h).2.1
  | registerMemory spec=>exact (evalRegisterMemory_frame s next geometry thread environment oracle spec h).2.1
  | vectorLoad spec=>exact (evalVectorLoad_frame s next geometry thread environment oracle spec h).2.1
  | vectorStore spec=>exact (evalVectorStore_frame s next geometry thread environment oracle spec h).2.1
  | shuffle spec=>exact evalShuffle_instruction s next geometry thread oracle spec h
  | mbarrier spec=>exact evalMBarrier_instruction s next geometry thread environment oracle spec h
  | tensorMapReplace spec=>exact (evalTensorMapReplace_frame s next geometry thread environment oracle spec h).2.1
  | tma2D spec=>exact evalTma2D_instruction s next geometry thread environment oracle spec h
  | wgmma spec=>exact evalWgmma_instruction s next geometry thread environment oracle spec h
  | atomic spec=>
    obtain ⟨data,valid⟩:=evalAtomic_data_provenance s next geometry thread environment oracle spec h
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,nextState⟩:=valid
    rw [nextState]
    cases destination : spec.dst <;>
      simp [AtomicData.next,destination,MachineState.emitMemory,MachineState.advance,MachineState.write]
  | mma16816 spec=>
    obtain ⟨data,valid⟩:=evalMma16816_data_provenance s next geometry thread oracle spec h
    rw [valid.2.2.2.2.2.2]
    dsimp only [MmaData.next,advance]
    rw [writeRegisters_instruction]
  | ldMatrix spec=>
    obtain ⟨data,valid⟩:=evalLdMatrix_data_provenance s next geometry thread environment oracle spec h
    rw [valid.nextState]
    dsimp only [LdMatrixData.next,advance]
    rw [writeRegisters_instruction]
  | cpAsync spec=>
    change s.evalCpAsync geometry thread environment oracle spec=.ok next at h
    unfold evalCpAsync at h
    repeat' first
      | contradiction
      | simp only [opcodeClock_error_bind,opcodeClock_throw] at h
      | obtain ⟨value,hvalue,h⟩:=opcodeClock_bind_success _ _ _ h
      | split at h
    all_goals simp only [pure,Except.pure,Except.ok.injEq] at h
    all_goals subst next
    all_goals rfl
  | barrier spec=>
    have form : foundationFullCTABarrierForm spec=true := by
      simpa [foundationOpcodeReason] using supported
    obtain ⟨mode,_⟩:=full_cta_barrier_form_implies spec form
    rcases spec with ⟨modeValue,resource,countValue,aligned⟩
    cases mode
    obtain ⟨resourceValue,countNat,hr,hbound,nextState⟩:=sync_barrier_success s next geometry thread resource countValue aligned h
    rw [nextState]
    rfl
  | proxyFence spec=>
    change s.evalProxyFence geometry thread environment spec=.ok next at h
    exact (evalProxyFence_control_frame s next geometry thread environment spec h).2.1
  | asyncCommit family=>
    cases family <;> simp only [evalOpcode,Except.ok.injEq] at h <;> subst next <;> rfl
  | asyncWait wait=>
    rcases wait with ⟨family,pending,completion⟩
    cases family <;> cases completion
    all_goals first
      | solve | simp [foundationOpcodeReason,foundationWgmmaWaitForm,foundationOrdinaryCopyWaitForm,foundationBulkWaitForm] at supported
      | solve | simp only [evalOpcode,Bool.false_eq_true,reduceIte,Except.ok.injEq] at h;subst next;rfl
      | solve | simp [evalOpcode] at h;subst next;rfl
  | wgmmaFence | copyWaitAll | aliasFence | fence semantics scope=>
    simp only [evalOpcode,Except.ok.injEq] at h
    subst next
    rfl
  | bulkCopy spec=>exact (evalBulkCopy_control_frame s next geometry thread environment oracle spec h).2.1
  | copyMBarrier spec=>exact (evalCopyMBarrier_control_frame s next geometry thread environment spec h).2.1

#print axioms evalOpcode_instruction
end PTX.Model.MachineState
