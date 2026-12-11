import Common.Proof.Execution.State.TensorMapReplaceDataRules
import Common.Proof.Execution.State.CvtaParamRules
import Common.Proof.Execution.Collectives.BulkUnifiedFrameRules
import Common.Proof.Execution.Trace.InstructionClockRules
import Common.Proof.Execution.State.AtomicDataRules
import Common.Proof.Execution.Collectives.MmaDataRules
import Common.Proof.Execution.Collectives.LdMatrixDataRules
import Common.Proof.Execution.Trace.RunEventRules
namespace PTX.Model.MachineState
set_option maxHeartbeats 6000000
set_option maxRecDepth 32768

private theorem opcodePC_bind_success {α β : Type} (input : Except MachineFault α)
    (action : α → Except MachineFault β) (value : β) (h : (input >>= action)=.ok value) :
    ∃ result,input=.ok result ∧ action result=.ok value := by
  cases input with
  | error fault=>cases h
  | ok result=>exact ⟨result,rfl,h⟩
private theorem opcodePC_error_bind {α β : Type} (fault : MachineFault) (f : α → Except MachineFault β) :
    (Except.error fault >>= f)=.error fault := rfl
private theorem opcodePC_throw {α : Type} (fault : MachineFault) :
    (throw fault : Except MachineFault α)=.error fault := rfl

private theorem clock_error_bind {α β : Type} (fault : MachineFault) (f : α → Except MachineFault β) :
    (Except.error fault >>= f)=.error fault := rfl
private theorem clock_throw {α : Type} (fault : MachineFault) :
    (throw fault : Except MachineFault α)=.error fault := rfl
private theorem clock_bind_success {α β : Type} (input : Except MachineFault α)
    (action : α → Except MachineFault β) (value : β) (h : (input >>= action)=.ok value) :
    ∃ result,input=.ok result ∧ action result=.ok value := by
  cases input with
  | error fault=>cases h
  | ok result=>exact ⟨result,rfl,h⟩

theorem writeRegisters_pc (s : MachineState) (n : Nat)
    (destination : Fin n → Register) (values : Fin n → Scalar) :
    (s.writeRegisters n destination values).pc=s.pc := by
  unfold writeRegisters
  generalize List.finRange n=keys
  induction keys generalizing s with
  | nil=>rfl
  | cons i rest ih=>exact ih (s.write (destination i) (values i))

theorem evalWgmma_pc (s next : MachineState) (geometry : LaunchGeometry)
    (thread : ThreadCoord geometry) (environment : MemoryEnvironment) (oracle : Oracle)
    (spec : WgmmaInstruction)
    (h : s.evalWgmma geometry thread environment oracle spec=.ok next) :
    next.pc=s.pc+1 := by
  obtain ⟨data,valid⟩:=evalWgmma_data_provenance s next geometry thread environment oracle spec h
  rw [valid.nextState]
  unfold WgmmaData.next
  dsimp only [advance]
  rw [writeRegisters_pc]

theorem evalTma2D_pc (s next : MachineState) (geometry : LaunchGeometry)
    (thread : ThreadCoord geometry) (environment : MemoryEnvironment) (oracle : Oracle)
    (spec : Tma2DInstruction)
    (h : s.evalTma2D geometry thread environment oracle spec=.ok next) :
    next.pc=s.pc+1 :=
  (evalTma2D_control_frame s next geometry thread environment oracle spec h).1

theorem evalMBarrier_pc (s next : MachineState) (geometry : LaunchGeometry)
    (thread : ThreadCoord geometry) (environment : MemoryEnvironment) (oracle : Oracle)
    (spec : MBarrierInstruction)
    (h : s.evalMBarrier geometry thread environment oracle spec=.ok next) :
    next.pc=s.pc+1 := by
  classical
  unfold evalMBarrier at h
  repeat' first
    | contradiction
    | simp only [clock_error_bind,clock_throw] at h
    | obtain ⟨value,hvalue,h⟩:=clock_bind_success _ _ _ h
    | split at h
  all_goals simp only [pure,Except.pure,Except.ok.injEq] at h
  all_goals subst next
  all_goals simp only [pure,Except.pure,bind,Except.bind,Except.ok.injEq] at *
  all_goals subst_vars
  all_goals rfl

theorem evalShuffle_pc (s next : MachineState) (geometry : LaunchGeometry)
    (thread : ThreadCoord geometry) (oracle : Oracle) (spec : ShuffleInstruction)
    (h : s.evalShuffle geometry thread oracle spec=.ok next) :
    next.pc=s.pc+1 := by
  classical
  unfold evalShuffle at h
  repeat' first
    | contradiction
    | simp only [clock_error_bind,clock_throw] at h
    | obtain ⟨value,hvalue,h⟩:=clock_bind_success _ _ _ h
    | split at h
  all_goals cases spec.predicateDst <;> simp only [pure,Except.pure,Except.ok.injEq] at h
  all_goals subst next
  all_goals rfl

def opcodeNextPC (opcode : Opcode) (pc : Nat) : Nat :=
  match opcode with | .scalar op=>scalarNextPC op pc | _=>pc+1

/-- The actual program-counter transition of every admitted successful opcode. -/
theorem evalOpcode_pc (s next : MachineState) (geometry : LaunchGeometry)
    (thread : ThreadCoord geometry) (profile : MachineProfile) (environment : MemoryEnvironment)
    (oracle : Oracle) (opcode : Opcode) (length : Nat)
    (supported : foundationOpcodeReason length opcode=none)
    (h : s.evalOpcode geometry thread profile environment oracle opcode=.ok next) :
    next.pc=opcodeNextPC opcode s.pc := by
  unfold opcodeNextPC
  cases opcode with
  | scalar op=>exact (evalScalar_control_frame s next geometry thread profile oracle op h).1
  | cvtaParam spec=>exact (evalCvtaParam_control_frame s next geometry thread environment spec h).1
  | addressConversion spec=>exact (evalAddressConversion_control_frame s next geometry thread environment spec h).1
  | realConversion spec=>exact (evalRealConversion_control_frame s next geometry thread spec h).1
  | load spec=>
    obtain ⟨value,answer,pc,rest⟩:=evalLoad_state_frame s next geometry thread environment oracle spec h
    exact pc
  | store spec=>exact (evalStore_state_frame s next geometry thread environment spec h).1
  | registerMemory spec=>exact (evalRegisterMemory_frame s next geometry thread environment oracle spec h).1
  | vectorLoad spec=>exact (evalVectorLoad_frame s next geometry thread environment oracle spec h).1
  | vectorStore spec=>exact (evalVectorStore_frame s next geometry thread environment oracle spec h).1
  | shuffle spec=>exact evalShuffle_pc s next geometry thread oracle spec h
  | mbarrier spec=>exact evalMBarrier_pc s next geometry thread environment oracle spec h
  | tensorMapReplace spec=>exact (evalTensorMapReplace_frame s next geometry thread environment oracle spec h).1
  | tma2D spec=>exact (evalTma2D_control_frame s next geometry thread environment oracle spec h).1
  | wgmma spec=>exact evalWgmma_pc s next geometry thread environment oracle spec h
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
    rw [writeRegisters_pc]
  | ldMatrix spec=>
    obtain ⟨data,valid⟩:=evalLdMatrix_data_provenance s next geometry thread environment oracle spec h
    rw [valid.nextState]
    dsimp only [LdMatrixData.next,advance]
    rw [writeRegisters_pc]
  | cpAsync spec=>
    change s.evalCpAsync geometry thread environment oracle spec=.ok next at h
    unfold evalCpAsync at h
    repeat' first
      | contradiction
      | simp only [opcodePC_error_bind,opcodePC_throw] at h
      | obtain ⟨value,hvalue,h⟩:=opcodePC_bind_success _ _ _ h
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
    exact (evalProxyFence_control_frame s next geometry thread environment spec h).1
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
  | bulkCopy spec=>exact (evalBulkCopy_control_frame s next geometry thread environment oracle spec h).1
  | copyMBarrier spec=>exact (evalCopyMBarrier_control_frame s next geometry thread environment spec h).1

#print axioms evalOpcode_pc
end PTX.Model.MachineState
