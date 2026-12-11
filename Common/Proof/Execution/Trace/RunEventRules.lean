import Common.Proof.Execution.State.TensorMapReplaceDataRules
import Common.Proof.Values.Integer16FrameRules
import Common.Proof.Execution.Memory.VectorMemoryRules
import Common.Proof.Execution.State.RegisterMemoryRules
import Common.Proof.Execution.State.AddressConversionRules
import Common.Proof.Values.RealConversionRules
import Common.Proof.Relations.ProxyFenceUnifiedFrameRules
import Common.Proof.Execution.Collectives.BulkUnifiedFrameRules
import Common.PTX.Syntax.Admission
import Common.Proof.Execution.Collectives.CpAsyncDataRules
import Common.Proof.Execution.Collectives.BarrierDataRules
import Common.Proof.Execution.Memory.MemoryDataRules
import Common.Proof.Execution.Collectives.MmaDataRules
import Common.Proof.Execution.Collectives.LdMatrixDataRules
import Common.Proof.Execution.Collectives.WgmmaDataRules
import Common.Proof.Execution.Collectives.TmaExecutionRules

namespace PTX.Model.MachineState
set_option maxRecDepth 32768
set_option maxHeartbeats 8000000
private theorem scalar_error_bind {α β : Type} (fault : MachineFault)
    (action : α → Except MachineFault β) :
    (Except.error fault >>= action)=.error fault := rfl
private theorem scalar_throw {α : Type} (fault : MachineFault) :
    (throw fault : Except MachineFault α)=.error fault := rfl


private theorem bind_success {α β : Type} (input : Except MachineFault α)
    (action : α → Except MachineFault β) (value : β)
    (h : (input >>= action)=.ok value) :
    ∃ result,input=.ok result ∧ action result=.ok value := by
  cases input with
  | error fault => cases h
  | ok result => exact ⟨result,rfl,h⟩

def EventsExtend (s next : MachineState) : Prop :=
  ∃ tail,next.events=s.events++tail

theorem chooseInteger_events_eq (s next : MachineState) (O : Oracle)
    {width : Nat} (outcome : IntegerOutcome width) (value : BitVec width)
    (h : s.chooseInteger O outcome=.ok (value,next)) : next.events=s.events := by
  cases outcome with
  | value result =>
    simp only [chooseInteger,Except.ok.injEq,Prod.mk.injEq] at h
    cases h.2
    rfl
  | unspecified =>
    cases he : (readOracle O s.query >>= bits width) with
    | error fault => simp [chooseInteger,he] at h
    | ok result =>
      simp only [chooseInteger,he,Except.ok.injEq,Prod.mk.injEq] at h
      cases h.2
      rfl

theorem readMoveOperand_events_extend (s next : MachineState) (geometry : LaunchGeometry)
    (thread : ThreadCoord geometry) (O : Oracle) (operand : Operand) (value : Scalar)
    (h : s.readMoveOperand geometry thread O operand=.ok (value,next)) : EventsExtend s next := by
  cases operand with
  | register register =>
    simp only [readMoveOperand] at h
    obtain ⟨v,_,h⟩ := bind_success _ _ _ h
    simp only [pure,Except.pure,Except.ok.injEq,Prod.mk.injEq] at h
    cases h.2
    exact ⟨[],by simp⟩
  | immediate immediate =>
    simp only [readMoveOperand] at h
    obtain ⟨v,_,h⟩ := bind_success _ _ _ h
    simp only [pure,Except.pure,Except.ok.injEq,Prod.mk.injEq] at h
    cases h.2
    exact ⟨[],by simp⟩
  | special register =>
    cases register
    all_goals simp only [readMoveOperand] at h
    all_goals obtain ⟨v,hv,h⟩ := bind_success _ _ _ h
    all_goals simp only [pure,Except.pure,Except.ok.injEq,Prod.mk.injEq] at h
    all_goals cases h.2
    all_goals try solve | refine ⟨[],?_⟩; simp only [List.append_nil]
    all_goals first
      | solve |
        refine ⟨[⟨.program ⟨geometry.threadId thread,s.instruction,0,0⟩,.placementRead ⟨.warpId,v⟩⟩],?_⟩
        rfl
      | solve |
        refine ⟨[⟨.program ⟨geometry.threadId thread,s.instruction,0,0⟩,.placementRead ⟨.nwarpId,v⟩⟩],?_⟩
        rfl

#print axioms chooseInteger_events_eq
#print axioms readMoveOperand_events_extend


theorem evalScalar_events_extend (s next : MachineState) (geometry : LaunchGeometry)
    (thread : ThreadCoord geometry) (profile : MachineProfile) (O : Oracle) (opcode : ScalarOpcode)
    (h : s.evalScalar geometry thread profile O opcode=.ok next) : EventsExtend s next := by
  cases opcode <;> simp only [evalScalar] at h
  case move type dst source =>
    obtain ⟨⟨v,state⟩,hsource,h⟩:=bind_success _ _ _ h
    obtain ⟨checked,_,h⟩:=bind_success _ _ _ h
    have frame:=writeInputValue_frame state.advance next source type dst checked _ h
    obtain ⟨tail,events⟩:=readMoveOperand_events_extend s state geometry thread O source v hsource
    exact ⟨tail,frame.2.2.2.2.1.trans events⟩
  case integerConvert conversion dst source =>
    obtain ⟨⟨v,state⟩,hsource,h⟩:=bind_success _ _ _ h
    obtain ⟨checked,_,h⟩:=bind_success _ _ _ h
    simp only [pure,Except.pure,Except.ok.injEq] at h
    subst next
    obtain ⟨tail,events⟩:=readMoveOperand_events_extend s state geometry thread O source v hsource
    exact ⟨tail,by simpa only [writeMemoryValue_events,advance] using events⟩
  case integerBinary op signed width dst a b =>
    split at h
    all_goals
      obtain ⟨av,_,h⟩:=bind_success _ _ _ h
      obtain ⟨ab,_,h⟩:=bind_success _ _ _ h
      obtain ⟨bv,_,h⟩:=bind_success _ _ _ h
      obtain ⟨bb,_,h⟩:=bind_success _ _ _ h
      obtain ⟨⟨result,state⟩,hchoose,h⟩:=bind_success _ _ _ h
      simp only [pure,Except.pure,Except.ok.injEq] at h
      subst next
      have events:=chooseInteger_events_eq s.advance state O _ result hchoose
      exact ⟨[],by simpa only [writeInteger16,writeIntegerResult_pc,writeIntegerResult_instruction,writeIntegerResult_status,writeIntegerResult_events,writeIntegerResult_registers,writeMemoryValue_events,
        write,advance,List.append_nil] using events⟩
  case select type dst a b predicate =>
    obtain ⟨av,_,h⟩:=bind_success _ _ _ h
    obtain ⟨checkedA,_,h⟩:=bind_success _ _ _ h
    obtain ⟨bv,_,h⟩:=bind_success _ _ _ h
    obtain ⟨checkedB,_,h⟩:=bind_success _ _ _ h
    obtain ⟨choice,_,h⟩:=bind_success _ _ _ h
    have frame:=writeInputValue_frame s.advance next _ type dst _ _ h
    exact ⟨[],by simpa only [advance,List.append_nil] using frame.2.2.2.2.1⟩
  case exit =>
    simp only [pure,Except.pure,Except.ok.injEq] at h
    subst next
    exact ⟨[⟨.program ⟨geometry.threadId thread,s.instruction,0,0⟩,.threadExit⟩],rfl⟩
  all_goals
    repeat' first
      | contradiction
      | fail_if_no_progress simp only [scalar_error_bind,scalar_throw] at h
      | obtain ⟨value,hvalue,h⟩:=bind_success _ _ _ h
      | split at h
  all_goals simp only [pure,Except.pure,Except.ok.injEq] at h
  all_goals subst next
  all_goals exact ⟨[],by simp [writeInteger16,writeIntegerResult_pc,writeIntegerResult_instruction,writeIntegerResult_status,writeIntegerResult_events,writeIntegerResult_registers,write,advance]⟩

theorem evalLoad_events_extend (s next : MachineState) (geometry : LaunchGeometry)
    (thread : ThreadCoord geometry) (environment : MemoryEnvironment) (O : Oracle) (load : ScalarLoad)
    (h : s.evalLoad geometry thread environment O load=.ok next) : EventsExtend s next := by
  obtain ⟨raw,value,encoded,access,_,_,_,_,_,_,_,_,_,he⟩ :=
    evalLoad_data_provenance s next geometry thread environment O load h
  subst next
  exact ⟨[⟨.program ⟨geometry.threadId thread,s.instruction,0,0⟩,
    .memory ⟨.gpuThread (geometry.threadId thread),.load,load.attributes,some access,none⟩⟩],by simp only [writeMemoryValue_events];rfl⟩

theorem evalStore_events_extend (s next : MachineState) (geometry : LaunchGeometry)
    (thread : ThreadCoord geometry) (environment : MemoryEnvironment) (store : ScalarStore)
    (h : s.evalStore geometry thread environment store=.ok next) : EventsExtend s next := by
  obtain ⟨raw,value,encoded,access,_,_,_,_,_,_,_,_,_,_,_,_,he⟩ :=
    evalStore_data_provenance s next geometry thread environment store h
  subst next
  exact ⟨[⟨.program ⟨geometry.threadId thread,s.instruction,0,0⟩,
    .memory ⟨.gpuThread (geometry.threadId thread),.store,store.attributes,none,some access⟩⟩],rfl⟩

#print axioms evalScalar_events_extend
#print axioms evalLoad_events_extend
#print axioms evalStore_events_extend


private theorem atomic_error_bind {α β : Type} (fault : MachineFault)
    (f : α → Except MachineFault β) :
    (Except.error fault >>= f)=.error fault := rfl
private theorem atomic_throw {α : Type} (fault : MachineFault) :
    (throw fault : Except MachineFault α)=.error fault := rfl

theorem evalAtomic_events_extend (s next : MachineState) (geometry : LaunchGeometry)
    (thread : ThreadCoord geometry) (environment : MemoryEnvironment) (O : Oracle) (spec : ScalarAtomic)
    (h : s.evalAtomic geometry thread environment O spec=.ok next) : EventsExtend s next := by
  classical
  unfold evalAtomic at h
  repeat' first
    | contradiction
    | simp only [atomic_error_bind,atomic_throw] at h
    | obtain ⟨value,hvalue,h⟩ := bind_success _ _ _ h
    | split at h
  all_goals simp only [pure,Except.pure,Except.ok.injEq] at h
  all_goals subst next
  all_goals exact ⟨_,rfl⟩

#print axioms evalAtomic_events_extend


theorem evalMma16816_events_extend (s next : MachineState) (geometry : LaunchGeometry)
    (thread : ThreadCoord geometry) (O : Oracle) (spec : Mma16816Instruction)
    (h : s.evalMma16816 geometry thread O spec=.ok next) : EventsExtend s next := by
  obtain ⟨d,hd⟩:=evalMma16816_data_provenance s next geometry thread O spec h
  refine ⟨[⟨.program ⟨geometry.threadId thread,s.instruction,0,0⟩,.mma16816 (d.record s spec)⟩],?_⟩
  rw [hd.2.2.2.2.2.2]
  exact d.emitted_event s geometry thread spec

#print axioms evalMma16816_events_extend

theorem evalLdMatrix_events_extend (s next : MachineState) (geometry : LaunchGeometry)
    (thread : ThreadCoord geometry) (environment : MemoryEnvironment) (O : Oracle) (spec : LdMatrixInstruction)
    (h : s.evalLdMatrix geometry thread environment O spec=.ok next) : EventsExtend s next := by
  obtain ⟨d,hd⟩:=evalLdMatrix_data_provenance s next geometry thread environment O spec h
  refine ⟨[d.controlEvent s geometry thread]++
    (List.finRange (2*spec.count.registers)).map (d.readEvent s geometry thread),?_⟩
  rw [hd.nextState,d.emitted_events,List.append_assoc]
  rfl

#print axioms evalLdMatrix_events_extend

theorem evalWgmma_events_extend (s next : MachineState) (geometry : LaunchGeometry)
    (thread : ThreadCoord geometry) (environment : MemoryEnvironment) (oracle : Oracle)
    (spec : WgmmaInstruction) (h : s.evalWgmma geometry thread environment oracle spec=.ok next) :
    EventsExtend s next := by
  obtain ⟨d,hd⟩:=evalWgmma_data_provenance s next geometry thread environment oracle spec h
  refine ⟨[d.operation s geometry thread,WgmmaData.issue s geometry thread]++
    d.a.events++d.bEvents s geometry thread,?_⟩
  rw [hd.nextState,d.emitted_events]
  simp only [List.append_assoc]

theorem evalWgmmaFence_events_extend (s next : MachineState) (geometry : LaunchGeometry)
    (thread : ThreadCoord geometry) (profile : MachineProfile) (environment : MemoryEnvironment)
    (oracle : Oracle) (h : s.evalOpcode geometry thread profile environment oracle .wgmmaFence=.ok next) :
    EventsExtend s next := by
  simp only [evalOpcode,Except.ok.injEq] at h
  subst next
  exact ⟨_,rfl⟩

theorem evalWgmmaCommit_events_extend (s next : MachineState) (geometry : LaunchGeometry)
    (thread : ThreadCoord geometry) (profile : MachineProfile) (environment : MemoryEnvironment)
    (oracle : Oracle) (h : s.evalOpcode geometry thread profile environment oracle (.asyncCommit .wgmma)=.ok next) :
    EventsExtend s next := by
  simp only [evalOpcode,Except.ok.injEq] at h
  subst next
  exact ⟨_,rfl⟩

theorem evalWgmmaWait_events_extend (s next : MachineState) (geometry : LaunchGeometry)
    (thread : ThreadCoord geometry) (profile : MachineProfile) (environment : MemoryEnvironment)
    (oracle : Oracle) (pending : Nat)
    (h : s.evalOpcode geometry thread profile environment oracle (.asyncWait ⟨.wgmma,pending,.full⟩)=.ok next) :
    EventsExtend s next := by
  simp [evalOpcode] at h
  subst next
  exact ⟨_,rfl⟩

#print axioms evalWgmma_events_extend
#print axioms evalWgmmaFence_events_extend
#print axioms evalWgmmaCommit_events_extend
#print axioms evalWgmmaWait_events_extend



theorem evalBarrier_events_extend (s next : MachineState) (geometry : LaunchGeometry)
    (thread : ThreadCoord geometry) (spec : BarrierInstruction)
    (supported : foundationFullCTABarrierForm spec=true)
    (h : s.evalBarrier geometry thread spec=.ok next) : EventsExtend s next := by
  obtain ⟨hmode,_⟩:=full_cta_barrier_form_implies spec supported
  rcases spec with ⟨mode,resource,count,aligned⟩
  cases hmode
  obtain ⟨resourceValue,countNat,hr,hbound,rfl⟩:=sync_barrier_success s next geometry thread resource count aligned h
  exact ⟨_,rfl⟩

theorem ordinary_copy_events_extend (s next : MachineState) (geometry : LaunchGeometry)
    (thread : ThreadCoord geometry) (environment : MemoryEnvironment) (oracle : Oracle)
    (spec : CpAsyncInstruction)
    (h : s.evalCpAsync geometry thread environment oracle spec=.ok next) : EventsExtend s next := by
  obtain ⟨source,destination,count,read,write,query,hs,hd,hc,hbound,hdata,he,_⟩:=
    evalCpAsync_inputs_and_data_provenance s next geometry thread environment oracle spec h
  exact ⟨cpAsyncEvents (geometry.threadId thread) s.instruction read write,he⟩

theorem ordinary_copy_commit_events_extend (s next : MachineState) (geometry : LaunchGeometry)
    (thread : ThreadCoord geometry) (profile : MachineProfile) (environment : MemoryEnvironment)
    (oracle : Oracle)
    (h : s.evalOpcode geometry thread profile environment oracle (.asyncCommit .copy)=.ok next) :
    EventsExtend s next := by
  change (Except.ok ((s.emitKinds geometry thread [.asyncCommit .copy]).advance) : Except MachineFault MachineState)=Except.ok next at h
  cases h
  exact ⟨_,rfl⟩

theorem ordinary_copy_wait_events_extend (s next : MachineState) (geometry : LaunchGeometry)
    (thread : ThreadCoord geometry) (profile : MachineProfile) (environment : MemoryEnvironment)
    (oracle : Oracle) (pending : Nat)
    (h : s.evalOpcode geometry thread profile environment oracle (.asyncWait ⟨.copy,pending,.full⟩)=.ok next) :
    EventsExtend s next := by
  change (Except.ok ((s.emitKinds geometry thread [.asyncWait ⟨.copy,pending,.full⟩]).advance) : Except MachineFault MachineState)=Except.ok next at h
  cases h
  exact ⟨_,rfl⟩

theorem ordinary_copy_wait_all_events_extend (s next : MachineState) (geometry : LaunchGeometry)
    (thread : ThreadCoord geometry) (profile : MachineProfile) (environment : MemoryEnvironment)
    (oracle : Oracle)
    (h : s.evalOpcode geometry thread profile environment oracle .copyWaitAll=.ok next) :
    EventsExtend s next := by
  change (Except.ok ((s.emitKinds geometry thread [.asyncCommit .copy,.asyncWait ⟨.copy,0,.full⟩]).advance) : Except MachineFault MachineState)=Except.ok next at h
  cases h
  exact ⟨_,rfl⟩


#print axioms ordinary_copy_events_extend
#print axioms ordinary_copy_commit_events_extend
#print axioms ordinary_copy_wait_events_extend
#print axioms ordinary_copy_wait_all_events_extend

theorem evalFence_events_extend (s next : MachineState) (geometry : LaunchGeometry)
    (thread : ThreadCoord geometry) (profile : MachineProfile) (environment : MemoryEnvironment)
    (oracle : Oracle) (semantics : FenceSemantics) (scope : Scope)
    (h : s.evalOpcode geometry thread profile environment oracle (.fence semantics scope)=.ok next) :
    EventsExtend s next := by
  simp only [evalOpcode,Except.ok.injEq] at h
  subst next
  exact ⟨_,rfl⟩

theorem evalAliasFence_events_extend (s next : MachineState) (geometry : LaunchGeometry)
    (thread : ThreadCoord geometry) (profile : MachineProfile) (environment : MemoryEnvironment)
    (oracle : Oracle) (h : s.evalOpcode geometry thread profile environment oracle .aliasFence=.ok next) :
    EventsExtend s next := by
  simp only [evalOpcode,Except.ok.injEq] at h
  subst next
  exact ⟨_,rfl⟩

theorem evalAsyncProxyFence_events_extend (s next : MachineState) (geometry : LaunchGeometry)
    (thread : ThreadCoord geometry) (environment : MemoryEnvironment) (space : AsyncFenceSpace)
    (h : s.evalProxyFence geometry thread environment (.async space)=.ok next) :
    EventsExtend s next := by
  simp only [evalProxyFence,proxyFenceRecord,pure,Except.pure,bind,Except.bind,Except.ok.injEq] at h
  subst next
  exact ⟨_,rfl⟩

#print axioms evalFence_events_extend
#print axioms evalAliasFence_events_extend
#print axioms evalAsyncProxyFence_events_extend

theorem evalProxyFence_events_extend (s next : MachineState) (geometry : LaunchGeometry)
    (thread : ThreadCoord geometry) (environment : MemoryEnvironment) (spec : ProxyFenceInstruction)
    (h : s.evalProxyFence geometry thread environment spec=.ok next) :
    EventsExtend s next := by
  obtain ⟨fence,record,nextState⟩:=evalProxyFence_data_provenance s next geometry thread environment spec h
  refine ⟨[⟨.program ⟨geometry.threadId thread,s.instruction,0,0⟩,.proxyFence fence⟩],?_⟩
  rw [nextState]
  rfl

#print axioms evalProxyFence_events_extend



private theorem mbarrier_error_bind {α β : Type} (fault : MachineFault)
    (f : α → Except MachineFault β) :
    (Except.error fault >>= f)=.error fault := rfl
private theorem mbarrier_throw {α : Type} (fault : MachineFault) :
    (throw fault : Except MachineFault α)=.error fault := rfl
private theorem mbarrier_bind_success {α β : Type} (input : Except MachineFault α)
    (action : α → Except MachineFault β) (value : β)
    (h : (input >>= action)=.ok value) :
    ∃ result,input=.ok result ∧ action result=.ok value := by
  cases input with
  | error fault=>cases h
  | ok result=>exact ⟨result,rfl,h⟩

/-- Connection needed for admitting the existing mbarrier component through
the uniform interpreter. No lifecycle or completion rule is weakened. -/
theorem evalMBarrier_events_extend (s next : MachineState) (geometry : LaunchGeometry)
    (thread : ThreadCoord geometry) (environment : MemoryEnvironment) (oracle : Oracle)
    (spec : MBarrierInstruction)
    (h : s.evalMBarrier geometry thread environment oracle spec=.ok next) :
    EventsExtend s next := by
  classical
  unfold evalMBarrier at h
  repeat' first
    | contradiction
    | simp only [mbarrier_error_bind,mbarrier_throw] at h
    | obtain ⟨value,hvalue,h⟩:=mbarrier_bind_success _ _ _ h
    | split at h
  all_goals simp only [pure,Except.pure,Except.ok.injEq] at h
  all_goals subst next
  all_goals exact ⟨_,rfl⟩


#print axioms evalMBarrier_events_extend


theorem evalShuffle_events_extend (s next : MachineState) (geometry : LaunchGeometry)
    (thread : ThreadCoord geometry) (oracle : Oracle) (spec : ShuffleInstruction)
    (h : s.evalShuffle geometry thread oracle spec=.ok next) : EventsExtend s next := by
  classical
  unfold evalShuffle at h
  repeat' first
    | contradiction
    | simp only [mbarrier_error_bind,mbarrier_throw] at h
    | obtain ⟨value,hvalue,h⟩:=bind_success _ _ _ h
    | split at h
  all_goals cases spec.predicateDst <;> simp only [pure,Except.pure,Except.ok.injEq] at h
  all_goals subst next
  all_goals exact ⟨_,rfl⟩

#print axioms evalShuffle_events_extend


/-- Required by the paper's Hopper pipeline: reuse actual TMA provenance and
retain every generated descriptor/data/completion event in the uniform run. -/
theorem evalTma2D_events_extend (s next : MachineState) (geometry : LaunchGeometry)
    (thread : ThreadCoord geometry) (environment : MemoryEnvironment) (oracle : Oracle)
    (spec : Tma2DInstruction)
    (h : s.evalTma2D geometry thread environment oracle spec=.ok next) :
    EventsExtend s next := by
  obtain ⟨map,barrier,descriptor,effects,query,x,y,destination,firstDataQuery,hm,hd,he,events,hq⟩:=
    evalTma2D_event_provenance s next geometry thread environment oracle spec h
  exact ⟨tma2DEvents (geometry.threadId thread) s.instruction barrier map descriptor effects,events⟩

#print axioms evalTma2D_events_extend

theorem evalBulkCommit_events_extend (s next : MachineState) (geometry : LaunchGeometry)
    (thread : ThreadCoord geometry) (profile : MachineProfile) (environment : MemoryEnvironment)
    (O : Oracle)
    (h : s.evalOpcode geometry thread profile environment O (.asyncCommit .bulkCopy)=.ok next) :
    EventsExtend s next := by
  simp only [evalOpcode,Except.ok.injEq] at h
  subst next
  exact ⟨_,rfl⟩

theorem evalBulkWait_events_extend (s next : MachineState) (geometry : LaunchGeometry)
    (thread : ThreadCoord geometry) (profile : MachineProfile) (environment : MemoryEnvironment)
    (O : Oracle) (pending : Nat) (completion : AsyncCompletionKind)
    (h : s.evalOpcode geometry thread profile environment O (.asyncWait ⟨.bulkCopy,pending,completion⟩)=.ok next) :
    EventsExtend s next := by
  cases completion <;> simp [evalOpcode] at h <;> subst next <;> exact ⟨_,rfl⟩

private theorem cvtaEvents_bind_success {α β : Type} (x : Except MachineFault α)
    (f : α → Except MachineFault β) (b : β) (h : (x >>= f)=.ok b) :
    ∃ a,x=.ok a ∧ f a=.ok b:=by
  cases x with
  | error fault=>cases h
  | ok a=>exact ⟨a,rfl,h⟩

theorem evalCvtaParam_events_extend (s next : MachineState) (geometry : LaunchGeometry)
    (thread : ThreadCoord geometry) (environment : MemoryEnvironment) (spec : CvtaParamInstruction)
    (success : s.evalCvtaParam geometry thread environment spec=.ok next) : EventsExtend s next:=by
  classical
  unfold evalCvtaParam at success
  repeat' first
    | contradiction
    | simp only [bind,Except.bind,Except.mapError] at success
    | obtain ⟨value,hvalue,success⟩:=cvtaEvents_bind_success _ _ _ success
    | split at success
  all_goals cases success;exact ⟨[],by simp [write,advance]⟩

theorem evalOpcode_events_extend (s next : MachineState) (geometry : LaunchGeometry)
    (thread : ThreadCoord geometry) (profile : MachineProfile) (environment : MemoryEnvironment)
    (O : Oracle) (opcode : Opcode) (length : Nat)
    (supported : foundationOpcodeReason length opcode=none)
    (h : s.evalOpcode geometry thread profile environment O opcode=.ok next) : EventsExtend s next := by
  cases opcode with
  | scalar opcode => exact evalScalar_events_extend s next geometry thread profile O opcode h
  | realConversion spec =>
      refine ⟨[],?_⟩
      simpa only [List.append_nil] using (evalRealConversion_control_frame s next geometry thread spec h).2.2.2.2
  | cvtaParam spec => exact evalCvtaParam_events_extend s next geometry thread environment spec h
  | addressConversion spec =>
      refine ⟨[],?_⟩
      simpa only [List.append_nil] using (evalAddressConversion_control_frame s next geometry thread environment spec h).2.2.2.2
  | load spec => exact evalLoad_events_extend s next geometry thread environment O spec h
  | store spec => exact evalStore_events_extend s next geometry thread environment spec h
  | registerMemory spec =>
      exact (evalRegisterMemory_frame s next geometry thread environment O spec h).2.2.2
  | vectorLoad spec =>
      exact (evalVectorLoad_frame s next geometry thread environment O spec h).2.2.2
  | vectorStore spec =>
      exact (evalVectorStore_frame s next geometry thread environment O spec h).2.2.2
  | atomic spec => exact evalAtomic_events_extend s next geometry thread environment O spec h
  | shuffle spec => exact evalShuffle_events_extend s next geometry thread O spec h
  | tensorMapReplace spec =>
    obtain ⟨data,_,rfl⟩:=evalTensorMapReplace_data_provenance s next geometry thread environment O spec h
    exact ⟨_,rfl⟩
  | tma2D spec => exact evalTma2D_events_extend s next geometry thread environment O spec h
  | mbarrier spec => exact evalMBarrier_events_extend s next geometry thread environment O spec h
  | cpAsync spec => exact ordinary_copy_events_extend s next geometry thread environment O spec h
  | bulkCopy spec => exact evalBulkCopy_events_extend s next geometry thread environment O spec h
  | copyMBarrier spec => exact evalCopyMBarrier_events_extend s next geometry thread environment spec h
  | copyWaitAll => exact ordinary_copy_wait_all_events_extend s next geometry thread profile environment O h
  | wgmma spec => exact evalWgmma_events_extend s next geometry thread environment O spec h
  | wgmmaFence => exact evalWgmmaFence_events_extend s next geometry thread profile environment O h
  | asyncCommit family =>
      cases family
      all_goals first
        | exact evalWgmmaCommit_events_extend s next geometry thread profile environment O h
        | exact ordinary_copy_commit_events_extend s next geometry thread profile environment O h
        | exact evalBulkCommit_events_extend s next geometry thread profile environment O h
  | asyncWait wait =>
      rcases wait with ⟨family,pending,completion⟩
      cases family <;> cases completion
      all_goals first
        | exact evalWgmmaWait_events_extend s next geometry thread profile environment O pending h
        | exact ordinary_copy_wait_events_extend s next geometry thread profile environment O pending h
        | exact evalBulkWait_events_extend s next geometry thread profile environment O pending _ h
        | simp [foundationOpcodeReason,foundationWgmmaWaitForm,foundationOrdinaryCopyWaitForm,foundationBulkWaitForm] at supported
  | mma16816 spec => exact evalMma16816_events_extend s next geometry thread O spec h
  | ldMatrix spec => exact evalLdMatrix_events_extend s next geometry thread environment O spec h
  | fence semantics scope => exact evalFence_events_extend s next geometry thread profile environment O semantics scope h
  | aliasFence => exact evalAliasFence_events_extend s next geometry thread profile environment O h
  | proxyFence spec => exact evalProxyFence_events_extend s next geometry thread environment spec h
  | barrier spec =>
      have hform : foundationFullCTABarrierForm spec=true := by
        simpa [foundationOpcodeReason] using supported
      exact evalBarrier_events_extend s next geometry thread spec hform h

theorem step_events_extend (s : MachineState) (geometry : LaunchGeometry)
    (thread : ThreadCoord geometry) (profile : MachineProfile) (environment : MemoryEnvironment)
    (O : Oracle) (instruction : Instruction) (length : Nat)
    (supported : foundationOpcodeReason length instruction.opcode=none) :
    EventsExtend s (s.step geometry thread profile environment O instruction) := by
  rcases instruction with ⟨guard,opcode⟩
  cases hs : s.status with
  | exited | fault fault => simp [step,hs,EventsExtend]
  | running =>
    cases guard with
    | none =>
      cases he : s.evalOpcode geometry thread profile environment O opcode with
      | error fault => simp [step,hs,he,EventsExtend]
      | ok next =>
        simpa only [step,hs,he] using
          evalOpcode_events_extend s next geometry thread profile environment O opcode length supported he
    | some predicate =>
      cases hp : s.predicate predicate with
      | error fault => simp [step,hs,hp,EventsExtend]
      | ok flag =>
        cases flag with
        | false => simp [step,hs,hp,EventsExtend,advance]
        | true =>
          cases he : s.evalOpcode geometry thread profile environment O opcode with
          | error fault => simp [step,hs,hp,he,EventsExtend]
          | ok next =>
            simpa only [step,hs,hp,he] using
              evalOpcode_events_extend s next geometry thread profile environment O opcode length supported he

theorem tick_events_extend (program : List Instruction) (geometry : LaunchGeometry)
    (thread : ThreadCoord geometry) (profile : MachineProfile) (environment : MemoryEnvironment)
    (O : Oracle) (s : MachineState)
    (supported : checkFoundationProgram program=.ok ()) :
    EventsExtend s (tick program geometry thread profile environment O s) := by
  cases hs : s.status with
  | exited | fault fault => simp [tick,hs,EventsExtend]
  | running =>
    cases hf : program[s.pc]? with
    | none => simp [tick,hs,hf,EventsExtend]
    | some instruction =>
      have hi := List.mem_of_getElem? hf
      have hok := (checkFoundationProgram_ok_iff program).mp supported instruction hi
      simpa only [tick,hs,hf] using
        step_events_extend s geometry thread profile environment O instruction program.length hok

theorem EventsExtend.trans {first middle last : MachineState}
    (hfirst : EventsExtend first middle) (hlast : EventsExtend middle last) : EventsExtend first last := by
  obtain ⟨a,ha⟩ := hfirst
  obtain ⟨b,hb⟩ := hlast
  exact ⟨a++b,by rw [hb,ha,List.append_assoc]⟩

theorem run_events_extend (program : List Instruction) (geometry : LaunchGeometry)
    (thread : ThreadCoord geometry) (profile : MachineProfile) (environment : MemoryEnvironment)
    (O : Oracle) (supported : checkFoundationProgram program=.ok ()) (n m : Nat) :
    EventsExtend (run program geometry thread profile environment O n)
      (run program geometry thread profile environment O (n+m)) := by
  induction m with
  | zero => exact ⟨[],by simp⟩
  | succ m ih =>
    apply ih.trans
    exact tick_events_extend program geometry thread profile environment O
      (run program geometry thread profile environment O (n+m)) supported

theorem run_event_mem_of_le (program : List Instruction) (geometry : LaunchGeometry)
    (thread : ThreadCoord geometry) (profile : MachineProfile) (environment : MemoryEnvironment)
    (O : Oracle) (supported : checkFoundationProgram program=.ok ()) (n m : Nat) (hn : n≤m)
    (event : Event SymbolicByte) (hmem : event ∈ (run program geometry thread profile environment O n).events) :
    event ∈ (run program geometry thread profile environment O m).events := by
  obtain ⟨tail,he⟩ := run_events_extend program geometry thread profile environment O supported n (m-n)
  have hsum : n+(m-n)=m := by omega
  rw [hsum] at he
  rw [he]
  exact List.mem_append_left _ hmem

#print axioms evalOpcode_events_extend
#print axioms step_events_extend
#print axioms run_events_extend
#print axioms run_event_mem_of_le

end PTX.Model.MachineState
