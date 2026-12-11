import Common.Proof.Execution.State.TensorMapReplaceEventRules
import Common.Proof.Relations.CollectiveProxyEventRules
import Common.Proof.Relations.ControlProxyEventRules
import Common.Proof.Execution.Memory.GraphMemoryEventInvariantRules

namespace PTX.Model.MachineState
set_option maxRecDepth 32768
set_option maxHeartbeats 6000000

/-- Derived provenance of actual proxy-fence records,not a candidate filter.
Only an actual program fence can produce a supported record. -/
def ProxyFenceEventsValid (events : List (Event SymbolicByte)) : Prop :=
  ∀ event fence,event∈events → event.rawProxyFence?=some fence →
    ∃ point,event.origin=.program point ∧ fence.supportedFor point.thread

theorem proxy_fences_valid_of_no_new (s next : MachineState)
    (prior : ProxyFenceEventsValid s.events) (noNew : NoNewProxyFenceEvents s next) :
    ProxyFenceEventsValid next.events := by
  intro event fence member selected
  exact prior event fence (noNew event fence member selected) selected

theorem proxy_fences_valid_of_equal (before after : List (Event SymbolicByte))
    (prior : ProxyFenceEventsValid before) (frame : after=before) :
    ProxyFenceEventsValid after := by
  simpa only [frame] using prior

theorem evalProxyFence_preserves_proxy_fence_validity
    (s next : MachineState) (geometry : LaunchGeometry) (thread : ThreadCoord geometry)
    (environment : MemoryEnvironment) (spec : ProxyFenceInstruction)
    (success : s.evalProxyFence geometry thread environment spec=.ok next)
    (prior : ProxyFenceEventsValid s.events) : ProxyFenceEventsValid next.events := by
  obtain ⟨actual,record,frame⟩:=evalProxyFence_data_provenance s next geometry thread environment spec success
  intro event fence member selected
  rw [frame] at member
  change event∈s.events++[_] at member
  rcases List.mem_append.mp member with old | fresh
  · exact prior event fence old selected
  · rw [List.mem_singleton.mp fresh] at selected ⊢
    have same:=Option.some.inj selected
    subst fence
    exact ⟨_,rfl,proxyFenceRecord_supported s geometry thread environment spec actual record⟩

private theorem emitKinds_preserves_proxy_fence_validity (s : MachineState)
    (geometry : LaunchGeometry) (thread : ThreadCoord geometry)
    (kinds : List (EventKind SymbolicByte))
    (prior : ProxyFenceEventsValid s.events)
    (plain : ∀ kind∈kinds,∀ origin,(⟨origin,kind⟩ : Event SymbolicByte).rawProxyFence?=none) :
    ProxyFenceEventsValid ((s.emitKinds geometry thread kinds).advance).events := by
  apply proxy_fences_valid_of_no_new _ _ prior
  apply proxy_fence_events_of_nonproxy_append _ _ _ rfl
  intro event member
  obtain ⟨⟨kind,index⟩,inside,same⟩:=List.mem_map.mp member
  subst event
  exact plain kind (List.fst_mem_of_mem_zipIdx inside) _

/-- Every current Opcode preserves actual supported program-fence metadata.
No Pre,Consistent,Complete,Oracle correctness or restricted opcode set. -/
theorem evalOpcode_preserves_proxy_fence_validity
    (s next : MachineState) (geometry : LaunchGeometry) (thread : ThreadCoord geometry)
    (profile : MachineProfile) (environment : MemoryEnvironment) (oracle : Oracle)
    (opcode : Opcode)
    (success : s.evalOpcode geometry thread profile environment oracle opcode=.ok next)
    (prior : ProxyFenceEventsValid s.events) : ProxyFenceEventsValid next.events := by
  cases opcode with
  | scalar spec=>
    exact proxy_fences_valid_of_no_new s next prior
      (evalScalar_no_new_proxy_fences s next geometry thread profile oracle spec success)
  | load spec=>
    exact proxy_fences_valid_of_no_new s next prior
      (evalLoad_no_new_proxy_fences s next geometry thread environment oracle spec success)
  | store spec=>
    exact proxy_fences_valid_of_no_new s next prior
      (evalStore_no_new_proxy_fences s next geometry thread environment spec success)
  | vectorLoad spec=>
    exact proxy_fences_valid_of_no_new s next prior
      (evalVectorLoad_no_new_proxy_fences s next geometry thread environment oracle spec success)
  | vectorStore spec=>
    exact proxy_fences_valid_of_no_new s next prior
      (evalVectorStore_no_new_proxy_fences s next geometry thread environment oracle spec success)
  | registerMemory spec=>
    exact proxy_fences_valid_of_no_new s next prior
      (evalRegisterMemory_no_new_proxy_fences s next geometry thread environment oracle spec success)
  | atomic spec=>
    exact proxy_fences_valid_of_no_new s next prior
      (evalAtomic_no_new_proxy_fences s next geometry thread environment oracle spec success)
  | shuffle spec=>
    exact proxy_fences_valid_of_no_new s next prior
      (evalShuffle_no_new_proxy_fences s next geometry thread oracle spec success)
  | mbarrier spec=>
    exact proxy_fences_valid_of_no_new s next prior
      (evalMBarrier_no_new_proxy_fences s next geometry thread environment oracle spec success)
  | cpAsync spec=>
    exact proxy_fences_valid_of_no_new s next prior
      (evalCpAsync_no_new_proxy_fences s next geometry thread environment oracle spec success)
  | bulkCopy spec=>
    exact proxy_fences_valid_of_no_new s next prior
      (evalBulkCopy_no_new_proxy_fences s next geometry thread environment oracle spec success)
  | copyMBarrier spec=>
    exact proxy_fences_valid_of_no_new s next prior
      (evalCopyMBarrier_no_new_proxy_fences s next geometry thread environment spec success)
  | tensorMapReplace spec=>
    exact proxy_fences_valid_of_no_new s next prior
      (evalTensorMapReplace_no_new_proxy_fences s next geometry thread environment oracle spec success)
  | tma2D spec=>
    exact proxy_fences_valid_of_no_new s next prior
      (evalTma2D_no_new_proxy_fences s next geometry thread environment oracle spec success)
  | wgmma spec=>
    exact proxy_fences_valid_of_no_new s next prior
      (evalWgmma_no_new_proxy_fences s next geometry thread environment oracle spec success)
  | mma16816 spec=>
    exact proxy_fences_valid_of_no_new s next prior
      (evalMma16816_no_new_proxy_fences s next geometry thread oracle spec success)
  | ldMatrix spec=>
    exact proxy_fences_valid_of_no_new s next prior
      (evalLdMatrix_no_new_proxy_fences s next geometry thread environment oracle spec success)
  | barrier spec=>
    exact proxy_fences_valid_of_no_new s next prior
      (evalBarrier_no_new_proxy_fences s next geometry thread spec success)
  | cvtaParam spec=>
    exact proxy_fences_valid_of_equal _ _ prior
      (evalCvtaParam_control_frame s next geometry thread environment spec success).2.2.2.2
  | addressConversion spec=>
    exact proxy_fences_valid_of_equal _ _ prior
      (evalAddressConversion_control_frame s next geometry thread environment spec success).2.2.2.2
  | realConversion spec=>
    exact proxy_fences_valid_of_equal _ _ prior
      (evalRealConversion_control_frame s next geometry thread spec success).2.2.2.2
  | proxyFence spec=>
    exact evalProxyFence_preserves_proxy_fence_validity s next geometry thread environment spec success prior
  | wgmmaFence | copyWaitAll | fence _ _ | aliasFence=>
    cases success
    apply emitKinds_preserves_proxy_fence_validity _ _ _ _ prior
    intro kind member origin
    simp only [List.mem_cons,List.not_mem_nil,or_false] at member
    repeat' first | contradiction | rcases member with member | member
    all_goals rfl
  | asyncCommit family=>
    cases family <;> cases success
    all_goals apply emitKinds_preserves_proxy_fence_validity _ _ _ _ prior
    all_goals
      intro kind member origin
      simp only [List.mem_cons,List.not_mem_nil,or_false] at member
      repeat' first | contradiction | rcases member with member | member
      all_goals rfl
  | asyncWait wait=>
    simp only [evalOpcode] at success
    split at success
    · cases success
    · split at success
      all_goals cases success
      all_goals apply emitKinds_preserves_proxy_fence_validity _ _ _ _ prior
      all_goals
        intro kind member origin
        simp only [List.mem_cons,List.not_mem_nil,or_false] at member
        repeat' first | contradiction | rcases member with member | member
        all_goals rfl

theorem step_preserves_proxy_fence_validity
    (s : MachineState) (geometry : LaunchGeometry) (thread : ThreadCoord geometry)
    (profile : MachineProfile) (environment : MemoryEnvironment) (oracle : Oracle)
    (instruction : Instruction)
    (prior : ProxyFenceEventsValid s.events) :
    ProxyFenceEventsValid
      (s.step geometry thread profile environment oracle instruction).events := by
  rcases instruction with ⟨guard,opcode⟩
  cases status : s.status with
  | exited | fault fault=>simpa only [step,status] using prior
  | running=>
    cases guard with
    | none=>
      cases executed : s.evalOpcode geometry thread profile environment oracle opcode with
      | error fault=>simpa only [step,status,executed] using prior
      | ok next=>
        simpa only [step,status,executed] using
          evalOpcode_preserves_proxy_fence_validity s next geometry thread profile environment oracle opcode executed prior
    | some predicate=>
      cases condition : s.predicate predicate with
      | error fault=>simpa only [step,status,condition] using prior
      | ok take=>
        cases take with
        | false=>simpa only [step,status,condition,advance] using prior
        | true=>
          cases executed : s.evalOpcode geometry thread profile environment oracle opcode with
          | error fault=>simpa only [step,status,condition,executed] using prior
          | ok next=>
            simpa only [step,status,condition,executed] using
              evalOpcode_preserves_proxy_fence_validity s next geometry thread profile environment oracle opcode executed prior

theorem tick_preserves_proxy_fence_validity
    (program : List Instruction) (s : MachineState) (geometry : LaunchGeometry)
    (thread : ThreadCoord geometry) (profile : MachineProfile)
    (environment : MemoryEnvironment) (oracle : Oracle)
    (prior : ProxyFenceEventsValid s.events) :
    ProxyFenceEventsValid
      (tick program geometry thread profile environment oracle s).events := by
  cases status : s.status with
  | exited | fault fault=>simpa only [tick,status] using prior
  | running=>
    cases fetched : program[s.pc]? with
    | none=>simpa only [tick,status,fetched] using prior
    | some instruction=>
      simpa only [tick,status,fetched] using
        step_preserves_proxy_fence_validity s geometry thread profile environment oracle instruction prior

/-- Arbitrary actual finite prefixes retain genuine supported program-fence
records,including false guards and faulted prefixes. -/
theorem run_proxy_fence_validity
    (program : List Instruction) (geometry : LaunchGeometry) (thread : ThreadCoord geometry)
    (profile : MachineProfile) (environment : MemoryEnvironment) (oracle : Oracle)
    (steps : Nat) :
    ProxyFenceEventsValid
      (run program geometry thread profile environment oracle steps).events := by
  induction steps with
  | zero=>
    intro event operation member selected
    change event∈[⟨.program ⟨geometry.threadId thread,0,0,0⟩,.threadStart⟩] at member
    simp only [List.mem_singleton] at member
    subst event;cases selected
  | succ steps previous=>
    exact tick_preserves_proxy_fence_validity program _ geometry thread profile environment oracle previous

#print axioms evalOpcode_preserves_proxy_fence_validity
#print axioms step_preserves_proxy_fence_validity
#print axioms tick_preserves_proxy_fence_validity
#print axioms run_proxy_fence_validity
end PTX.Model.MachineState
