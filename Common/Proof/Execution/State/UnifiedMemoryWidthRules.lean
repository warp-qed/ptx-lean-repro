import Common.Proof.Execution.Collectives.CollectiveMemoryWidthRules
import Common.Proof.Execution.State.ControlMemoryEventInvariantRules

namespace PTX.Model.MachineState

theorem memory_widths_of_no_new (s next : MachineState)
    (prior : MemoryEventsTensorMapWidthSeparated s.events) (noNew : NoNewMemoryEvents s next) :
    MemoryEventsTensorMapWidthSeparated next.events := by
  intro event operation member selected
  exact prior event operation (noNew event operation member selected) selected

set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

private theorem emitKinds_preserves_memory_widths (s : MachineState)
    (geometry : LaunchGeometry) (thread : ThreadCoord geometry)
    (kinds : List (EventKind SymbolicByte))
    (prior : MemoryEventsTensorMapWidthSeparated s.events)
    (plain : ∀ kind∈kinds,∀ origin,(⟨origin,kind⟩ : Event SymbolicByte).memory?=none) :
    MemoryEventsTensorMapWidthSeparated ((s.emitKinds geometry thread kinds).advance).events := by
  apply memory_widths_of_no_new _ _ prior
  apply memory_events_of_nonmemory_append _ _ _ rfl
  intro event member
  obtain ⟨⟨kind,index⟩,inside,same⟩:=List.mem_map.mp member
  subst event
  exact plain kind (List.fst_mem_of_mem_zipIdx inside) _

/-- Every actual opcode evaluator preserves the real write-width bound and
read-only128B tensor-map shape.
There is no dataProfile/foundation-form hypothesis, new candidate constraint
or added Kernel Pre. Unsupported evaluator forms may fault; successful
represented forms use their existing guards and the same common semantics. -/
theorem evalOpcode_preserves_memory_widths
    (s next : MachineState) (geometry : LaunchGeometry) (thread : ThreadCoord geometry)
    (profile : MachineProfile) (environment : MemoryEnvironment) (oracle : Oracle)
    (opcode : Opcode)
    (success : s.evalOpcode geometry thread profile environment oracle opcode=.ok next)
    (prior : MemoryEventsTensorMapWidthSeparated s.events) :
    MemoryEventsTensorMapWidthSeparated next.events := by
  cases opcode with
  | scalar spec=>
    exact memory_widths_of_no_new s next prior
      (evalScalar_no_new_memory s next geometry thread profile oracle spec success)
  | cvtaParam spec=>
    exact memory_widths_of_equal _ _ prior
      (evalCvtaParam_control_frame s next geometry thread environment spec success).2.2.2.2
  | addressConversion spec=>
    exact memory_widths_of_equal _ _ prior
      (evalAddressConversion_control_frame s next geometry thread environment spec success).2.2.2.2
  | realConversion spec=>
    exact memory_widths_of_equal _ _ prior
      (evalRealConversion_control_frame s next geometry thread spec success).2.2.2.2
  | load spec=>
    exact evalLoad_preserves_memory_widths s next geometry thread environment oracle spec success prior
  | store spec=>
    exact evalStore_preserves_memory_widths s next geometry thread environment spec success prior
  | vectorLoad spec=>
    exact evalVectorLoad_preserves_memory_widths s next geometry thread environment oracle spec success prior
  | vectorStore spec=>
    exact evalVectorStore_preserves_memory_widths s next geometry thread environment oracle spec success prior
  | registerMemory spec=>
    exact evalRegisterMemory_preserves_memory_widths s next geometry thread environment oracle spec success prior
  | atomic spec=>
    exact evalAtomic_preserves_memory_widths s next geometry thread environment oracle spec success prior
  | shuffle spec=>
    exact memory_widths_of_no_new s next prior
      (evalShuffle_no_new_memory s next geometry thread oracle spec success)
  | mbarrier spec=>
    exact memory_widths_of_no_new s next prior
      (evalMBarrier_no_new_memory s next geometry thread environment oracle spec success)
  | cpAsync spec=>
    exact evalCpAsync_preserves_memory_widths s next geometry thread environment oracle spec success prior
  | bulkCopy spec=>
    exact evalBulkCopy_preserves_memory_widths s next geometry thread environment oracle spec success prior
  | copyMBarrier spec=>
    exact memory_widths_of_no_new s next prior
      (evalCopyMBarrier_no_new_memory s next geometry thread environment spec success)
  | tma2D spec=>
    exact evalTma2D_preserves_memory_widths s next geometry thread environment oracle spec success prior
  | wgmma spec=>
    exact evalWgmma_preserves_memory_widths s next geometry thread environment oracle spec success prior
  | mma16816 spec=>
    exact memory_widths_of_no_new s next prior
      (evalMma16816_no_new_memory s next geometry thread oracle spec success)
  | ldMatrix spec=>
    exact evalLdMatrix_preserves_memory_widths s next geometry thread environment oracle spec success prior
  | proxyFence spec=>
    exact memory_widths_of_no_new s next prior
      (evalProxyFence_no_new_memory s next geometry thread environment spec success)
  | barrier spec=>
    exact memory_widths_of_no_new s next prior
      (evalBarrier_no_new_memory s next geometry thread spec success)
  | wgmmaFence | copyWaitAll | fence _ _ | aliasFence=>
    cases success
    apply emitKinds_preserves_memory_widths _ _ _ _ prior
    intro kind member origin
    simp only [List.mem_cons,List.not_mem_nil,or_false] at member
    repeat' first | contradiction | rcases member with member | member
    all_goals rfl
  | asyncCommit family=>
    cases family <;> cases success
    all_goals apply emitKinds_preserves_memory_widths _ _ _ _ prior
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
      all_goals apply emitKinds_preserves_memory_widths _ _ _ _ prior
      all_goals
        intro kind member origin
        simp only [List.mem_cons,List.not_mem_nil,or_false] at member
        repeat' first | contradiction | rcases member with member | member
        all_goals rfl

theorem step_preserves_memory_widths
    (s : MachineState) (geometry : LaunchGeometry) (thread : ThreadCoord geometry)
    (profile : MachineProfile) (environment : MemoryEnvironment) (oracle : Oracle)
    (instruction : Instruction)
    (prior : MemoryEventsTensorMapWidthSeparated s.events) :
    MemoryEventsTensorMapWidthSeparated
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
          evalOpcode_preserves_memory_widths s next geometry thread profile environment oracle opcode executed prior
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
              evalOpcode_preserves_memory_widths s next geometry thread profile environment oracle opcode executed prior

theorem tick_preserves_memory_widths
    (program : List Instruction) (s : MachineState) (geometry : LaunchGeometry)
    (thread : ThreadCoord geometry) (profile : MachineProfile)
    (environment : MemoryEnvironment) (oracle : Oracle)
    (prior : MemoryEventsTensorMapWidthSeparated s.events) :
    MemoryEventsTensorMapWidthSeparated
      (tick program geometry thread profile environment oracle s).events := by
  cases status : s.status with
  | exited | fault fault=>simpa only [tick,status] using prior
  | running=>
    cases fetched : program[s.pc]? with
    | none=>simpa only [tick,status,fetched] using prior
    | some instruction=>
      simpa only [tick,status,fetched] using
        step_preserves_memory_widths s geometry thread profile environment oracle instruction prior

/-- Arbitrary actual finite executions, including faulted prefixes and false
guards, retain writes of at most16B and read-only128B tensor-map operations. No
oracle-value, consistency, termination or opcode-subset assumption is used. -/
theorem run_memory_widths
    (program : List Instruction) (geometry : LaunchGeometry) (thread : ThreadCoord geometry)
    (profile : MachineProfile) (environment : MemoryEnvironment) (oracle : Oracle)
    (steps : Nat) :
    MemoryEventsTensorMapWidthSeparated
      (run program geometry thread profile environment oracle steps).events := by
  induction steps with
  | zero=>
    intro event operation member selected
    change event∈[⟨.program ⟨geometry.threadId thread,0,0,0⟩,.threadStart⟩] at member
    simp only [List.mem_singleton] at member
    subst event;cases selected
  | succ steps previous=>
    exact tick_preserves_memory_widths program _ geometry thread profile environment oracle previous

#print axioms evalOpcode_preserves_memory_widths
#print axioms step_preserves_memory_widths
#print axioms tick_preserves_memory_widths
#print axioms run_memory_widths
end PTX.Model.MachineState
